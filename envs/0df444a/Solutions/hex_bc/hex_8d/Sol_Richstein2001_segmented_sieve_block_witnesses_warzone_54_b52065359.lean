-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065359
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:58.180661+00:00
-- url     : https://prove2.me/submissions/0a1ad5a4-de3c-4431-b585-edd124d52534

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065359. Every even n in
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
  0x800971cd3dd8803c080038b1d21f0809a07ee4c00b008031a900163c80420f87c8011808031f7012a98819a09863ad00001480520800fd90051f080380803167002f00809627db1c0016066fa800180808b21009b588012545dcc001a08280b7000da080180675500010791af00054aa6c58006208861c022e0800a13014c4883060214ac001cd68c9c013a01c370014aa5473c00284447d4002403c3fc003201a540000c08000c15f24388052029c6400060eadf800621d116400160801795031d5880841b1800002408010b10069a88066031f74006c080026b005b8c801e65b458002c08064c701258080a008030910018c0805a08b4e6900006c804e0807dbf0011d0803e0801b41000994800c0801169018bd480460800a990129f08056030cdc001c4b25d4002a08019150ae498803c4edfe00078a8ce1015dc,
  0x70ac000240805701004da8803a0817e5b001a34815003570c009e0809c2b00611880d8087ee71000088805a08255ef000074805221eb20000208071f500064c8034167a5400a40803a4b0006bc84000837bcb000174803210958800a208004070ecd148030046324004208007e1007be08016080a47500021c800803b504000c181a14006464c56c004403533c001608024df01ee10800e0800e950010e480c403ca14014c0825f75000854804c3a79f4002008003fd08005d5003a0d0016080015b39ba9080620f1c340016080052f01a760804e7bfbc401c20800f43022740802c65ce48000401d2200042197604002c07b07c0006088919100009880300803401001ee880e80801f9d00ae4880147a5e20000405128800de08c8d4700003c80260a36f00172080103d07e26483062bcf2000b608001df03b21c802208053f5000510805c081b2c50005c88018,
  0x8a80401161996d801540800b3f06cc6080200810159000fa0801808001150172908042084d0390000dc802a0e7de8008406e750023840dbe0003208001fd08004a90085e500280661ec00620cb318000c08010932e4b70800694453c00220814669001c8080084b8110005208000b5015f3c800204b148000a66569400180670ec000208007bb10bf80803a1f7c1c000208056b10002a8809408075b5000a2080680216d000a8080041b0dd2c0801e0800af315b684805e08001cf05491884e05ad3f80210080035f04a08882162b68b40032080c4f10046e88012080181d0063dc80100805d31000c8480320613d00004080105100217880801a83580066282d1c0012080f3d10003e8800478e0d000120f9cfc00327b3c38007e2784c400160d5c000008080036d1bdc90801808000d318ebc0803008018b903106080401b1e600050,
  0x830af30003ec8034084f3b100003c80620447d000b8b744a00014080004908003d1044fc9001c0829fab000b40801408003051c4dc88004080089b02c070804e0dc194000201e1f000244720e8000c080c8dd000250804608035810008f480021c5d0000060d9ef4004e085df490000f8802e064ddc0014044b04003a08007d30250e08002a5e624002408025e1003b9c80123a079000c0080007f4fbb90823e1df88c003603745800b42764200056156c7c012a0ef22001f41d3c68001e08fa7f500001c80280800c7300dbfc801e08018070418b08084039e8800423cdd7c0336080033b037e18801a02da54000a1940d0000e0800d210109fc801208006fb01595080a808004250a1ba0805e029fdc000608061b50004f88068495d78008e0803e0f0121a4808c0825ea700007c80400e0c9400840801d7d003bc48044b8a19400e8,
  0x80feb3003444803e803588001e60026c001e0801d3508c080803a080051505d3cc80a80808af5001254801a080027702cbb8801208196f70001b480949e60c40018082b36f0001ec80080801bd90008e480101ed644001a7dc3f800c6085c4a30001e4800a0800bf5008ce880420800a130031bc8014080e62100096480840805bd50002e4805a0800017080005913b6e1002808021a1046f50837e0800047080010707340505b40800cf7001774801201c0d8003008011c30043a8800c01db3000b22c999400129e93b80084949bc0002a080013702388c800208165e5001208806c0802a5f004130801cb00568000c0800c117992c080300b45a000080420b0002815ca8000200800d8d2cac40809603622c00040882a770000fc80261de54000fcb5ade80058086a2370001f8873808008f500520881bc08072f50008108062100bdc002aafffa8002405951000220652740068,
  0x80a9df0008a0800808001eb0379f0806a13f494000e210aa0009c0562b80082077334002001bcec00040c380400ba6a7b380366056f7c0026080187d03221085dc08037f10146a8800601af840010271104001e080675100a41080a40e62e8000a080058f0062dc80c808089c3000a4c80061c3d3800120bcca4000a061980003808008210028108012b3b0840042396398000c081459d000f50807c2cd4080012295614000808001613c607c8012080006726f000800a8004fc0024079074003204fb40001e106a840036080010f012a8880640804945000e7080ea080a12f00255c87880a16fbb00001480d0080b33f0009fc8036184e60000203c6dc0018080ea430014e4804c081a9d500108c802408008ad025a1c800e08069b3001490809c106328001c0800c3107ca40800c08003971501f8802a19e3240030,
  0x802d8900060480822a9888000829256800540904f000a008010e7005a308084040ff800121d7204000c3c305400600f765c0008089c0c0034200cc40224039674039008ef79d00006480c0097c45900001c806c0805c4d00125c801208067bd007e708010408f90007e0800d0f897ccc80480814ef70002c48014214d5400100800d8702307c80240755040024bedebc0026080bb5b0070c0801608005cf01a964802665b5980018044618003a08002cf0f7134808408001cf00b154800620ce50002a01df4c003c21519c005004db8404440807b1900c43c817a32d36802a008009850030b88148080031d004c68800c13d4c000020800d5500cc148036085da630000708006082bfc1000c7c800a066ed000120800335008874800605e0800072080094f0306b4800208021b3008968804208148fd0001f4809419b99c0006,
  0x26f5c001807cbac002408016af015b44800a080042546c87880480ad148000c0810efb0006f0803c0834d6f0000a8811c0482e00016080118d007314802001c7ec0010080007f08000fb02cd3d00322369b0003610693c002aaf32b000720246c4005a08002bd01d558801e080007104d614804212bf6800905496c800e808000c5080012505e21900ea08005c9003f6c812c080189b0080dc804432c444007e06131800060d6f6c00906ee43c01ce2b1ab00018080197901304080060718040064080085f2eaff480a45a6bfc001e0fe188006a01cee400180800cb3003bac806c0b5cbc002008d1557000034801e0b70d0032e041454006866964c001008011a10774b4802a7f2c9000441ca998007e084a74100010c80c4080006d080013908424d00aa0800e750050f0801c0801aff01549880500205d80034ba0bd00032,
  0x8020ed00c4a8800a080013d03252c80480dcadc003006e1fc002c3ed0f400d82794b400ac08033730137f4800e0804561000d18802e080107300288c8018100b3c0056080552b00721080780800dab2911c080480248f000283022e000620ae16400b411aea4002208009490f1a10800e11debc001653fc28005008000b302519880401c3f3800e660dabc01f21700f803b808038710007388134638f00018c0802e250035f8801608091ed000294803c08045ef02a954804408020e7004c3c802208004090c38888014095016d000010802804da00000840f97000a80ad120006a097df0100000c802c08006d308632480046e121c001a0f378800460a4a7b900000c81a601b2600028080509300a7d0800caba488000208418f30003dc804604fff800542c73c000ea0818199000c5483c006fce4027c0d94940098,
  0x67dd4800304b40c8002036f2a800401b3d3800d4080005308000611953210034080042700e6e88008080c03b0002f880481d95d8001c0800ac1004920803e0801ec708887c80a60800fef0119e880860bfce4001c07fc74004a0801645065480801c08003d10906a88348080187d0011b88372080013708004e100eb45012608040db000f1880c05b6c3800142d04600036080468d00032c800a08002813e4ba080562f1214003c0222f4005804dd54000e0802a01001190805a0800191052c7c8016081de55001350801a044da4000c080654d00046c801008002e3062fc48038080300d0124548010c9a7ac0008075b8c009c0803c1700523c801808077e1003f2c80600807b71009ab4817a0801a8700186880460806bef0002348726086a0ab0000908066081a17d001314802424c69c00081f666c00fc04363400040804043006f0c8024108b6400180807121001c2c800808142810013cc807e,
  0x800a1f184e98817292571c00fc086c0a30000e48032080191b002368800469a80000060802abb01d9c480780dc9a400060800515031218808406cf9000200aff10002808010f1008b20806e0bfc8c001208011630013a080105235c0006816cc100468080007f0988a0829408008e9001d38803040fc580040080b24900022880064d83bc001e085f9cb000150812601c3d4003008001b728c38c8020553514003a05feb001a40805e2d0028c8802c08011d1001f10801e080528100e8cc801802aa04009a65e710000c08f8ddd000018804e0800d8b005b44807e16fe0000a408000530f1058802e0801ad501518c8036221d3000080803edb04d260801c0800cb50024a880140830271000080818c1096d8023a080011912d6f4811408003358389fc807608003e51805a080061ae38c001437a57c03c608004550060e08040080030500cba080180804b31000c908024,
  0xdefbc000c4b6e74004816789c002408014990041b48094080735700534c803219f79800040800bfb00d1a0801a08003f13c31ac80fc0814be100015480f008007bb036754800c0823bd50000a4801608040b1036090800e09661400780861321000044800a080c34f0052b0804a08003df21ff44815a14c838016a082f2db000884835e1a9e08000c080c36500990080540dfd880150080156712be08802408023f9051810801e0802eeb042234800c6f83ac00028548d8005a08184c90003f4806a08008cb38e2308020080031d029990800c08032cf00b2d880040800035125c70800e0810c6900014c803004e7b4006408016e507cca480020800c5b007fb880c008004e1a27dc8812c1ad67000a608000e91a69f48126088b29d00013880260800bcf0796ac811a08006111c512881020eca94000a08005cb03cf60808a080084100290480680548fc013e01ad8001c80804831000c508042030fa40012,
  0x80247d001e9080481b4440016203e3c40168080080f63ce04805407ab140002080065bce560080303cec2000780802e5701dff0801c08059f3012a988014080060d391430801c149c28003208066950056848090080bb91009f44806032cfec005402e934003a080017b01ba088008511a980462080cbd50002bc815c087944006a08839800302b5a68001e0800a3902aad4802a3de288001208001a3023acc8008914d4400e80af7ac0296029668001254de5c00061bfd88000c06fa9000700740700030080051b00cd50803204aac4005a08010af116228800404eff000a41368b8004c0c9ab0001808005d131a280801e01973400fc080e6e30001a481ce08000e314a81080c8080064756f7e0803a0dd8ec0228199794004408027b300aba4801619d3e8003008001f305ee48800e0806c55000b848024,
  0xddc8800180802383010cf8800c106680003808028810c0670802a1611f400580800fb3012f8480500322e40018080022351f134802415016c003a0801db3007c8080180802fdd009f90805c0a31c800a0080049d00da28801e63fa14002c085131900002c8004080045501cadc80140807be900041c801e08006850231f8805808003557906f880484a488800840812b35003450801a055bf400ca08000b501d89883fc08030b90035d0817c080033b99917882c866e7d801464e2bf4000c96d384003a083e1b50002d08026099795d00001c80040803a67009a2c801e9081600006083afff0000cc80020a4330002a026a1400b46626ec0012080047f840350800493df680032027734001808051a7024cbc806608005a706f7e880221393ec000e080030100e548804204714c004601c3f8000e2a8f840246080d9a50027b0800a081651300030c8066,
  0x818aff00012c8018af9584004a080033b03c220801808e8b0000608009d9081e24801808163330000ec80dc0535140006080065b4f8bd0802a14e4ac0078080094f024a2c80a202626802f40801ead042b408660080064d003480804401cbb8002432365000060650cc000cad6d0400160df9200044080303b00e098802e0800dff1b5334800e6cac6000580800167029e5080080d8260005a08005990250ac80040801c810069548038089013300001c80100809c2b00060c801e6348a80056adbed4003608006a12b8b008072ad132c0034080844700ca4480d2024db0002c5872180006080097718129480300802cff00a9cc803c01bcbc002807c23c00480846bc500029480440a497400b4080040f12df648408020134046c1985c4000843358c002808002bd02754c8054b7c4a400c208247d3000070802801efc0003c,
  0x800125201cf08002080122304bf44808208004a9006d0880140800c5f0023c080060800107010474800c08024f7036ca4801e0a672000360803367000524801e85ff28003c650b40007eae74b40090026a94018a0511b0001a0981f4004060843c002c035194005801e21c00140834de7000244800a0800cc700232880020806c5b00f0bc803403c2dc000e08048f700269080820818d690000fc8020080317f03947c8046080010d21084080265d2954000c0801387058f0c801e080058100d66080d208046b100143c803c08000a308002cf04129501bc0dd53c027c08005037679ec829e1109b800c0080080502c2c880380809a0f000d58800c0a627000040b9fe800da0e4adc0012080009704d3f0802a081813d000524801c08068d70004ec8062379ee00022028c7400d208003370b02f8801a5909440022080024b014c4080240256f800020803a8706007c8028,
  0x86ce110000388018083d861000098801204a7a4013608016af07ed38810e0800259005eec800c08079c900ee2c800c081fa3900156c80184ec11400320afe5e900000880184be158007e04ac2401380801f7502deec80820801d63035d18812008007eb2223a881f42fc57000de080011903ed14800407e0e4000e7f83b000603d9390001288eb8c008e08199000780c63000096094bf7300000c8122098f5000ea02ba4400106db084005403a5cc00780803ec3017094804808003b900b61c80446a6bc400068c2d60003008d98000100a2ae000d802b5f00116086de1300014c8066cd1af8005e08006d901e9cc8186564030006e15fa0c002e99be380032025244001c080064d00390c80060800151045ff0805419b9d8005608008f5002ffc802218550804b0080151f01b678818c9048000048,
  0x8010f300a50080da080dc490023cc83220805d55012c788102080044500e544803ca6f404004a08096cb00302880480f6f9800400800bfb41284880320905cd300001c802234c5c0002408001cd0169988048a9cd880002245a74000c101bdc003608038650068208042080539f01049c802408000b51385bc811204aeb000c8081653d002c2081c802567000c60833b1d00025c800408015b500464480a20834bfd0002e8802c08007bbb2b2608258080387100121082c20809e8f00162c8018081092b0001d480060652b000260800c2501364c80460815fc5001458803e060a9c0030a6d41c00607b04cc000498e5b40006ce19480066038bbc002a08005c9003a08803008004c159c65880e00898a7f00005882a4080007f3359a081160302bc000c080026b03325c80529287e8003c0408c000c012d8c0000e08007c3c876dc809a080636d0003f081be0c0ca4001e,
  0x97d28000608001cd0d4814800208000df045bf8804c42ab90001ad50f4c00be080446f01de80801423e0e8005a0800679189b0c806c9dff54004608018b302dcc0808c1350c802943a3000021a080116f001194802608002d760d28080ea3278a400240810ec5002564802208006a1007ce080840808fad0025c88096abe52c0012080e2af004d8880a2080052703a6a481fe08003f56d7ad880c6021204002608004e1005c308036434294009c17f05c003c1d1b540078435b84008217eda0000808008ef0043f082c258c584008a1ec528003c04ae8001100806fcd0002208060084ffcd00032080b20801da701c8e4803c13d55c000208014cb084440801e081d0b700071c803a1cbb10001a64af6c001003db6c00264059100040080004f08000971569310026019dd400540802b6d00b3148136b26890015211e3e40076,
  0x80146b0296c88028029a480030080ae13000a388042080085d0612b480a2080017f080061f00ac8100cc08001cf07a4488056080440b0004c4804608024b500b4f0800c1c279800063eaa7400140801d8714793480d2081eaf7000ac081540831c7900004880327fc75c00100811f510001ec804e67654800120814b330000b480c6100051b00cb588002080287501b3dc81a4081dcf300008c80fc09d73c00461bf1c80042080546b00abb48018087dca100015c801408001cd00a21480de01e0e0005e08010bb0229a480e60800137080015b01445900a610beac004e0f5e50002a0800cb5001efc80380995fd100001480e81067dc03020802fdb002168800c0806a8d00b14080a008002cf00e58080184e49b0001a029b64002e1b2c40006c15b568006608003a9a65cfc806e08000c520044080e40198b800ba02125402b6398d7800020801b83002224802808010af0084e480020802b6901ec408034,
  0x126a38002001d618001e2d9064003a08001f71b87a8807208185f500036c803002060400480720b400120800fb55cbcb08050080204700317081680b4f4000c6046d0c000c3ce33c017e02a7e0017008099af00cac0803a080014b075c9c805a0404e80048a511e800500f6938008808012b5005b9883f60840d2900011481b00a1c04010208041bd038328801e0800a7b00a164805c082864300034c80360835b1b0000f880060861e23000164802e0b70c00032089c7400542ac454005488cea4007008000f10800557010eb5002c0eb43c000a0801d9511d0c080560802d0700aa1480364b1f4800c62580d4004c01c34400145c3b24000608051b9000ef0804e1d40140120040fc400a8080a45900c3a481bc42119c03dc19b234001408000e50351c4808eb44b90003e4c0f3400060261880018,
  0x377f84000a217d10002a08001c90a512c80da08015cd04cad8809a2fbac400200835a230000a4801220e730004c080044900f9788006080010707bc8480364a36a00020132860002a0846a3f0000c480580802c23065d9c80083920bc003609217a1000020804e0beb7c000c0e467c006c0801433017ffc80e83955d4003008003b3008034815c054d5c007a3ff4a800300800b11032d388046080127900219c800240a588005408002e303df6085e095202000b6084b8ff00010480120800239068a7080ac4c6788002650f4dc004002f484004466b49400400800397030f6c80682c29f4000c0801c1301735480120800e57360ae88048090442f00002881023d3084003c08029750be75c802a0944f8000a2b5c3c005c07b89c000a080f20900343880240801b6b00b430803208013f33bf554801e077270003408002e308008410063d90078,
  0x4fc3380068080812f003f2880580815d490000d8803e080735b002da4803c3b81bc00280800df304551c802c08035410005548132081c84300044881d4082bb4d0003a08468082c77300005082940806485000a7880162aa3bc00060820cd100039080180804723003e408042036b340048080025701a5a4801e08182ed0002d0800c2660b8001408003596fe9508028080ec210001208042024474003c08016e500f954801a2c39b0007c08070f9003bb8804a0802231033ca4803a08017bf0026708012475fbc003c08560710000fc80020800ab5b63b90800408c0c7f000018801408017d5198ce0805808064750023108048093f60001e080078b0185ac8030080856d0004bc80120803d19026ca0802c037508005a0812fa300030480766969d8000c01c770006e080038b087484802828dd6c00e408002b3063a5c806208040b100e6c881cc58890003c00801d99073c80813e0800ddb02c034822208202fd0000c0800e,
  0x816da70005a0803e53cc54008808000ad020ab4804a08001330212c08078080374f02f6f0812a08092cb0002948342126d980018080b43d00b058808cd8fa70002a29f5040028441204003208aa48003c080048b0117b081200800e1d0058f0802250f664003c08133c006605353800e02709c800720216dc02fa080021d00a1b08006080afcf00053c8090080622700158c802208000a3164ee080780800e1707e150803808008e9014900800a1c3ecc002c0c1e40500000480280800c6d0794f480567312a8001c0650a0004eb825f40032047ea000f4108e5800d84bf34800545de8e0046e08bc4400740b934400ba02ce48003422a580004e0802467010e3c80023e6aa00030080064911468080220823df500014480268e2d70005802db40001208227fb000ad480140e7d1c000c0800935d4b96c800a,
  0xd651500188080ba7d002f20804c08000a379da788434080033709afa0800a0224640096084a1e90001208038d5c41000dc8e5fa800cc080db6b0016e080063f7b540036102348000e07477c00660800e5901ea00805a08029ed00233c801c0445ec00a208003591239f080c808001b101d24080b208001bb30702c80920806e9300074880120801279000f74805a08012cd02bd2080340bc8f80006080890900a794829c098e9c002a6f112003d2080de0b0020fc8082028f3800860802ea309b4dc804e0851d7500005080ae17eb7400100b58240072044a90003c080026b02dfd880560846c69000424803408008e900d044803c080d9d30042b4800608fa445000060800c839e38001264f41c001e020bf8000c05d1b000148a20c800460801f9d000dd48030425f3400ec550114000a0806ee90009908008cb3480003a08002a50083048096,
  0x6cd78002203732c0024024ef401ce0800053094110811612c23c0006100ad80018080445304f6b8804c1b5d30009208073ab0002e48094c92754007a6db1900016080004303c36c8192420d2000240800373021048823a75411c005c081574500013c80a6020e20000283d344001c0802f090027cc80027281200058775950007a080205f0204f4810608008230021f082e20cc81c000e04c39000040800d03168df8804a0800151059a4480060a96b8005a96aeac005a081d143001640804608000f1080036d063295003227a990016013be100030943e900074080a2d100a688807c080215b017df080980a1c200058080112d000ed080780800bb7464b80805c104e88024408002ab005640803e080883d000664800c080047f00c95c801c080316102264480260800c8304c6a880345ed7c000145c8f18001e4a918c0076,
  0x3e5e18001e0e16cc005a1044d800260c2764001802932c001c08050ef0066e48012080181312d6208054a6cc38001e60f534001208004d505d228803208038050010f4805a080006b1c228081720801f4b0219e481340800dd300c5ec809c08011a1005e64825e0800779015a40807c080201d09b77881be080c27b0024a48034080033701233c800208114b9000560800608002c500a604802224d7d0002c3f8b48021608003599eb8ec8084080545f0026bc80d60863e41000108801e0808b91000aa4802a0800b47061c38800e3f6fdc00128202c8004644568c001e080274d0006c0810a08057af000fac80e80800c890956dc8002080058f10a0a8801c7efea00018136e900018080180700a44080360904cd100002484c467a68401cc0fed54002608038ff005438802810000f1018c18800203338c00109ed71400200867d1500006480223995100024120a980008,
  0x8000479f5f7c801a080121d0132b8802a0d040c000601a25800340800e0900b8b0803c0d81f8002c08035bd01e020801e08006d3012724802208004272324a0800e08084650094248048433cac0030080a41d0028fc8028080277301ecfc809809024400a651fe2800505fe8580034183f0000c008006fb133380801a6d5b14001e08003df0d65b0805208004bda04f9481d408082d5002db480201d98b4001604e468001a05a3ac0064a30a34000808028bb00536c805a0817a8b000358805444983000480802e6f01a06080060804e53028654805408001fd00c074800680d0e003ea5d637400a6215580002a5281a4006c1b1404009653386800660809af30099848044080626500930480b40f2cfc00240800511004d8483d0080295d00ae2480780801609001be48014089b4370000648036280700000608032b70015f4803a0800b1501c680800c,
  0x8085eb0029bc80120800259015040800a080b16500486c80320805b9702055880583eb1580002123644001601b31800022053ac00240801693000ab48048087734002e08000650c01b0802c08024f5002858802407dd1000241184480058080e1f7004e78805637f7840040080ac63000d8c803c01b1a400960a1e0800c802fc9800a208155c300013c811e080aa3b008e08849a08064c9001d44811a08016db01fdb08052079a4c011a080363105ec98800608000b50745a480140570bc006608a3f0d000058801008004070037388002080bc45005ec4800a0801cb5000b4080da0806d3f00b96c808808018eb01788c8008080c7fd0006ac8076192a80002a080a0f10004a4802a3329b800060e793c000e0f989000cc080891b001088806a100004f9d40ac819408068710073f480366c4010001c0801d4b00d36881f808071ef00085881200801db3027828854c084afe30000908042,
  0x8450ad0001fc8094a9838400920800dd50066b080280803b23003060801ea75974001a0818a3100079080604fa330001c08686650000d8805c0800b2d3fd7c080041d9478015c38b680004e07b7140026367f88006a08006850301a4805408008ad003684819a08116450002d886ae080010103b8cc8052080d84d0009d8802c0a6f10003a08005f3080083f0033b5000c0800061034f2c80240816c7b00099c808c0402f40004083dd3f00005480120801ead000b58809c08002f9080036d005341000631719c0036080ca9f0001c8800e05d424001652608000920801e6d021ebc80040801b65003b6480140802b6909dff4802e08008e19e0bb08026093010b00002c80ca54ebb0002010b4d0001202bcb400120b7058300000880103e7bb800240800223017700801208002950b7294802007efa4002208001e7018e8886d2080336b00102c830c292c14004a0805cc9001588801008001c128ea388002,
  0x800025572b808032500284001008eb6c00020a42b8006c080312d000560801008001eb00a8008042080015b277a7c804e024de0006023fa60000e3c76e4000a72a050003808001f302578080600800d01075440823a0801ab1021dcc828c080159b001d3480443aa2b4034608196000aa0811227001aec8004080006d0800101022c5d00200800829007f0c800a0804ce10184b08060080254b00cb70801e0bbddc0096085631700025880200800e8f5d594880940a55a0006208034af016e7480dc2d663c000e08000c70125188030080005939f9b8801cb3c850005a1e0bc400980c0ddc000c08000df080016105336d005a090500001c08000e301ba08808ad28f0402220804e0b0250b083b408169d30000a8815e080348100572c80c602bac0008a0806cfd00075480600805a290002a4802e0800ceb0026708018064ce0000608000716854348002080017b00ba1080240bc7080006,
  0x804c1b0078008012080675b0172bc802a1be1a80018082218001a080131901e5148012080006503d30080603cf2c000180807d770038508028089340003e0806647004e5c8016061278000687171c000e08325670000b08052084b97d000054802608040bd000400800609227c00a20dec10006615d91c01247b7d7c027c0348b4004808019fd183aa482880800a492f70248162080010d02e440802c0801b6502a4a8801e0944a4002a0dcf7800180801df90116088010090a38002c131270001e084ead50003948024082a83900008c8028080015d01647c801e08007cd00906080c608020b101fadc800e37b90800a66e4e1c00140b9fe290000048018080e1c100011c801201ddd0001608029210d35fc861407508c006008016f7007a2c814808000df1ef39c802039b22400d208003f583b5688040254e98000c4382d0000e080026900b5b4803a,
  0xbd1db000164cf1dc003803cc94001208000fb0342708070a07670001208057a9002eec801408de57500007c801808037f300bef4803a3c6ea00008085387f0000b081000800bcf00c6908096182fc4003c08013ff00392480500803d6f0004e480068f4940002a086b5f700002c816e08009c73349f081140236f80376470694005408007cf03dd3480e60804e3500a86880e4080285101d2c080280806fd7002370801a0800905032e9480065a54d0002208006b9099ce480546429e400060802da9047178808608041f3004f64801608003ad0621008086080361100af0c807c0801369000bc48048080077300221480d20869f2f000138801208007e100ab0c806c08017f3004254800208187490004288052080327701716c801a080109d031c90805867d4c007200696000026080014b080015b1c2cbd00ae1812b8005a083d0bb0002ec80ae08001cd02b67880340800a1f0913208050080095fc3514080720822b4d00059c802e,
  0x801181000e9c8018080585d00b2e481d41c7224054603d2d0031e0807d8d001fcc801c0804b2501dab4807e080023b7005008018080b08d0026d080060f90b40006080007105269880182e8cd8001a022844004e088c869000088800c04cea0001e0802947000cbc801c7908fc008608000bfba93a080100800089bfac0080360345b4004258c3b0007e083e49d0002c48006080fc95000168801e08001df2e41cc802a0808f3f0004c8801a0c7334002e077dd80008a23b38006402505000ec08570d30000388034082247b0002d081740b5e48079211996400660801af3025488800c0262200068197150002808000a71a6ac08002537f14001e029180001c081c17b0016c88074066d6000063c61e400781827ac0018081fbb300091c8006c0c628005a17cfb400360803feb00af88806006425800040800b0300b9408008,
  0x80312d06561c812e08000a7041b888030080075500c00880520800b150085bc805641e958000c08005bf257510801e0ef3e40046080181d02014880201c5ab800c40850bfd000060802c081e2bf000fb88030080020b00d138803011d7180024080098f011540806408027770c2f5880860abd9400a00806d5d00bde4801408031430024648006080090500cf8880240803a6300b63080280529e0001204d94c003e059ec0000a080049d04752c802a0544f8003201b7040064080042706300c80920800397020d68820e080973900315c86a4273d6c0028080143b00ccfc80122e9d1000303138f00012968ed4002c080118301018c80280800f4300126c800c0800745aaff7c80749bda840084080042d003814804c0a2294008608000c7015db8802a16d5cc002e080315d00a758801e0809b27000f3c800807ef64000a02f2f800208e9658003c080da77002990801e,
  0x9d7b000366fb8cc00601989bc00040802969041f7c802c4c1d4c0036081adf500017880ba0801d7d043b44805408007370071ec81960804fff0342f08024080049d1a266880380ca23800220e47bc00140801b73001a3c801e0641b000540800223080046300e969002a0800aed002b348018930fac000a080568900df508032080a0b500040c80900805c39000704801808c411500001c82f4112c1c017e0800ac10018d880c008000e908002bd06aae900300800095031f388012b363dc00380f50ec00d20800c9d1a5e8081480800c5f01b9f0833608000e3d5f84c800e0801e2b046b08802e0800cfb0dece4802c08000c108002dd012d6d000a20e7a0001808000490684f08008080029500f820802808001190103b080080800ffb002c0080180800a1f0071b080ca0801a3f0027fc80241ba83c00620803a03006f7080060800ad90184c4804c0801c2d055974803202b6d804f005c0880050a273b8001c0804ac5000390804e,
  0x100002b419a6080142d6a1800340800b890026108026080044f0060f4806487ecf4006208030ef00641880360801e2f03e80c801c4b4d94009603f7c800120803e090022a480246795540014aed5d4005808b6ec01340801bd70026d4822e96c8e0001e08030550006748004024d8c01400634cc04d4080e1bb000f4c80fc3238040004080763d0023048018080094300489c802a08103e50004b0803609e877100000c80060800509a0462880bc08001df08001fd035801001608eaad900003c803e0809665000728801c0800061080020b3449a100484dfeb00008084142500028080a04caf40000c09c2f4d0000188048080002f16c6f880320b7614003001dc24005a083d2000660e94dc00640810d810002dc80aa080fa990019e8822c2945a000480b2f5002c4080006708af48810208004b102ab1c81620800065080029323430100060afecc00569b4938009a080185505f37c8002,
  0x2b13dc0006080385700b400801e0801e1707a184803c03f96c00c60801c550014408060080085d002700804e7e3a8c0026439ec8007208001cf113c74803c833774001807b02c0060080146f054a648030080213511f944800a0800883002358803c0bb920003208225b90003648012447118000c091cae900004080780800ad9264110803008054b301b670803a10d10c02000810601001c8480d0117bc401560800355055d7081208b53f00014c639580034081f60002c0800c250032f8803a023ae400081911bc007807d35c000c03179c033a4dd648001a6aed64000a01df40004a08008590805f4806608000490ddea080b8080011500dbf08036080009d080059f025fa500780a27b6f00000c809205b730004e0cfb6c01d4080963100f6f4829e0824ddf0000f0806c08192b50001088060034a28004a1244fc00100ceae40042,
  0x8000a7080017f019a01004802fa1000280bf6a000260803ec50042a48016527b680060648af8002a08034af00b3c480da08002f913b1a08066020ef4000a08000e50f4b00800c08018f5002268801e02cff400127b84780008080112d001c8880040809ac30042f0803ed36e5c018408000e90962048032056d58004c081fe8b0001b087320810a4b00012c802a426c480048bfa288003008016af004c08801408008231e8c208012080034700e86c80700a8b7c00563d6f70000c0495980036193e1400240801ff30025e48040082c11100005480140801d3900137c8024b82bbc005804a01c000e08089c300a9e88048080647500ab08801c08002b32231a0801444ef7800100800611020da8806e7a8f9400460a8270001a080038f0056e4c040ca8144001e080026500fd8080aec3582c029a059910004a85930400ac05145c03fc,
  0x80103d01eeac80a408017f311a67c804208003590800665005f19000a08008051a4aa481ec0800047080004986def5002c1ccd74007e07f918000c08005ad04192080ba03c65c0016080156501158080120801871172134803608048ef001110800276a744005803141c0480080037304b17480180226d4025e08002dd00813080a46dfb68002a090a24001608034f1002808802008010a5013fb8809608e61bf00001c801c064b6c00261003880072077b94001229627000ac080035b1f3c38801256c22c008c0805df1000ae48010080794b00027c800608000430800119064cb10060080658f002850804a08015f7141c4c8018311ffc00362f16e00030059380003c08000c72be3288118176718000802ca2800600801e25003628802801a4a80026082f1790002b4810008009a9007a6482ae028d3003e8081ec9b0000c080bc8a0c680030094d8ab0000288076039234003e,
  0x863ac001e08077b30067b0803003a410003801bb800006082665f0002a480121008d000281000053165000801a0801a35005284808e08000a31dc3108140022c90002a08691a30000a484f202f858000a01a844002a110c1000188ad2600012080069d0ea6248012058f9800c2080e7dd000b74801008023c910d66480c609b915b000018805008d8f73000058801608004190092f4806608018df009450801217811c012208000df17b768800447e62000800807db7000b2080420800fd1005fe4800a08006b9a5c888804a2e003400820800c41003a508066080a43b00183c80420686a00062080204d05fe64806a080013d010f0881ca026a2c002a022760005e0800be18f6cac83a808007ed00e9648006461568012201e42400340801d2303dadc81ca87f5780030081a981000a88800a08a9a8700005480140800a75001d0c80a2800cc800a8080c3670010d8800a,
  0x8007f731679480fc1e6abc03140800d1f0447dc80401e645c037a9b618800b408018710266e0811208063430180fc800c080197905858480e6040ee800180680c80010080048b0ad4a880180800eed090c48806c026c40004e08000351279ec800e08001af08001eb045009003ca3ae90001c088d05b000138800805f52800123b18240048023294006c08aedf70000c4801808008f5003de4803a0800049080011b0991390036034734006c16cecc00120802ce300cf3080e00f9f7000be0802af1020d6c805a020f4001ca2f0aac060408004ff0051848012809d00003c2342b8001e080a105000c6c80440800469061aa480b43a568c0022080585d00286880300322f8002008001910b86b880281525380056081b3ad0001348006037c70005408059db01926880160800e950149c4801e72876000200802b3d00a9a0800c08005ab002938808a28d3240034,
  0x8127bd00018c80420801f990060f08062338a64001c08002a5a74b948032080005908000bf7c763100520847a4000208577390000988036161bcc000c0813bdf000ab48040080580d0023ac801407265c006408007d318291c800608016f90da1d880a2034b6c003008003fd9fcb1c8032021700009a6793bc00380805cdd00053c801808009fd00827c804603846000ea28aa24004a86f0c8001204386403f046420c04bc20b73c001c05f34c005a0812ab7000b108096080003d14585480023f7fa000483f79f00006089f18100004480040906ced000054801408003b906bc54805808000fb03c4ec803c08001f301dd6c80480af8b400260fd1b000480805b3d01da40801e0801349211d3c8052028860001e04ac94003c08002ab0c801c8054085651f00006c800c90243c00961539c0000c0813ba9000c48806002efc80050127aa80016,
  0x80c95f00053480060800265080047f014e99001a0853d290002d4801008001af014604800c10a9ac0032080e851000218810008003c70159d884200809ebd0030a881a02d656800040dc9800014277c1800240800281096550810210e63401540b4abc001a080021dc03fb0804c0407b800d29a770c018610b288003601d4cc001a0801aad01b008803408000b3055da08014080141b1d99c8801c0800059080029506e2810044080044315c9e88022082ca1300009c800808003a100eefc800c080d28300568c802a0805bfd0012c8804e0839527000724806a08004812d98b885f4859c200008150e500142083ab4009e5d27d0003008019b501e310800c762e380004093dd13000030801408005bf08007e1002d8901267ffce40006081410d0004f0806a05c10c00323eac88001e7662f4001808cfec003a4fa5c8006c080064901b12080500800f67003e80803c110af8003a,
  0x8062410145c880140df9d0001e1dfe8400462e8588001807909800120812db500011480b0043cfc0028249a5c0020080028d01410480d2080138b001ea081e00800cb30060e0839c0825fc9000e08804608000c1019674805a03445800240800277138c60800e080114700146c803a08005111c39b0813447aa18002208040f7000aec801202fc40000808abafd000050802265739c005447a96c00c0080e01700099c814008002a10590ec803c080017f050d5c80340806869001b0c804204932000360800dd500366c800c043bb4002603e77000160800db700327c803238e70000100f14a0008601ad94004002f70c001e186af8007808001a3c2b2d880c09745c802c6a85ffc001608006f700405080020800b8d0023ec804260a5680016087fc2b00008480202e2f44001e949fc0009a083796d0000e4800c081eb29000a8c8048,
  0x25878005408017e91c3020804208b4d8100003c803c080848300434480c2b1b8a00040136fe00090080006106c00080380cdd30001e03ca5402ca38764005ee04022c005286c9400078080a4630025b0800802bfc000760800869008694803e0334780016080fc5900054c800808001f301480c805407469c007203643000245c4cb8002e0801549022344800c02ecbc00a208bc69b000030800ec9037c000a0806187001b608036080029500f6b4800c82c584008a467f8800060c5154002428344c001e080021d943c38803c088bc00032080316d00ee5480c408003f11e96b481b0021bdc008c08005e700aacc83300802479000fac82020d4b08004e0d9ecc003203ed28003019fa08003401b210002a0801229000e9480c808053ef03444480960807925000f2080700814a2b0000c080180803209022e30800c,
  0x80017b00d930802808019c700b04080a42226680132080139326a05c80c60802231026ed880060848c670002cc804c253c44002abe5090004e13cd4c00360800829024d0880060807bd30007bc83c805681c00cc080357b003d9c807e08003714f2e988004080b95100ae3080120801d7b004fec808608007f702e8a080c6080f835002c5c80ac080015b224d2480300800af10070a480bc0801ead05a8fc80b2080222100150080d4080139f00cb9880be02969400140801337003aac800a0f8160000208000c1053c9c80287401b4003e08004e1026fb080404d7f3000b0b8a3b0004605396400f809dce40364054f9c0198080071f27bb44805609cc5000be08016d3002eec80ce39ec9801263ab1540006080cea70006e0802801aa90000c08049030096d8801495983000280815ddb0022808056080dc930034c48006080d96d001088801e09a0cc007608000c70bf0a0806c,
  0x83ecef0000a08040080247901326081800800053080031305f6a101f80226b000da3bd274002208002870d6c0880061b815400c606eca0000213d06c008413c6b400f008010510020b48030097054000c0937e4008407c5d4002208120f5000210820a01c494004a080048b1e7f788076161e5c006e08010a500e5408060080201b00110080d8c3881000ea0d462c003c0800025079ce4805e023658002609958400460853a470000f0807808005153eaa8080800806b1100068080520804f2500d1c480489a0d7c026c0800e1d10ef4480640800e3b0417fc801a0a99d8001e26e53400060800851046f10805a27d99c00120806ae1000ce8801c08012df005be0806208035e70045ac803609ca30002a4251a40010080031300cd1480480208440012c0e0b8014030f188001c09556f900003080323afe5c0046080041b018a208188,
  0x800419006c2080360c94f4001c131e5c001a0800493009098803606f8840030080075793658480521e1bd8014003b9180034019b30006c073d28009208008bf01aa9482f234e750019203a4ac005a0509e8003642864c01ce08000650ab63081680ab36000260837c9d0004848072080137b00be70804801b220003c0bd7880010038ec8000e080102500423480061e3520003a023b5c005006da84000c08030cb003dcc800403675c0038080141b085da4800c0800d1f003064804809128c007c03f9b4003209cd34b00000880420801529035464806c0807bf10056b4808a080570502e47880906a401800226d650c0014082de1b0001b4802408000ef08001a51982d5022608003290055f8820428122000980806b5f003b50800644b3f4001804457c002a09bf20004c0801bd702dca8800c0802d9d000c908008,
  0x5dff880006553d54003608010e70ab47080dc08067cd0091988024080003d08000ad24c93100540815d37000888839254b4ac00c40e2dac00b402c69401ac1ac36c003038dca401da0800d8d1dc968800408008db00e3408038081c763000a708216080092501ffac805a086cd07000170801e02d9a4000a0800821533ca080180542d0001208004a3003174800e16da100006078a3c0036080552b0003b8802208000710800083057ce5000c08478030000b480fe0801345410ea080040802ecd0017b8801e111234002a08004451bece8800c3cc870013808005110039c082b20800e9b01d76c824e0db640001c01b948003c08004a9cd809080020808af5001f4c806a080018501d62880440835a1d000110847e0801cb504b4bc80200801b73000cbc80340b919c0026080023905dac080547a49b8001c080edf5002be0801e7ee8ec004e59bb180008ace6b8000a08008c300ab6c8002,
  0x80157d02aa2080207c0a600070080052f125880805c44d628008a080055d008a6484c23f63d004bca81418000608006c5002b1c80281e642c003e0cf3a0003408006230143288066096b6c100000c8054080061f5a135c803208004a9039ce0800a08002b301a04c802401a28c000808043e103f224802a5cf2a0001c080da9f000318809e01f8ec001696a2c00012cf0bac002a307ba800de054774000e0ab490001001e1b0000e0ab5ec002808097d900446480140445c4007cc23de40170080036d03c244849c080033b00e93482601bf31c00de08011a500253080040cf6d80042080002511a7ec800c08003136c9f0c805a080067f08d198803008001fd0ac1e880080819df3000598802408033d3023660801c0366a800de0808ce9000f9c806203dfd800160451d4003808000df08001330146cd00400800971003654801e9e50b00014,
  0x84644800841f8830010e7edcf4023e0800cb901861880900801aad058e48807a080094f0075448102108b2002a0142c60023408302dd0002188012080d32b00101c8070088283500002480060800ddb047dd880121b1fbc000e080771d005d58800a42fb340002080751f0004d0800a080139101df7c801e08146a5000240800e080050b006e548010080908500cc6c80541ef9cc004802e7ac004e0892957000030804a04a29c001c080a6930001a480ea08010c101a97080e08efcd0004c08031ff0118f88086083b45b0003c480ae15659000e2116db40270080082101500c818c2e6a3402f403ff3c000e6bc0f000600806113002c30800a020fc400260a5a90007001d430000e24178c004c0805b19009e64800608000c7bf8fb0802635ffcc00280eb02c0032058d3000b408003d16925b8802a08003b3076da4800a2aa8000030,
  0x74e500058aaf9774001e080028300afd0800617bdb40004354b94003c080eac7003ccc801a0831cc90000b080760a7ebc00d2084acc9000360802a10000435a168c824282d0a8001c26fd900014080478701a1088022080056502ff64801a08004ff01adb08012081d07b0002848028080017b015b4c805c0801c450244dc81720800e9b007da0801e08002a1010eb4804830b1fc003c080e327005c4c801408009e362818c800608005f39af3188022b372c400740800013080030143abcd413608019330659d082e81fecc001e20ca7767000004806408264f10001d481f8877ac400240805d3d004a1c804468b25c0024da69bc001e0800af31a7cd0803411c448003c08002ef782670801408006c505ac58805ed7b1640026382a600012080109d019384801205d4d8002e0800a9f0416dc806202e2f80094168ff00002080021d00c2bc8078080003d08000ef0fa25d001208005c98049688030,
  0x1dbc54007e08001519c8a88805a02496400643449dc004a0886180184019c20002a065a84006c08000530538d4805c04ff1c00420800241241d78801e019b0400040225cc001a08004c70044c080181741f000229668ac000c0ae09c0050080066500238c800c25f2a400580800191049764805008005111db6548016080031314d180817008005a70800955002da1044e080008b0266ac81b6080161b003d6880080e18a8000c17cb900028080106904902080660818b99001ac48008588e1400280bdb64000e0e55c8000403b4f0005081e050001603ac8c000e266e18004c08190fd0000f080d408482b10000b8802802cb68002408016bd0144f0805c0801d9501b1e8800c0848c0003c08cfba5000038801208001c1207d9480de0ab87800a62bdd6c00b63282500058573a80008c36faa80034,
  0x80023b04896080120757140032080007f033488800608325ab0006148034080b0cb003f848012096d80003675d68c00780801a690b3f04801208004a306db00806c08004e130be38814408024b50017a0824204aa4c04c2080079d007ef880240800407080046300a3f101020800137010ec4805a15e018001019876800240524d0001208013ed00d47c807e0800a63616ef0802408007db414af8800619493400268a6cb00036d412d400480800ce30023d4806a100000b74a36080261bdf1c014241a2d00078081735f0005a0800c09e8f800240807c8b00108080ae08004fd0d7fc480620800043080052f06b9e100363dc5c40064080351d000aa481260b71e0001a0800b1501981484a22c9ef800e408005651a6220800e080a47500a774807608001af75ae1880a4175ab0003a080009701ac64803868a7ac001e043f90002a0c0b5c001602ae700006496af40038,
  0xa1285400365e6fe0000608002ef06cc3c8002d375f0001203e51c00280805171026a8480203e26cc00280808663000bdc80509917440016080205104d7c0810809255000a208086a5002bd480203003c4001e0801cc908713080304b57d00004a36608005608e83ed00001480cc3c919c007e0806e7500039885c80812db7000d98800c08004cf044b2080060828b7d00042c8056ad7e080090036658003408000530dc6e0803c080015b045678801e140ab40002a4a8480046b354dc00660836a57000210802c240b4800b403e29000e808000fb080013902f1c10002021d3400881b936c005c080042701cda480ca08002bd74322080440374d800280806cc70017e8806605cafc000c080092b23bb2480ae08030bf001b48800c057210005a90c9b400080806a070069bc800c0802231006a04801c0802851001ee4806e08122350028408010,
  0xe784c001408002950a97a4846e0804aef0005a8801c0801f6708ae40804402861800280a4ad800120800d1f00dbb48048086e11900003c800c0801a2f196074805c080128f277fb4809a021bd00140080085d029530804002745000500802a6d0845f080de08000c518bbb480ae712748009a0aa13c008a0805281008d90800c2eb588001e0802275007b54804e0d49400054080eb3f0041888080080144d0bad48803a5f409c00aa0804c1500d61080d0080619d00501080060a4a3c006201d66001d215591c041008000f100eec480348797a4004a0813d0b0009a080d80228d0000c08007b5004f48801c081023d0054608018228a50002608a6181000094802a0815b77000ef0801008016c31b0030803208027e300067c8040160f5c02c003fb2c001604ede0001e23a03c000c080a3d50015e480740c412c00241e4e6400540803ab700680c8034,
  0x832b9900026c80580c893400200801b91003a34801208031090012d0800a0801cb70263348020080007f08001c10745050096064cd0001608135cd0000cc800808008830b8394803a589d40003e107c8c000a080457f01c89080020ef234002a0805d41001138809c0339a000041b13080056080729b006d9c81864f42a0000a031d1c003c19754401d01f2b2c0300080321d00d99c8024608e3c00280801039003bac82f008008cb003a0c80520716e8004e080016100b694807268e0c800080822b8f0003b880ba15db5c000a080048b5e0200802a080009d02b944800c080d28b000bac801204a010000c10000c139b8c8803c080050b09a320804408000ad0800259015159002808000650800071cbd5b90018aee568000608004c102b584800e080071f003190801e0801e2b000c8c804607f518000608018c708efbc80080829d1d0000748048080031d01e2bc80660802867004a50801c0800107044a48801e,
  0x800233118514800408000e312045c80240800745007b0c80980bad93f0000048048080008b064afc804c080009708000a30330cd007a08000c50800305040bb900b2945da40030081088b002f64801a084b3f500011080901a4b500228442f000426080269f001b8c81b6080109302a2d8800cacea700012080335f001c84805212ff78001206b4cc006c08065570021cc80020800bf500269880462f6f34006208148630004e8800a08002dd030924801e08a198008408078950012c080300815035000f60803ec88444004e0f03f80010080055109aea8800608023d500828c807808003ad0a2bac8030080144d34cb8480060800727037d408008080077305bed080164add7400bc035cec008208b01eb0000188230812708026236ffe400b039490400b8080016fd85a848060396d8c0072235c5001b80800053053e00806a080099b75ef1c801e0809cbf000510803c0805383012eb8803cc9fc00003e,
  0x802b990710c480260800bdd00a6b8801c08001bb008910805408034630426d880f828d548001c0801fe100246080320314e4007e089840013008011a700c960856a2cff04000819ea0c007008003c75dfc0c80543018cc012e08003b915722880fc082f471000260804808066970003d0803c84f898001c08009850022e0801208005032ebd1480141b268c00301825e40016106878004e08000c7080013d067a05004808004a9119f0480020805615001b288076084cc7b0000b4801e080008b195ff0802c75194800061d0704006c0800641018e14813014d564048008045c700aca480860806e1500027880423689fc004e08016d3005ba880880809023000fd880180800dab1ae5a88032bf2564008e08028d9044e988116080074b00982480b2a1641800da07624c0048080158f0200e4801c08021d700e1cc8098080017f078bcc806c08095b7003f8c800a0806f2f00c480803238668c000c,
  0x8005cb019c1c80fc08026ef00eda483781fad4c01f2080051b1b155880400830d970000a8800c08118e5000120801e464dfc00060803551002328802042c0c8008e0a97dc00240801709038e148036080035f00f3a880060732e40018339354000860b6e400100800edb32d57c800c0dd61c003c08017f500f5dc80720801d6903b928800808011c5000ea8809c08003d11b91a0802805c1f0006e05ad9c00d82331ac004602ddf8049a65fc9c005202cd60001a08003df08003fb00841d004008002f5007c4480ae0800757040050806e0f66dc03a80801f0f0c962c803003f334000c080854b006604802819b3e4000698049000120c645c0018080556f004e24804e08000f1045ba0802a02f8ec006008008a502daa4801e353bb0002c0802cef005fd8801605f10c001e313470000608001b724bf948030080cfef006f6c800e04d978000a,
  0x8000e500fa00802208008f507980c813e2d00c0000c080006106be088032080745d005a7c802209ac80005608078a1000ae48058020d0c007a080af8b0069b08126082a70300007480666e2dc800b80902b71000018809c08004c7059d30824c07279800384ee8e8004208005db8690fc80220f17a0001a01a7d40036080009d03080080060468ac003a252180002a08032c90341ac80181d484c007e080089b0ae6008098081423300173082be080011b1e780483705bfc8c00261177d80046576b64005c0802b2706e9a48060a2d154021c5071fc003476a27400300d7c94001e0800047080020b2bcc09003608193a500033c804e0800dd52b6f208050084764b000040801c05ff28001208004e10054b48006080b5730062888032080069d786e4480400927cc00204b562c00fa0803c6b0003c0806208012731c4d2c806a08717cb00004880e0080184d0020688192,
  0x8062dd004f8480460801d9f19b828801adbbf5c006a285f0000182051d0007205d1d4000c090f9c014acb7b40013408013910044d881620802afb014d44800a08001991f9800801203ea6c006808000e90124b480cc062f6c00d62b132802c60802681002434816e0800f47006fa0809c4497c800760801a5100d71c80200800371100dfc809a225e58005451876000060813dc50003cc80780315cc002a08001cf00b130800201cb6400166ddd6000180df530010e080f65300011480a40c490a1000004826808000b32dfeac801408009d901187c802837c434002a0800905063c90802c0801a03026a38801e0800611092c9c802e080148d01158080360827dab0000cc800e11ec280036080043f08498c80480801bef0255a4802e08008590436208228080085d01cd70848e01a2e400180801f4b007934800c1ddc5c0018104c9c00880801ae3027fb48056,
  0x80026506a778807808074390091d880060804ce700490c805a0311c800701a94480006345f24003e0fa460000a05399400080802a9d0029bc807e17ddc0004c08658f90001688044af0de0019e46d90c006c0808939001cfc824c04d5240460080017b03075c804206687000240532c8000e08005cb1497ec80ea244858008408002dd02ae90803408006bb0093788012081ae8d000e4c8012080063d002c4080c808002e788b4f08004343d880032080035b055d44800c49955c000408ac1b300005480aa09c33a9000010801608001017353848156081f9db000a6881b62253e4000c0e8d94007a0800dd3079a008028080003b080035512585104ca080055704bdac80c008023950078f4800c0800fe90033bc8006166c78000408003fd40e7b0800e02733400820805ae502e0508018080059f13e42080320800223032fcc808a16b2c8006608ba440016080074b061890800e,
  0x800955002f44805e080c8a10002708018a657e00048080072724bc1080d20d3be401c208001670800233077ad90018c493680030080c40100019881b808011a1000e08848a964e2400560647a800360865d9d00011c80060885d83000050800a057ef4005c080062f029c1480fa0801cb71346d080c0080043f027750806e080017b11ecdc801c588a4400080b1e54003014d5ec004c0802cb70176ac805a0806b8900066080144d0a88002e08001e79d614c800e080052f018e0080126655fc004208009710db5a8800606100c00060800a1f04b64080160af254003208003770a36708006080029502e49c803c07d7f400720807075000388801037168800240800dfd116be08536080667d0010fc803608591c1000218806a641c9400180810e8900195c8116652b38005e0800a9721822c810e08000e301aa008008b86610003a0835a4001438444c0058080a8fd005a248056,
  0x80903100030c803c7c2b940008b01b6c002408003b900551c8018081666d0000c480721c60a800125d6cf4000a080011b07f800802c690908004608008e1003dbc8060080062f0e0cf480480800fe915b34c802402f24400020800035497c80805a4deb94002a08002f50a1288800ca60a2001024928e4017e0dc0200036082dbcb0003cc80020801777028e10800c08005cf003cb880124058bc002a0349a0003c08476a500008880e4a1c7a0000a9a590c006e748d300030c7c2d0040808000e36683c0810869cdd0004008029f300711080200800653008750801e07e61c006c0800a21057fc48022080017fb40d68802a3f015c000e080219500d4c8802e0800c6d00f24c80182f60dc00320801421001e68800c0800a8b0aa9608040080006d078120803c054828001e02b79400089a3c3c001208000a3212e888058080019900a218803e,
  0x46a88008c080635f0003a0801605094c00180807a9b0058a4800608000a7adc6b880120802b6d001b24801a08004250141208010dbee80000e08001c913e4b4804001c7940020037bf4007c0823cf50007a481403f89cc003a08000c7080019902218900140a9090001606ea6c00140ccb853000004800608001f308004450264d10012021d4c00343a8f5400e0080120d0024ec86de0805413014d88802a083147700005c80401b42cc00020800bcb3f9df08034081a2af000d38810208027b90043bc8090080f3410005f4801a080025f0183d0802a080aed1000814801c0834fc900012c804408082cf0008cc801608213290000f0802008007d3006c10804c15b3b8000c09222000440800377007e58800c9d1fc0000a0801c1303620480180801459090474814a04d2680012074a3c002a08039ef0007b080260811e9100112c80340805093033e34804e08003df00792085ac2b9b78028e080030500a83c8048,
  0x2d2a400120bfc20000a08000a3080010f0814d5002004465c005a779b580066080bf33000f348042080fd510003988034086448700006080ba087ecb5000024807a053a9800360f30140010084089700003c800c0e44ec00480803a0302fd0c805a56c85000f64b70bc01880802c7700524c80b408010a53591bc81ea0808621000a6880aa080031d00525480340801ea101ead4829a08007d30126d880d408000b508000c102f201000c15ad98005a23ccb40036080038b0468f8802e095d97900000c800e11b450007cc4bc4800ba0821623000c0c809208007b518c94080d202b774002224e9b800180806ca1017e98802608000bf08000e5034b5d0058d33b54011c0426140024080d1d5004b2c8040201edc000608007f70dc4a0802a0396840002091b4dd0000388088080083f060fa880020800c2fa025bc8058080003b04f0a4805c4c8754002203b89805600273580328,
  0x800aab022c308016080047f1c302c8012020fa000660802f050017ac80da6f8a20000c13c978003c08008a502c6f0801e0980e400365aeac800ba2866e402100800337005bfc82ac01aac401f6080035f009bd0806266e3a4009c08004ffd9e8fc802e0806427001a58801a01fd24005208031a90004e08012033f540066501990005a2ed7b4003c2977bc007e2ad4e8000212f03400760db3180002b74cc4004847ee7c000a3c29d000420f885c001a0800f6b3dbba8801c08002831e1bc080c67923cc004a0800b030333a081540859aa90000a881f4080881b00d37086360800841020614800a0800a670876f0809c080013d11113880126c0ccc00181cf0ec000c08003130082ec80181daaa40002086a3800640800097041370805008000df012070800a080649f01fdc4800c06ff0c004408007272a209c800c,
  0x5b8d4008e080033b3eeef080120800e5d01a97c80140bb7e4002a051b30006c080a0c90047a88018080a12f0027b880100800b47001f988048080d1950035e8801431baf0003a25391400660800355004290803e080024108002810341cd002a01d8c0000484b028003808003f1d5b28881e60dcfb400e408001991134dc801e092398000c08004cd06c020800c029ac8003008004b1088a18804609067d700003c805a1cced8000e11b6f4004223aa78000a9feebc00121393b0008c08032f3083d9880185047a801fc08004cf010b30847c1752f8004c0800067080006d2505010054ae1c980006756cfc0030080303700b79c8150080172704dd2480cc080a72d0018cc80b63aa9780132373304001eb46068000a1ddbac005496d56c004a0a51a800244eda3000240838a8f0002f8800c0cde50003408000a3230ce8802c,
  0x801ebb04d4b0800c08005bf0083f880043087f00014533908001004213800140800b5d033b008018092aba3000010802a0875169000064801c098a8af00000c801a0800f17016c7080460348fc0030081cc4f0000e480501badec000c080ac930011d4805a0801723000fb88028038ad80044081b4ff00022086f0080296500070082820803e29028244803c08001c1041794802815a7ac000c08881b100006c802a6c77b80012322e240098b5676c000608000fb0747e880040fe8e0002667ec64000a0800269465900801208515d50000b480789715bc00446e5b44002e0da8c80072057b1c002c08045c70245e480282516dc006e080422f00886080de08033fd08ad4c80100fdd0401bc080009d31b0cc8542078a78007c0806d93000810801e0800443061f74803025647c00125905b0001803e9a0003808008ef0edcb080e4077908001e,
  0x35c3c0018080469d0005bc80120800115080024b05c069002e080fb4700018c80020971edd000028803c08d90250000508004331f980068081a759000a88802208092c500264c803e0bade803160808d370006b48378080085300347480260823c6b001270803008033eb00121080280800133cbd60082482dcb30002402afb800166fa89c000c080060d194f34809e3c3778001608007c9001f74800208031ed004a18800408055fd01269080560801c09001a0c8024080d6a5001f7c8012161948009031fa68002408028510ce6b0801e107fe4008e082c959000168800c080f77300018080242a95e80048080034706a33880140800a67012e8080c0080064952d30080060254ec03f45414c400660800a819d1c40806008002bd15768080ae08014b1067a4c839811c30c001c0801933005a3c804a55028800b208ac7450000548056080065b0556a8800c080010f4f4c00807608010f316e084800c080033d104ba480b6,
  0x80138b006268801611753400500f8ddc00f412423c0056ac3718004602f25c02180800f25228904838e036d800018193830003008016250147f08122bf380c01e6146660001e01feac00b416aa6400283a50540032c62d5800187071f800c42df93000e60562b4000a08043b5001c508018019d400008080431f03fc50800a01b8640032081f4630012e8802a0811d65003434800a080022300b970803c0b95680042200dcc000695176800c21efa4c000a08024df000ab0803208041bf0007c481300265740002080210d02b71883e808011e7003ca8801448f730005e0801a7b008f1c80060808495003378801e38cf7c00300974fb900000c808c4ee02c028805bc34001c08041150153fc802a080206903e508806c04338000c054c90001da080107357f9848036080e2bb0001208002,
  0x8024a1004038804408009d900ab70830c0800ed50388b8827a0441fc02b2722580005001f9600012470eb400040624540032080d463000670801c0338b800240a23900024080786d00049880120800d012263bc804e08c254f000078800e023a04003c08071ef002084802e08028f70877f88014042770003a0800a6100270c80060800a49805050800808001010459e0801e090c14006c08001f3080037701787d04fe08095170038f080180404e0053208028670171e480124dc088000e080e447000e84800a080087100c94880080801073001828800a8af3e4000c081d2c100059480380800dd506e17c800c085cc3b000044802e0805b19005838803618840c00420800d3d0074e880421b3624004a080006108e600806a066e9400722cb278000665e764003c080096b002034801e08003c701e198809208022e10387ac80900963bc007c08033830037bc8020080154303f0d4802a,
  0x81bd7900101c8010c2cebc007216f11001320278f4024e07b8b0002e08004ff09897c808a0b39400128080050b003710804002f7f00162080b5ff0060b4806e8920d0001e086445d000044804608005cf00373880301a5f68001401bd00007803a250004e08009490058c48078080047f01f574801eabe00800820805bf300291c8168085363500005481560802159009588802a019d94001a086823900004081242b252800200802f09001af880240803b2d009a70800c08001f7a8ea0880d658c7ac01160801e4f00ce8080c60804b65002134826208014d51bee508050044570004e0804357014954805a07bbc0000606de0400103c4ca400660800d791bceb8801a024a6c002e08018d7031e78808c080326f002d20804e080878f00040c8010080025917db3480420803ec5028f20804a08002510953b4807c22e7d4018e08019cf214468803408011690ddeb0806c,
  0x8002a10060608140cd71a002fe135f24005408005a738ae34800803127400a808002a1013b64805208005e703172882e4080591b006890805a9bca74003408172b7000fe4802c08011590039048070080062300dc8c802c1c6b5c001207b6200010080060701df40801e08010e7013d4c802008006490030d480222d0300000e45583c00341e9c54003608009e30357908078080e8370047a0807e0a83cc01800349ec012802158400de01b6c80492035134021c06d154000a0800425648708801208002c501fcd4804e448cc800189702a80056090b9bf00002c80160800653060ae080180801afb0c1a10803c080102b002778800808020ef000ab8800604df9c000c08004270067fc806c33264400100828d1d00033c80360800fbb07f7a0803c08005950028688014081fd99000100800a106d1c0042194ec800540802077000840829608dfd230000148030,
  0x177ac800200832e4f00015880240fd0300042042014000a0801ad705563880924f9d5400640e7054046ad81dc800b8080019100fc488024080013d16206080540493c8000e52123400d69c39f00014081b0b30000b8802a2682a4005408029bf003b84804808002f9015ff4807008028c102c0dc8032bf0cd8001620541c00080b107c0028084883f00036c803c48d644001202b2f0008c0a8cc8003642673c0040080011907d2a48380c02e3c01720800c25008b9882a608025cd01c4ac8014089fb6f00002c801c42f48c00de090b40001208febc00540800d3d008274800e0fc6f8004217dc7c00060800a630babf880d015aa8800b62382dc004802648c000c08001914fa264800608645850000c8802acb44ac000a080031d014520802a0801b8301035c80249ba924003e080cff1000f388034,
  0xdb28d403860802c9f00223080460800a9fc06aec80a8171d74001a082b439000ac0803c080005308001bb16263900220800b47003dec8012085e8110001e0800247fdf4003c1bb8e400420e7160002e0808e7f000264800e0ad0d8004608021730025ec80560800f29007810800a0805383020cac8092388808003433c870002a081886b000d2c80261913f000840810d1b000148804c08475870002d080323563e40064080050b0a49ac80ea11f01002e2288c5404fe15f270006e080011525a24c80120800653003c70806008079af0003b0802408003b92275b880164d172c002a5aad58000e080dcdf00098c801e08592f70001108004086d780042080116f069b34800e08012af0297c8808202a38400803e06fc00301fc744002208072ef003d2080140804ccd003aa880120802e9702114c801c171da40104100006b08000a3025f250036564f0800487bf3380010,
  0xba636800240800745021c5080ae0222d4001c94757400420b44f8004a23d52401d82f5b2400800800b5d099d3480b208066f5012750815c0803cd1000918814437b6f000e40801c550023288156080276b002b74814c0ac44400060800abd002468803c1bdbe0000c0809343008c3880102d81480038b37cc8003c08001b700d4c08006081d9b300184c809a08013d9000d80808608567d30000348250080121d019c4480080800be1004864809a080099b002e50800808000490d0480801e03efe4005e0800ddb098c2880aa054e2c00e20815dd90006908050080008b23bdb0806608041ab00091481180d67dc001a08006b90067a0800440e528007e0865b13000024801a08026690e321880ee080064100c09c834a87144800286d4898003c9b3e50008c190a4800280801e2f0036488062080014b00da8c80ac4e1b5400920800a130230c8800c0807a0f001210800a,
  0x8031c3008250802a0800a3db51fc4802646e47000b2080050b013e2481860800b2d0013e08614c9ad48003a0439d4006c3ae24c0020dc052c0006082da250003a080241d49380136080220300726c8132254fb8001408006077ec520802220f69400242f11ec000c0407c400020a621a500000880120324bc009408002bd006f54800208248ff0008d8800a10212c001a0800773013be0801e02cbf4006601e1b800660350e400e2036f78024025525800ce6504dc00b208005d500475883a4080038b94c000806608112ed0047fc800a0dbae0003c3409c8004e3fba9c002c08001cd01a924801208f690001c080002508000890671890002080112700446c806c082880d00010480520800dbd320958801a2388ac0006019a38001c0836c2f0001208032082c19500046480060240b0002a2e19a40034460efc003e,
  0x8003fd56ecf0805808005bf03d86080800bf32000280b6af000360c9f84003803fcd4001e08003b9005f98801e080032b011b6c8048097ca79000014800c0e14f400120951500016080046900453c809ccfdf44006608001a52c088080320801fd302213c81da560fa80046080035f03cabc8078180ec40014041674004e85fc480042080075712df1c80040805989001974804e080002b090600801225350c00d408024fb000d84876c080052903b9ac802c1da134000adb65d000129c674400440814ae9000e74807c06b664001a83f608003a080275303c1bc8050080210d0aa2b4800a0280b000062a76ec002c13e9a4005a080189b005c68805a13a0fc00361250c8001008044590020888048024b58009010009800440802ea3017d2080100821229000840801432ae080004659c70000c02ed280024,
  0x8004cf04125c818c201a5c006814803c0004082946d000174807409f554004e0801f6700096880349ba930019a635d740006206ed000181444000004083512b000138801a080a5d900614c819e080b8bd003698800c08028030011308066080159101046c801208037df022880801c021b28002438fd00009026ad20002c04eaa8006c7b2410001c5dc108001429aeb0004008068b101ba50813e080092b11f63484da08001379401a080629e339c0018945ca4002e11cb5000a201c524001a08d0e3700005880060804369022774803608006a304136080c47abb78008a08002e35087c480020800dbd04f3c08012080254b0043dc800c660b5400240800af3070bd48058080017504bd44814a44a168004808111a3003408803e923c14005a080107b02db98807e4cce8c017e08007eb29f040820ab2278c036c08201ad0007d480c2,
  0x800e9504bb348014329b9c052208001b100cb0080a602aa5c0024062124002a08000a7129b28805a189984001408000bf1fbba4800a08003e5080047f005359001408008dd001a00802a01dc4400060804859001d60805208001cd080033501c11d0008100001dbe0d5c800a080083f129918800208005fb0094b4805259c490005a37f32c0030080bd5900041480781028640008080028137213480463c5eb0001e1344e4006e0800a810284388102080300101a9bc80180746ec004608004a904b3a882965e506403f008030bf000ac4813e080448f001090801210da1c0016080033d007620802a080080501230c80068065800036086801b0001ec80bc0d690c007208007570a1db880a6080aa570014dc80f0ac09a400020cdfe8001037e7f8003c0845bc900039080c8114ee00010dac340004a080b1d300735480243c9964013c08024cd0026ac83904eb94c00c0,
  0x80386f07896080120d331400020803d03000a78803601c7cc0060080b5d50018ec80280802f7d0008348048080aceb0001bc8002085c89f000068801c0c1fb00014d7dde80024080007f0e4c408042084868f00013480040826fb30000cc8050030f74002a0800c9d0c79c080040ef8c800300803b2d001758802a09a44c0012045120001a080031d005fbc8072080f02f0003b882ce0818cdf0000b4827608009551944c0806c0800223009b88800e08000ef00ef6c8034080013d01de2c80080802ea500050c800c229e14007c0a16ac0054080c203002d9c817a0801f7b090fd881ee0805c870255dc8006042f400012080128f0560b4805e03db600026080169f0046dc807808007ed0033f48012044d8000720870e6b0001b4801c30035400300800af1006a14803608013450045a88104106910004808008e1003d00819008004c100eee080185b4430001808004ff53178080260cf45401e4,
  0x8018370188c0800c555818010e401144000608002bd17f98080580800709002370802c0801de1017288808e0800133080026b0253bd006e0800a57121780813608053f3007c44801a880220002808000c1080013701f951001208003979b9454800608002f500ada0803c08058ff0005e88042038cac007814bfa4015e0867d2300002880d2082fff5000244827408127a3000b9481a66ad060000a2119d4013e267e700038cfb6e000965ef2c40076080adf5000b88801202646c00205b24840016080010d0111a88042154d3400021aad70001e501134000a080017b0df1a08012055d34002608064270002f08046081548b0004a48032080222b095800801008000ef0190208030080004308000e3044881000c08020e7001ea8805a3b157c00c2086ad0500007080880803a5b0040e08018080016700c090884c080039708003fd00d5a90060122058000233ec44001e08f66970000288076080ba610003b48066,
  0x6dc8400c402bfbc010a08001b10ef120837863e090003a0249b400140b845c0022080402b0087908008826780008a080025f012bec803a0801cf3127cc880660265d4001802c10c004e08011272e4160801a08009e30251bc8040081f4cb00008480080800eed01309c80c002d37c001e76e02001e0096132f000020800a080060787e7b480386760640022a2076800562869fc00f401c46400d808b26bb000024834ec5fe08030201e22c001824c31400780800c07009904802247cfd000243e59f8002a080062b0b17ec804a056660004215f7840034080055d003ec480382849b4001608000a74f5678801e0800301086b8c80140803fcd02f1d48016080038b07b978806e080195b002f54809c080026b0b5a84817401b4f4008208021a1003a98804e0803eb901fa1c80020804735037d98801241203c02c8080003d13680c825a,
  0x29c7f8020e0d5cb40072080217d0103c8817040f508009408000bf0162608026ac05040034082842f0007bc8030080580f02affc80fc07434c017a0a8ea0003e058d2c00160801d210007c8805a247f2c0008081254b000f8c8012290d7000047a614800b403d3e0000801a810008a01e4cc003c080467b000c5c80460800e5d0061c88036267ad4000808003d10125848052080013d212ef880381fa8b8002a044624021608005770029f882c40c08e000d251484400c61777d0005e080074534f11c8060080007f1a0bbc80680b7aee5000004803a05d8d00014080006709cb68804e0800ab50045ec8040080065b010a34806217640800e208054c502f6f4806e286c88000408002ab3ee1408060080004908002f915fc010006700344003635f1a801da080402500324c80981d1074002e14c8c8019208005810cb40c8014,
  0x4381340012122c60005a08396a9000044800a0465a800c008096d30035b8804e080443f00216c806005c94c01a01afc74000a8af4980024080031d1f1b20800e0800b2300423480f40802b3100183c800e106fc0003c2032b8000c0804e17000b308082bea934006c08054490180cc80381bdeac008e1fb288002a080008908000c71d18c500c602f8c801ac080069dcfaeb08202127a040350080028d47154480fc0800757009eec801208023830393508030084b03b0000d08048081f83b0000a0801608015c10e8cd480420800581004d108018080baa100570080c801c3d0000a059214000c08009e3021e04803c96aac400b41853dc0014080bd190002548060080011908002f507f01d003c08000e308002dd08c0b500045f868c000608005b3003cf0801202478c008c02b8c4000a0800455009d20804803039000140800287011a5880347c63800092096ff4029a,
  0x3052cc004608023030388e08008080895700083080280393c0002aa8e31c0030080028d0151148050084e61d000034808215d188001e080068525cdc4802005fd74002856f0640056025670000a2f844c000e6af340010c08cce80098083168009c134fc001d401e54800f408001a3009750819a080118d0031e482b2080181d0523d880a206e7d4002833b5a4003604a23801a609a1e2300001480360800679008ba08010051cc000122e5264009c04e60c000608026cb0061f8805407101000060806e3b000dd4800c081187f003f54803c08020ff000e9480480a7b2c00084613cc007e08001cf5870d88276080531d00fd6c8064080293f00336c80320fade000160800b035a39e48078555fb401100b89540300ce07ac015444ee54000c080026501c04480443d1b34000a2c314800c2,
  0xb29c1400c20800199080023900c929026406112000ea0800eb70054048088080283f0336e480325f19c8003a0802d4301086c82121ad680003c836ab8002a0617ec0118080259700b8ec81ec34a604003c22b9fc000208011a100a9d080067743a4004e0248f800780802cad002d588040081479d00367880020835a8b00027481788fcdfc002a1e41100012c4a43c002a0ed61801ca080b9a10002bc8076201348001408003f50040d08040685770017001dbf000e40835ebd00050880c00983a1b00002880a00800115082cf8802a06e1e400626ae910005e01b93c00140803bb90335ec801c17b13400061075080056080227300e9cc8144080e8e50008a48018b8be44000a0802a1d0053108066080023304e99c801e767bc801d60ce684016c08007cd068c1c81945d81a402e6080e68d0002708008080153d021680802a,
  0x8013690025dc816c02d3e40060052a040018080be090054b4802a0803bad01fed8807408000fb6a603080180a2320000608025f90008fc80480f63340024080163300dc24805a080658d003628804208089fb0001dc8006450308000402dbd000240812739000168839009cd47700001880de04058404ce078150004202c40c0002752f98003c08017d506edb0808808006f70836a080720a5e640038689fcc002a08014d5068a3880180800167024128801e0785fc0090080305900322c80060a80a0003008002ef6e218080160800119080014b03399d001e0933fff0000188008080080f004b688070ca3ab80014080489b047600809008004fd00806080520570e400264c73f000245de22800f4082d6650000c0811408012bf2f1df88102376614003c28055400022a36c800180800269340b6880180811cf5001408807e080280d0577548040dbcb4c0048,
  0x872e6300006080500802905001ac080a24f8fbc002206e6880012080ff4d002d24811608d8fa1000028801c0849fa3000090803618f504007a43c87000e2080621d0277a481b205a38801480800abd003d3885d20800265011fa4800c0fb4c4002e080080f1d5380801408083e7000988804e0805f65028684802224e53800124bf3840008080040f0129c4805408009ef0b4a6c80280dcd0400080801e95086ca48012083e41f000268800a0b21ac008cac20d40016080137b017ac08014672118005a03c794003a080552700081080ea0800a7f002afc80b6080028d08003050215510058c59e8000143982d80058133d2800900800869ac1148809c475d10001429a478001e0355ac007008006f116db7483bc0814c8100064c80400806ef9002d6c843e080ace700b898801852a178004201f83c0038058e6400300824a5b000124804e08003d10c07d88012,
  0x802b4b096eb8805ca32a60009c080008914fd9885b260e17400460807f4300022880380800c890054c8801c0800653009bd080780baa20001e0812d0d000aec801e6c3a38008c080201d003e9080460807925007c5c81fa578450002a0801f9100d87c80b801b8c40014d358e4004208a05430000a0801c828f18000e0849b9b00005c8016080003d08000d30ef0a1002608018d1003bfc801005178c00720f1e90006c43d5c800205df3c800520800305008ed4807e0813fdb0007f88030080015b080051b00fb290038081aa370000f88046083091d00006c8080080f40300014c8042467d980064080017fb3e170800e080074f04721c80be0800c832190d881208202a803868b0c1c008208001c108029882d808026ad0498b880960211c4003603cd4000184c9d300004080042d0156788030688a5800020804e950010fc8006080652f001e58809008002e7037cb88034080f89f0005d08018,
  0x8428800080815661000ff88034080017b021b10801e3ba27c001e08000590c6b88800c080089b0267c080560248d4000c08b33cf00001480040578f4007408025e10012ac804e0800d210123d0802a08002dd017584801e081c28f000be0813008000c118b70080aad110940168080079f00a7ec854608018d7001250803a080008b24c6cc80d80ac4c400060801eef000ea08044074cc8001035f9e8000c08006854b9f60802608ba079000094802a636640005a114a04001608018490034e08078080038b08004a9010711004e0dd874003e08002f51381a881840800fef00fff0802008016eb0013d0801e01ab64000a1f6740000c08052c7000498804208082df0074f480120801591000a808020080022d0067c0801c080267b06b2f880720802173001ecc800c080306700054c801e01b570001203c1d4004e08006d3002c1080320800029080049d07880d00162ffb800024080062f14e3c8807e080029504ec548012,
  0x14503c000c97b164000c08007db08d4348022681ab0009008b5bc50000908006c477e4004a11875000280801d0900ba60802008017091d4a6080a6080025700666c804e0810c3d00079880f223b2d4000a08000b501cd40801e0801459004524803208000d36c0b60802822ab500026080202d0022e483520272a0014a0db84c031209e418005008053f5023db8810c080d9a9000330806208e1fc001e030c500066027dac000a9b4c30017a02f094001202c3b800060805d41000bac800871fb54000a7711980014080030502e5a0803a0f4f740020084802500004c803008004ff05ac44803c6447f4000c0804541007f7c808a6e2aa8001208080470018648004a64e440510746a54020c3eec940046082a1db0003d8801a8201b4001808024a100b1c480a80801b231eefec803c080426103d61c804e080008908003df0386b10034,
  0x588e4003c37f59c000602e620001a08004a900efec80401077fc003c02e86c000e028fd80016080d387000a14804a0810007000508801c0239a0003e0804f2d006c0480220800b0301b720800612f48c001e08019150a144880540814b010023d081920860ac300003c84ee080637d0109d0800a08010f102ee6c80801ec83c001c0800107023b148002080b37d001ae0804808047290009d0800c0768f802b60802ba5003a8c80020800095024928801808025d90d71f88004080150b011f70800c162c1800c84fb208003609c8feb00001c804608003e502013080260800a1f4528f4808208063670007e0805a5740bc00060327600048080052f00e5b08002082a0bf00034c84c673f2c00008084daaf00007080480801139000f20803a0800a57004314802424512400360805e85000558803801a638000407b6000048cc7470020658075402be9c9d880042,
  0x16ff80003001b060000c080fb3f0025f88020a8ba2800760800751016b0c800e080b80f0007c082d0080acf9000160801211278c004208007db0255388016080010d014dfc8018080068308006bb0045cd0018080076d17e7f480660809ca300096080481d6310001e1e9594007e0800d0f051678805408042f1001c50816a14faac016c40e03c00b6ad3b58000c080366d077c80800c0801f0f0053c880100823c57000078801801db6800308b7cb8000c2ff2e000e43665b801ce0800b23136bb48060080032b0106bc806c0800db701fb9c800c08000d32059a4800808025f70bab84803609c66db000010804c0800053038ef880201f9a7801ce0800e5900112c84620800301021ed8804e20e2a4001c0b39340072080d187000120800e0809fb300025c805a0801741011ab08078db61a001fe0a140400101685f400060ca0f800540e95b00012080685901b8348024,
  0x801393001b2080c60800167055f5480c4035664016240096801400949e8007e0882f4000c0801bd100148c807008017e1037c8c808a08688000660f1df4001a0800f59072e8080420291a4009a08085b7003b5880061f1484001e12f78000620800ac1002aa480ee080008b4fae2084a4133608002a08002ef00a80c801412df54001608003130c4dd080440807267004a3880480801091121528800608ac2c00e23ecf580044d5cb80011a025c6400a608000d3030c0081440800dfd03e658803808584fb0000c88064080007f08000c505a3c1000e24ee0c001854111400240849de700005c800a08001c13f607880600a912800300800f9514b6688002080871d000cbc80169e4978000604e18c0024c1cc2c00380803ae501b83c801c049d94002c04c54c06b41e2734003c0827b5900016c805a08010f1000f208016080097709603c805a,
  0x8000c708000e904c4a10054080395b0055f8804208033c1000564808054e0cc001e0805f47025808807c080156b03b340802ac31d1c001208001cf0548b880da0800679045754833605774800e44b866000e808006cd09b970801e0800f2502a654802427273c041cd33f4c000a08085a30003c0803c080035fb21cb8803c08010f3060db0800e08742ff0000948028091a94008608f3a800820ba33c001a08002dd0800449004fa100ae084e32f0001ac802e080033b020958802408004090d21e08008603f70006608873e90000dc814ea7ef98034e0469ec003e4358300024080085f01bf68802a03049400341c077c0044084515d00008c803a08007cd0503d080742ac0e8002e080040700846c804a08000f108002ab067dd900180800fb5002518809c020b30008208d7dbf000024803201feb801f0086cb800200800d5500fec8806a0800047168b6480b41e008400140808639001d448042,
  0x389f40096082a9470001c880200804b130006c8807e4654c4006c1de48c008e0800d4f0011588036080064d27cd5c812608005fb0c3d5080140846c310000f8803c080561501f190804610efe400360eec38000c0e25c0005008007edaa59a08012080715100591480162589f0004a0ece9c018c0805da90002fc82da0806b9300129081340897b1f00005880285ddc6800241e47100006046d64001453272400302b2bd4001c081225300021c801e0800841ad6268808c08009350abb3080f4080006508000e30b203901b808dcc801a805224800cc0800a1f009450801228bdec0054056f3400086d9f4c001c081dcb900021c8008080065301437480a210c4f80064080002927e1608026b3440401fe08007d324cc6881ce080cf3b001874808a052b88002e0818d1f000e948008080102b08e74480100811a3d0011348054d302cc006e0841be1000428801c,
  0x800259d1a3f080184e08a0001e08019ab0023c48054080044500bb5c800666735001aa1a2ddc000846ac8400421e86c8000c04e9d000541588b8004c080035524cb10800e97b2b40006094a98003c72637000486dd5c00016080038b13740c81460490e80288342bd800360802203000bbc80962fc7a001e608070e50004fc804808100e10001cc8040080804b005d24803008008bd38bee480440b0a2c000406de6c0012080018d03d890808a03294c00a20801f4903f4c880069511bc01464bbf8001c808006c50043d080580801ac90015c08038080067fbef990801c0806b570073f8808a5e985400360a8348008c0800071119c00802e3e84c40026080922f000b98804c342b40001a08003973525dc803008001910652cc803408016f7023154805a08877001b8080096b003f2081d80800b29001e30810a41e4cc016c,
  0x82774b000144803c080098f5ab37c806e080017512de40802808001eb0618308048080b579006ea0814c0968a8010008007270ba3788180081e7510006488170d52ca8005a08006d90049ac8342080676f005c50808208013f9000d8c80320801d99000aa8805808003d703a758806c71e440001e0cb55c002cb79ba400dc100d94001a1043c000160800a2101ffec800c08002ef01875c8026446270008e08012370090b48096080429d002628800e5229f400544ba98400480d2e5c01de0802441015dc8803c0801b9d00102080420800dbd0162b480900cc6fc001408006cd0025b4801612a5d8004e0806c5b00057c81be08006f701b290804246136c004e6d33d0003a0857e7500021c816a080269b001538801e01b41c0034061c4400b0085abd500017c80288ba9ac0002080283d002dd08016080011b080015b04926d007408008ef0018ec80705caccc0348080864100035480de,
  0x802221000ad480060803dcf001608801402a760000c2e02c800b2080039700daac806c05550c002c02ef1c0016037e48004a0879f910000a4814a08028070049a0805408043270081e88424d949700050468e50002a0826f8f0002b48042080003d0800233057d2900940a6a70003e08003c7021a3480f075be1c006c08037f700987480d82400dc00280a86e400061376d0004a06005c004e08006a15c5420800a0805921000f6c806035103c00e00801e130012f4803a080eee10037c88054080004f0704d0805a1fd76c00324ec81800100815dfd0028c880e408000ef06297081da08257f500084c81884291fc03de08005271d7370801008010a30195f080084bc7400004d4f35800920801a210059e4802a080224b0ee340800c7e905800640800059076560808c085fa1f0000e880340227a000360ca6ec000c080154100477c80b6082d2ef0000b0802e,
  0x80022d06543c80c20baad0012a0db2dc00f60634b0005c35afe8003401c8f0002608a438300006480840c5ee4006a080016f2c6778857c07f41000440aaf78000c03875000162fc5d40012080017501140081d6080690d006a1c801e3981c8000a0807b1900854480620810dd10001408034080022da63f08800c080009d042240802c28a7c8006087de38002204a604003205a100002e844434006e020de80046019a1c00683784dc019608020650060c08072080125f00a3ec804a67bf28004866f628003c08007c3008140830c67161800ba08026cb00107c81ce08015290046e8807008003b30140b88032081f4ad0006d4802e080624b01795880022b74ac006a080038b00d1a08018080040f8174d080660800c61149e74800e0815ffb002138809a043ca4007e0800551393b2881260c1dac027608012473dfaa08066,
  0x8fa47d00001480480806a0700e654801008058c1000a2c800608392cb0003a8806c04c2f000020bfc5400060800aa915ec80803402044800664036ec00180ae4a4010e08006cd102f00800e2078b4021a080585b017bb0815204c47400420800bcb00d078809a02967c00ae08138c70006d8803e388bec0006080ea710030708052089e0150000248048096dda30000248212084b5f30000688094080927d00021080ce1e492400fa081538b000120804808000b504b690802011fb900024a5bbe80042231634010208181d5001ac08078a9195001ce087525f0000c4801036888c002a08029f30bcc40815008013d52b2f60801a498134007c08000d327318c802a08000b308000c501cf21000215bedc00f0038e240070058b84006e284e0000a8080144d04217080e40800fd10c70d8800a08004a3025d64803c05139c000ec9ab40004c0807957003d68805a,
  0x806ae100024c804a023420001608006650106a4806008005cb016a1c801e0802dd301321880b40cec70000e0810b7d001544806408008db14e104801e0e5c50003c42ade8002c081ff99000da080220321e400600b15c4002a08002dd02f328806c08022f70e3b508050080835d0009508270080fd9900067080be25b75c03ea02a5a00006b4d1c40002080028d00b7d0803c08004c701e658800a0800bb732af6c8020080032b08004a300925d001803946c00420803d6f0068f0800408051f500c5e8802a0bd02400e60800fef02cb28801601a184004e0802bcd009060800e09151f300001c810e081640300059880280805ddd00238882ac080326f0049808074c624080018c2ab680018080033b015808802a0801a17004e9480421428a0000a576ffc00120800679307c688032080018d0173fc8216080eadf000aa8845c29abe000360c10040046085a5ab0002e880120811ff90001a48050,
  0x647c28001e08036af006abc80c60803cd100d890800e0e3b64000438c88c00a208110f500151880c809896803ba74e1fc01e608008db009178803418ea300030080195b01c1108054083b70d0004f880244c9aa00090080319f01c38080180800e95007b90802c08036e9015f9880160805c2f010b3c80361a33a000420807c930055a4800e2a71c0002a080007f08001331177cd0018054c4c0004088f71d000054803ccb3034000c3326c400020801591001760803a080075702ba3480ea084bf71000048804e05a3b4006c08031210264e4801892961c00860735f800100801a23000af8800808033fd002ba8801608003ad05e854801808000a7036c3c802a08089b30057a881020abb34004807ce0c01e847067403e459acc4009608076f100245080300bd5f0006a193a7c00e6084d8d30000d0802a082a02f0001cc800c466d8c006a1fc470001e,
  0x618a800260800d0100bc0c803a01b5b8009c0258c000263ba11c00a60d744800900800f471211e8800c19c59000302c7b70002a02249400060824d7b0004b080da158f6c004c05232c000e0800277075d48806408013f304e780809008095ad0044a0802a02a0cc01b60800199798ae08188047bf000e4087ed4b00006880ac11fd90007e23373c010808018e50511748044483db4004e0806cfd00154080520800907006c2480aa09c706300000880fc08008dd050810800a0803023000ccc80bc036f1c004237dcc0002a03a174008208004c103dab88030080063d02c838805c03967000a808001df0800551009281004008001330e7000814615330403100800acf0024b480140c8e64001208007c3016a0880a0080044903c8e880ae080f0ad0009e4801e08058d300d350801a08090af00035c800c2e4a4c0010aed6ec000208005a7278bc08034,
  0x8165b500066c800e0802a010007b880641cd16000380800469ad41908070080a3db0002d080680835ee7000200804c08000ad29cef881380801223061a28821e219f14003c22d014061608001e708002b30301690008080157d05acf8806c050170005e03702c0042080071304bab08024077ce8001e44538c002624caa00048212470000602407c00960819bbf0004d8804e22074400465d38d0000208090df000424806408000b326e4f48096107a48001401a3b000520872ac003cbd46440032ad4f700006069dcc002a04f1f0001e0813c9900017c802805472c0008080344500169c8016082c69f0007f880620699ac012414229c006e08000a3a5b18082ac29e748031e08434f300021480a8097cac00e4080c50900025480100801085000e04808a080011535aba0800808038990047908040080f7b1000630802494b1c80048,
  0x80004f0800239090c19003c08009a9078000800c0c7ab800b408047dd00048080ba100007f126c8480ba18bda802f66494a4007608197bd0003c08032533a0400f057c574002a080357b0030c8813608003710b5074825a08100b5001178803a0807d33004464800208071830094d080040435780054080058f16002080120802195146cac803cb7f3cc007a154c9000760800ffb008e448068caf2a400240800e5949ef4480900413b400180800b2905635c806608005db2d2f30803a812604000208042c5000e38808e0804e1d007aac80de08003dfb96be080800eb4e0001c12f8b800a408001250800287098ea1026a099a3bf00001c85ee32041000461d04840012066f0000060800db703603c800e0805ced01e0b88042090bfc001c83da2c000603a5f000140807af9003dd8806a0ba21c001808008f940b9fc8066035fe8000e083c3b90000d4801e0e15c0005e,
  0x800a21010374802003fc1c00240800c83054b0c802208014a100c3a880320804283000e5480060801e71046a188108134fd8000c317de0000408010fd018e2880ce08028bd00787c809c09971a100001480708b9b54024c04c02c0180a3575c000e20c9b0007202ec64000c0bd6a4005a0b1640029e08018ad0075cc8060652a34008053d29c000603cd58008a2608340010134c4c00842d7e5400300809f95000c3c8018083aadb00039c800208001cd08002e3010679004e0806e8100022480067780c0002a0877bdf000104800408002a503bb748008080028301c8348048069acc009a08007370546308078080fed7002a6083ce329e3c00340838bf10000548038104474005809cd4bf00000c80683c2aec001204e688006c08002418cd5b0800611a19c00240803e2f000f8c801603627000bc0800e9b0bf6a8800a0267b40096,
  0x8000430800175063061004e04c974001e422b98002c080112d0019d081960a3434006808008f900217c813e080229f01a248826a0814d41001174807208009f70038c0800a96f7d4000c057624001e086e2cf00010880180804cf1005d7880a2080035b078ec480bc0345340016080010102bd40800808017cb06a030805420b4380048028bc8015407ff5001e017d5700024080189d01c638815c0800d3f002a90809618722400de0800be901c908804a08006c5002f24805408004bd04138c80040c4d94002608007db060ba88048453ea800240717400024080378d0352d88042080296f00dfac82b0080007f139884802a0800bcf062ac0805402f9580150080094d9a3968803c080a6d50016808014080110b000de880be08026050043bc8050283afc0078080312700330480123d95880006080a10b0003dc8012c7cf78002a07d23c00125be3800106080052f00a19480d8,
  0x2aa34c001e080028725913880c0ac1788002e0801145004bb4800236408800480800f290036c8800a05e29c0086082391100006882bc207c30017608bbc40046752aa801a0083c2630005488442b4ba9c00540800061295c448002080022d08005d100c0690028b6cf28001e0a8a74f00000c806c080189b00d524801e08027350a80a880206e91b8001e01b64c000a3bb1e8003c080062b0032408018080007108000e503e3110036025f5c0002080349100056080120866ec001208006cd038e28803c08005950a22608004081a785000a0880185d07f800e0080e753000b98803008005ad09963882ac0800551005830805a944e9c0090052a3c016e0801f1b00f700801c08003cb0267188012027984004417fe0c006456b25401620800df30d2d50824205fbcc0048c6af2400340cf894000608064c700115880021dbabc008802fd24002a,
  0x82f87f0009e480f6080a14100459080c80808225000b0080b8083931f00027080aec22a34017402904c00500836bd10000ac842c061b44008a72ca4000de0311e400100246b4005c19dda400120fd85800480805e070005c8804810b758006a2baed400fe0811d35001408800a08007b5018c3c803e9c0e38003a08652c000c080d891005814807221640800060800e17007f2c802c0ac22c008408002bd05a62c805207baf8001e42bc040104080b821001f9c81ae1bb1180330060d680266c6359c001e0800a61001880802a080032b007984801008043bd02f3dc8044080239501ca2c800671a118001c08029ab0081c0802008032c90518008022082b3e70004d4801808028810085ec8020082847b00007c80120802e03009a28805808000290bbc38802c42bd20007808000e544eff0802408078770007a8800a08005e76ff9b480020809acf000710801e,
  0x80141b0035748076080019100e178801e08076db00666c801e08020c50013b08002080072723513c804202d508003c2c03b0004205235400109515dc0012533a4800240858d7d0000c0803808038e3000550803c020468000a0b061c005c2ddeac002a0e9a68003c828a40009aca37dc002408037a30005c4801a08004d51431b080542fe4a801c2080c03700045480061b4748000408014b1001110800608010c900102c810808007e11d59ec84a004bd04029808022f7001674805c67e35c001e08078590051d08042080340f0351ec808e08070bb005670801e08002ab00efdc80300800b1b00ff3c801899e91c0018422c040036080015b440808807858ec4800241fbcf0000202e504002a080f2b3000a48801e090226f00005c8060080022d07112c800603cdf0002401ddf8001c0800083080035b0b9a3100020815c1f00067c80160800f6b2df3008042,
  0x23d26800c416af10001e0801549023b5c80260803ff1000ce88012046b040022caf3e0002c9ab72800040800a3d04374080260d762c0004d7bcec004e02c4f0001e029f3400480800209023de480060800b29178e78804e7c6434004208000bf0d9728829c08027b30013a083480813405000170825008005f300489080fe0800397030cf480460801ef7000948802c08039e5015f5080580800265c35fa0801402d9380046080332f01557c804832199c004e08006fd00ac80802a08773bd00002480065d7f2000320c9a6c007c0800593074e2c803208000ad040120800c55ab8800181fc9d8000a08214870001ec801803bf640006080060d46a65880180b0e68002015e368006a08076b50057e480540801c2d07140c80b4080768b006864846804b77404f410b1ac002a0b6a2800104efd08002c08066cd000250801c1019b80002,
  0x56d1801049a93700048519340001c08007c904d778802a08006df08007d3002fc5000e0aef68000c080020901b580800c080148d004eb8805808002e301b64880aa08035bd001144805a0801b830077b080960802681007814800a0cd05000f8bffd800010080007f11d4e0801a08004e102399c8030080025f02d0ec85ca08043930004d8800408002d70485108054080051b00b598801808fc58001208008dd0038f480500800ec3003afc81540801ce105db4c803e080c59b002c50801202f42c004e080127900fc5080402b79d00008080062b41c62080281000047034cb0805c492b98002a145084004e14c2e800520d074c0090080038f11c76c805408005094067f4809c080368f00938480ba08005770a55d0811608185d1001f1c83640801f7502879482e4081045d00049c80e4085e4ff00014c802804857c002a0800c412e19b880141331c0004e08395fb00004c809c17df94001c4adf5400ce,
  0x8038dd00061c841801da9c01da08035810077708030080328d00225080bc15ab0800669397e4002408c60c002a0cadf000160637ec0044865c5400040811365000234836012660c00381490cc0024082776900017c801808c69e500007c801c04dd2400500801ec1006304802a0360e0001e0801345001e2c80184c8ecc003415eeec011a08000c70295c881820800fad003334824a08001a5a02c0081c2080010d100704802408152050004ec80680801e010d185480040800ce3042f6c802c04f99c00240242e4000a080417b059988802a8b95fc0044d05cc40018086e55d00002c80a00801a6902f1cc806201e39800cc080002b080015d1d4e01000609f4833000014801e0801c090026988054669fb0002808044c9019bc0824008000a708001510297c1025a08968e1000044811e08079ff000b7080865b0a84000c082263f000304800404503c00cc0801c4b002a54805a,
  0x8131950000c0802408046c90006188014080f455002b70805808002930800373012ba1001e0888e4f000024800c4c101c00021cfaf8001e08052a5014f5c804609d5000020145f4000220808f2d005fc4801856e134000608008330243c0800c080160f0bc3b8805038c5e80070080a4750059b88212879fa4002a0800e3505233083120f89bc0082028a28004e08002d72bf38c803e11111000782e8100003a080259f001d94801e08001e701179080424ee004002cdb839c0022080d3150037b0807808000590800083028d4100d8080047f003150809205faac002e08001190168f0800e07946c003619398800a608014cb01116c8024080146b00236481580230cc013208234d10000a0806c0889a8000a080491f000f9c800ca81164002a384558003c0800427036b1080560803599000904803408005a7263acc8036037dd000420ce874004e0803121083970800e,
  0x7d1700030080032b01a590808e0800047080016734c885002a08390550002a0807e0800eb700cd14809608000615200f880960800295080031302b495004439fd0c007c07b1a400380800f4f01a47c8016096a50002079bb900154080391d031a5883da080028d00649482800800d21025d1c812e04b208000c080006513a3e080d80804445004b708010080002f5e2870801401997800060816763000104805e080028d0085e0800608000ef02aa448018080149f007fec8024080045d02b23c801e16e720002abe569c005c6ddac4000a8609400090064260003e206534003602216800c41a5770001408002ef9fb07880280801b551108c8800c082663f00006080bc08005d504e638817278ea9c00d4524714001c3f2f6401342d113c02320c64f8010e7625dc000cb339dc0044082a90100008c80ea08030a900071880100806c2b001158804808bfc8000c,
  0x836d9d00005480900800827004eb480480800515030dd48006080028709fd8080300800c31055f20800e0988c400700803bb70015b480180800a2102451c8072045db0006e06f3dc0204101a2c000c0802cb700062c806c480934003c0801999001ffc805e214128002408000df0c5dc0800c0823f0b00007880842d73e0002a080d4050007a48050080243d067ae480041b3edc000e0851a8001c080022300da7080c010b810001e0834879000084801e0800557003a08803847fb2800481b668801201791c804da74165c000408025f7001fd4800605b950003c080152b0184988030599328000c0802669000d20803c08002938ac07880780800f3102c448800808005b3047188807c1913d0009c080690101138880860833d0f000134811a08020c5000c28800a0802ea307ad9c803c15e034001808c983b000024801e0574800020082e97b00014080362dacb40012,
  0x80e7490063908006080115903e634801414440c001e080451303ff20802a080484701d56c806a3abc480014a546d0001608000b30f5ba4808a080004fce0df0802008007552a6890801c080bf89004f68801e080062301d2d4805603d790006c0802947003448821408000250a5f30824c08001fd06c3d8847a08034810028a4802408c2f8700006c801821f294004208469f90000488068032af80006052a5400103bcbbc0020080078b572cbc801003c2c4007208000138bfae88012080aeb90061bc8014080042d18471480cc080033500c2bc801801fdbc005a25b4a0005a0807c73007aec800c09ab63f000014804808005510046cc80960befb801b608004eb01ee9c81680800065080006716af4501d40800355009fd4809a080032b059a00801a08333bb0003a4801002c334005a0802b6f0094c88054080226704e210801a0813561001024815a0524b802840805a17018f2080901c384000100813dbf0001208072,
  0x800b290d5d888010080010708003e502de29006e92e2ac00640800d13081e1c80d20800059080010f0641710024080033b671718814c02ef70017408624800cc08079c900175083a807988000ea615cbc0052047478001808953750000a8807204472400900a6cbc00d80800d01001704800c08551c900003c806c0816ee3000114800c0f10a4000e0800c89024b0080280800a7b03e790803601c5cc003e08034370178b88016090edc002a0802e9d04edf880560800ffb00b5cc800a087b487000078803c25a4900026080875b008254807cb120040008080050300454c809608000250d70f0810213bb9c0016a37fa0003003f30000605d2340001e2d82740008ab70cc00586a1364005a0801d09025cb0818842128002e20829d2300017c82bc080273500585c812e0800a7538c828801c0803ebf0013b080660802e0d00332480061b54a8001408008bd0423d08010,
  0x3ef08007c080018d080060d0147f100328c9fa400f6082be0012c0819b2f00020880580800175080067f00a369003c0227a0009c2027e800086751b8002a080be9f0008a481da03d690029423c2e800ca080059507641c805401ba14005a36451800240804e6701ea50800e025874006a08003130069008002c6233c00663e2e50011e750d140120080040f00852c800e30c38800240800e271cf810804c0802bf9000798804e080019100bf4c80ba08021b30039788054080003b08000c503f60101340800bb7001ce8820204df34027268d350010203e974003408029ab001fa480021e46c000120549ac000c02bcf4003c08024d909e6e480de08192e50001d0804e0800ac1004124804c0800dc7003e4c81a6083d6d90000508004bea9b8003008010c105bb788050070c18003a0802af10384b48020193b7c000a08001995f088080300802ba30005a08044,
  0x802a5f002b0080de03a3f40052080017f0193e08138022cb001aa281e8c004808001d3942aec801e076410004852e780004402dd8800640801f0d12a1708014080a8c700c95880d203a12c02103602cc00d058448400aa0800edb62bf90802a04e304004e08004930255a0802e082883b00081c800806eeb4006427c4bc0026080011b03f1608030c2fc80000c63a58800dc08001c108001df02517104d6080166d13e8e480280abd5c001e080028700fd388002080059f08006c5004025006404437c020a08031430005b88024a031d0004208566150002f4804a080044313cef880482305280034083e0110002408062a08e6c000c2b88fc00101d592c004a0800f950025f0800c7cd528001e0807f33001b5c80d0082536d000c3c80e6084b87b000130801208069df00060480a00801b470010a4800c080020b00c69c800c08004a30063fc808a08002e751e6888170,
  0x80008908001c1150479000a0800737cc4a3480aa083312500005080ccbc80880054321eb00130080303700477080607b84900054218a48002634d80c0012025358026e08116b30008ac805008005110337348018082d3310004e480720802f11001198803683b52c0066057b50009a089107f00006c8006080009701af108030080811d0005108006844b3c001e08032ad0027188006080876b001bcc8032080c3b5000b08804c2b0d40063008032f304b7e080e608b6840030083eb6d0005448042080074f00da5080060a6a9c000608025310049e8808e080078d30dc74801402c2dc003c1d7fc4006408005bf04e63c801208012410040b08054139068004a08187490005e480a608141ad001638802c0d44d000280800acf248340802c3daed800de0801b25016ed480a60800bdd4879208048080006b04b1b0804408003c701f0b8802a02c0fc001233b710006c551f78003c,
  0x800b230017e080c408006c500e538810408036230073f0829216c674001e1b96f000481c1e2000621beb64004608001190800841012871001a08317830000d4800408003970192b4806815a3dc005203612000a43b8208000a080048b28028480960a88e80048080028734f2d8813a0801421054fd480e40803bf501d50481ec03f10400763b34d800060ac5b4002c09d394002a08000c5039890804c032f28009808024d7006398800c0837261000310804c080cedd0062e880a20802b970c543c806e0f242800f608001b7080069d00f135014e0800a930130508026074a7c0058080475102627480060819be9000138803208041f300239c804008019c70011c480240800c2f0014c483d8163e6c01aa08000470ad718805008004bd034118801c08003b300c06080060801d3900240c80b608003ad070f58804e01e69401aa022508003608222a3000194803408002b3015fcc80360803bc30003d880b0,
  0xf4398007202fb14001209f060008c0800f53001bf880480802851001318801607539c01320800f67044958801210abec033808000950800407018aad01de15574802a243bd3c001008411df00003c80480800139010e9c80f205210000242d9358005402f890004637b4bc002c082c30b0002a48004082ab6f0003cc802a080e2f3000390802408007e1018a3880300802a2f04dec8811a7a30dc0002080758b00547080060801d23003f6480780811b81000214801e080071f020768805406ecf004c052e5d0000c080139d0801d8800207d954002a080314b002ae0803a600d440012080038f0a11a8812e08006ad0bb53480a609e22000860430cc0042501c100028080003d126000807a42cfd4015608188a50016a08010080010d0359408072080993b00e91c81e291308800243a10b0005e08008db0026dc804a0800ec305260080ac9da05800a4,
  0x2c295c0032123e3000580809751000c608050181d80001c0806193010f68803e080701f000acc804ebde2f00046080098501557c80980813b8b00025c811a08052150007c0812c5d90980040d028b800360803b2101410c80140800dab014e84801e0803a6700134880160802cb3062d0c8036080031d007500800c080358d02d078804a048c340030356fb4001c7b654c00306d1cac001e080b2d30010208066080257300102c8032022010005e18932404460afe2802340803bd7030c408058084d3110002d080020819085000a0c807608000c71973a0800c08a636300001880d40801da7179de080366f512c01c8080026b193c3480120804c15001340804c4fe588003e08029830238fc801e0af690000a6f51e400481b6b6400124e51d80050080587b007aa880160803a1f000bac8006a70130000c080058f044d188032080045504f63c8034080146f000e1c8042,
  0x80074f00b1f080140bb5e800120801b2f00184c803c7c48f4005a08008a500246880040800035080005304d191004e3c37a40026080146f0d4378801c1c8b700032058d6c003408000f1595b3c80620800e950025a080640834d350006a88534080042d04fdd08002095a94000c01ed9400300815f35002654802a08d3bbb00002080125f4a040006080006b04e290802417ac08001208006bb10392480847ed2d4001e08018f5003500801e0811a550004b480120800d550ded608024c0f9e8001e07d59c004808051a702209c80b408036cd00238c80ae8af60800c4080025f3e8140806c87a6080036053f04004808002a534a5d4801a01f838004823d3e80078088438003a08000c7080029301ea150048035f4c006070251c00328926d000180f2860008290294c009608011d715aad0809808001a307460080fa080098f00689484dc6cdb4c0010,
  0x800b29001a5c802808092ab00386480080824e0b0008d480280bf8740026083cd130000e080360823a470008ec80461b99a800ba08096a900096c806e02efd800f486b590001a31424c007c0b2374001e1f6cc800500805d4f023ab880c00a350390000088012081416700032c826e3360d8038c06e1100048080c253001600802410000110800035260319001c08047bf00f180803608007ed002484801ec2f1d800506101c8002a09085c006408003a904155c800e096d00040208015c5009b44801c07d5a40012079c2000362f97240030121554005a080023303c4e080080db650003a08001cf01233c809c0801ddb0613a4801208003ad0bb1408006087b469000024802a08007b5025620805008007db0314c0800c1b81e8001033b4d8001a087f75900003481320803e09001130805e0b615400721af3d002a0080059300483080840804b4300bcb8803c,
  0xb7296c002207ffe0001808100490001b0807880f4c001040800c83816ba8810e02a57402320ea4f801580801d3f03023883ae3d4564003002360c00060800641c2a2c080105cfee0002a028c5c003e08021e9003370806c224f68002808a7080006082ce970001d4802a01e34800120b174400ae042f4800a801e078000e562514005408017b91c0574804c0801b91000d148032080037100975880040802329000f3080022fa38c000409acf9b00000c81140972fc014008004193e077486ee04a760000e080a17d0055ac800c150d24005430f68c000a080092b330f308026080485b00325c800a455bb0004e080102112ae6c80b60cd7980010046518007806094800ba080035b00993c8038186064003008013ff06608c80047dbecc00560800095080011b065841001e2900d40010b533d40044,
  0x396e4002c08011fb008f3c8064be63d4000c0800241043314805008010f1020c74805801c56c018006962400b00ba8fc031c08025ab000e64808c08001850479a48004080064d8a2d54804a08001a511edf0803a080010f0a51a4820c0c4d3f70000048060084fa050000dc8004745e840044be04840034089c205000054800608003d70c0e40808a0819517001d0480180803c0100231c80980800b4700173c8036024aa0000408000c71951c8800c080038f0096c0803cbc9538001a7a0954000c080112d001774804c135a8c00180800aed3adfc480600805507013c5c81da0800a7b006fc081a61cc0f402ec0275f4029c08003130373348018879404006a1366e000140823ea30003e8801c08001190ed000805408064c90089e8802608da965000064800a0bfdd8011a9f1d7c004e0843efd000168801405b40000160808243000c9c80020801aad003410803608575270000bc8060,
  0x80011506d528804e03f9c40016080b17900801080060800125080018d0b5fa5001e08008c3182658803002a8b8005a42d0bc00a20800c83072510804802ba40005623d7fc004208000b3028e5080640802501000b2882ca0801faf003234801e08044db00334880180800d0f185208803c0803e290291f084980804e4f0043e080724347e4003e08001af1e7c40801210af6c002a081d6bf000ff8805e08030850187ec812c0800d03001efc801ac25c0000545b7578001e0837b550001c4809608007370aadd08010080007f4c1430805a3303e4003808021d70082dc8012083e21b000068800608004430bcb1c801008030df08f214825a080103f223178814808034010070f88002080380500ce5c8084083898f00031c8042cbb2b8010803ada8004c081c8af0001e080080801a21004d5080100800125080026b04527100680800c2f015f20826408044170003e8801603cfcc0002080004f0432e8801001a748006608000d301b234800c,
  0x3f867000141374980082080011908624480420828e43000a20812836d690010e381c9400881537a4068614c5a80004080024155d4f080121bafa400480806a2b014664801a777568000a082d30100038480120a05900006080103f05ff94801808001c9b2952480242956ec00bc08025cf00a9fc80580cf60c00320800685011120800a1a28540008080151f014ecc8004292c44000c08002f9024e94806e082eebf000380801e0dcd54002e080b95100043880360836ae100006c80aa783ec801b6080a6490002cc801e0800df3007b80803c0e6b28002a080017b01acec86c6080ee09001ca88090080115f001328801c0801855011670800e6317cc001808002a1046d748022080028d060e408050097c91b000020802a0801de1000bbc80040808981002cdc80063344e8006008001e7086178803c080002f08001d313b001003c093cd8000208000ef31b9bc804609390f10000188020,
  0x803f91007c008030249b6000100803f59001080802a08003b30aa7e480440289dc002a0f3070001e01b0bc0030080058f3222f4801e1d09c8009003da780078080074f09ae58800c09b9b870000108010080008908004250202b100aa42eadc005442839c00120823d7100035080345a6a98003635042400200809a57000a3c807208006c5011b288088080033d1cfae88096080063d03521480868646500096ae45f400b26342c0025a1d71b404b40ba7ec00201d0e0c00221adc60002417ee1800660802c6901350c8078081ca3b0018e480061b141000141f0fe8005408030670010c0800a0812f3500035481a0bfe214000c1d914c00044b4b84002c041bac00780800ce50b1cf4802e020fb8005a0d6a040012080ad650001508044080011902f5588054081bcf50001a0809c08001511245f88082080745d0070bc802a,
  0x800859be1c588132621984003e0801ee300083880fcd42f70014405fc180078037408000402f730001a080410b04f12480662a7b50001e3c961400b2080139d0015f08020086cc070001908016ad11bc003c4a474400d80856f4d0000cc803c21e00400067cb3d80054229950002a0f585c00300debf4004a0748b801900805383014058833c08003a91dd990803008002e71326f080e0080b8550022d080dc05bd5800120801ab10e3b5c81ce0800c89021df8802608212db0002bc802aae4418000629c2e400062f4bc0007e08013eb00341c80d60802629002f8880e4300150003e08016ed00d33c803608007d3025978801e0813bb300069480ca0800f6b1897c880aa4f1b04000a081ac0f000e108044080762d0053c88018036478001c080061f004740812c03b71801f20801a0500edcc834e08000b501efd8819e081568b0001448056,
  0x801ae3004ee4801a0327c80030080ece90051c8801008062410010988024080207d16a0a08038082e93f000050803a08003c701250480180804a1d0006b48008080f0e900015480ee0800d0100b8e0802c0800f67031cd8801c080011502931080505be37000b20801a6b000e64803c06f27c00863f9dd8001601c74c008608222a7001430803ccbfdc8013809800800b2081af69001bcc82a2080377f000880817408000498295e881b4080109d0013b081380a7f4001160800469015cd480580880dad0001148024082ab9b00024c8018080a0b500018c8006329d60003c04a5080050089d3810000e88018084883b0000b8804c08003b90ce58080260660dc002a025ca0001202c2c4006a3c4d88002a08000d301692c822404402c032402a44c0096080565d001d48807048ead8003c022f80000853b8b0001c0f0f78000c4858e000120823bb700092480ea,
  0x75a11c000e04d4e800600b36180024044900007e0800da3038324803a045f30000e08018d90017ec80760801d35001248803e3a835c00100806e77007f5c806666fc60003208010731dd224802297c75800c61383cc000808001b106c64c80ac61770c003c0824ec5000ccc803e5d9d3000240800c2f68cc988198c50e480160080002f080028705e12900cc0800239043140808c08005cb0b5bc880c62d51bc032208001f70800409008dd900aa0802b8d0012dc80c408032ed0004748008081d37d0001dc80102902140074285e9c001c08008bf27741c8018072c9c01520945c5100002880a0080103f009ee88050080023900b158802a08021c10018948024025204000c0800d6900139c801612b658002a0829ef10001448092129da0014256c61c0186080010d025f5084e2162a0c001202a4180094908400002a0297fc008c039544001c,
  0x8117a900481c803c0804ac30074a4808a481658008408043bd000550800a080d37b001af4803c071dcc000e08003ad0569188018a4f408002a081002d001dec803c08000c110e6f480a8080008b01c02482bc080031d0094ec8110083a24700017c80a208000e905f800806653d5e40072087a2910000b0811a08012b90135c480a805174c01da0800593019ee8801c08010f107eea0800c055ae8001202ef2c0008c3019c001608006852c7e28800e1b70fc0024080821500071c802208001a3292440803608017f50011dc80d82b6a04003c184f8c001e08000950eb4d08054622038006e0800251080040f0074b50034357b7c006217edc000aeaccc3c011817e2b402f0378fc4001008001f30435e4808a026fa001b8080026b025910814a04237c001e080033d03df60802808020ed0d6a70809c0800e27004cc880605d6b2800ae0800b3f544c2c80726641b8005a,
  0x1e368002e0800b570031d4806012c2c4001406a60400d60800e0902791880200f41c8001c0801e4f000930800608008ad03b5d4803608012b3218628824802207800480b6e983000008805e080028100627c805419fcd40044721d0c0244080015100cb3480446bd9dc0052031e48005a081c88300111c800e13ba180040312fa80032398824003c61c50400340800f175b0f2c80c22b1cc000220800f47007ca480960803cf7000570800e080b07d00041c80a008006f1416a248500080169701ec3480a00804e3d01aa24805a0808945000300801e080023909fa2c80260834f4f0001188076083e0e300051c800c080120d1325f4800e665518006c08190d30003808012c946cc00b8057534010e03cab0006c080095f298f0880080800d8108f9f8803a14f8a40060080121f004494806208002e748529080307481500046d6365c003e0a4967f0000088012,
  0x171f0c000e2a6820004617e53c008a08000a7043bc0839c08023270b2d58801408004cd0d03608028080062b05d21080440800eef430bc880ee080016103c99c81926c62880224080e09f000dc0801e080e9330047a480e42f8a840006063370001c080097120182880785ba268003808000e50218c880281a6a18004a08d107b00004480520873637000030800e096394001e20c8d80006054ba400309f24d4001609b3a0004a3bf12c002408002f5080046900c07500dc89331c000e023510000c080005308002c50538b9013e080208913669c807c0800d8700735c8008080040f06476c81a40801ec710192c820a081a0f30000e8809439f03000301f2bd000660802e6f00227480260801459005968804c5cd540004e0e40b40074080062300b8f480061dfb90001c030fd80030a5c558012c41e740031a0810e0700331480223b90280068,
  0x7814580024081ea630007e08042080958f005c948030600ad4000c08000a7080064701539d001208020ff1176c08078080033b024ed0804808004a30120c0801e082e88f00012c802a080c7070007b080240807beb001e488032084ae3d00005c8036083ed070002988012123acc00dc04b6cc001e0800233035e8080483f1d1000a23c4e9c0012099552f000018807a0805c290009f48240080024b01061c827006ebac031e080094f157438801e08002ef07cb4c8084028f04007c080006d02b6d48066080083334233080123860ac003c080939700db848018080696b0002c48012080015108001b101a401010e080378d00407480180848ac00c20284f0002e08013871c7a6c801208053db0025b08084080016f01ffc8801208084af00894c80320803c8903d2a080700800b5d1b9e40801408022ed05ebe88012073da4001c0803e5700837c803608052eb000cf0801a081232300382c800a0800259006978803008128e3001cc88018062118007e,
  0x8004ff0312ac802e080015bc062e880c20482cc00d0080003b07b1ec807804b4ec00188f14ec00628aa270001e0e512c00520803d97052470806e30e68c065a0800f7f082b40801c0800565094d888002080976f002fbc801608068d1001968807408001370bd310800a08001e707bbac80140503cc000c080017b642db480044ea97400cc03dcbc0036080020900e2b0800227f2d4001008000b311d294801803fbdc001e026d00002c25c648007201e4ac003a0618f0001e080062b0048e4805408023590ff90c80680800af117bdec809c080081510f33c80067bba88000c1d02c000ca32bdf4001e074610001226d4d40042b21d480048080013308001750251e9008008005ab53445881e0080107b0085b882fa080143b0022c483ea08042dd0006d0801208026c3000b2c8016080008b021c60803208009eb057b8c801e031fc0001c080002908001b705d4f90030,
  0x4cc50c003e080031d02780080601724c00018ae9850002e5c69dc0038081ad170002d480a65b09c8001e341b74000202cff80006080d81100074c800437c2e4005603faa80042080128f00c95c8198729ea4001208686cf0000a0825808024c50484908064088ba80554080006d04300080280803f67001fb0800808033a1007420801008034130022808036d34034005008007bb03e05c8028028a4c001e0800119018bb8802697da74000a216ee80036080035f0052a48008080403f0051dc801c031614001e0802db30165a88066082763d00014480063ed8400024080103d00355880423a8b1c003e08255ef0000b880340800d79025c50805651aaa4000a0802f6f00069080120800a930e922c802c054f1400460818449001e18800808000611d3eb880369b04ac004e05a950000a05007c0024191c9400a408008e904da74803c,
  0x1a7140003041aaa000223c9b040018080485901874480860800f5b0054e0800a05e9740012373ae800300828849000288805a066234005408076c00140846ce700005c8006080064d07b9388064081a69f000330803c08070e5001e1880500812671000248807c08140650004e0802aaf38e4004a9b748800040801633011af080300800a3d7b3db0802a08008ad0051fc801e8cc700001e080549d02ba94806e0800dab00cc6880100800c2500e11880387efed8002808ef34b0000188032061154040608046df004e18804235550c001808035dd0013148008080032b01f88c802e080061f1546988006080011902870480069a1fa000540801fe7001008807208011ab006bc48174080483d00308481a60800a8b02506080828826b40048045d7400140806ceb001a3c8012084328b0002c080820801e49001614802a08b5a0b000018800e082d78d00098c8016081eeff000d20801ec3c60c00b4,
  0xfabfc000c080019108002510341350012b8686000180306f0008a07fecc020607fc9000d60422dc02a6080198100ac08805a4db8cc000e09bc5cf0000088036090dcc00100817185000a4480300800577003a8c80242e4634005c08bb66d000014803c080518f02cfec803408023530161f48032080078d11a488803408059b3000c908078081716d0000c080440800773053c188012080db6b000104800c19a954005a044c6804801229f800045415c0007e0800b1b20442c80ce0800011080004f7ea839035a116f14002a08002830128e08040090ea0002408000fb014a7880542c0c1000e0a6583000be0843825000054800208005f33d3330800a0803bf500e394800c082aac00626d7e0000300899457000020800404b7980012080d187000744804e1a14380018095418006e0800eb700b314813209ea85300000882a0080f980504081abe10004a08030,
  0x80008302049c8038080280300f9a4804e080095f01c970811e0800a75424f5c8110080151100553c80c608003a9008de8825231810402b805c18c028208026b3000910800c07b428001c535980000856e850002a0800059225bb4801e0803821009a6080222dfc540060081aa4100092480120a1238002408000fb0adfd0806c0800b3f07dbc8803848351800161f49c4002aaeb598000c09d4d000360800b9321504c80488e8564006e1ccac8002875af08003021d4b8002408000df01e6c080300800cf7074160804408005d527d328805218000170cacd48102080060d04c59081ce01b74400e608012b30080788024080013308004090300810132991084008812807c00bc09479c00d20e4770004c08952330000488074083189b0000508048080061103196080c6080064d1351b483420800d8b0b233080040886c8001408032cb0095e0804c08008151dd5888036,
  0x75532802de12850c033a6f9f780134080141b17d53080b40abb780040080018d969d6880320801c1902f8fc804c0b6664000e02fcf000a0080e0b9000270800c0c886800444b9e9000160c2784004208000050800355360001006c081506100028880d8080a03f0009488008348bc800100803b9f025b188018080c38300466880200800ec3005828800408021fb017c10801a08059f30138a4803608002830106108034080014b0800503017779001e05ae4c001408008e90b3f9c80dc9d0ecc03d842747c021608042b5001fb082820b2a34001e0802a2f02fdf0802639bd1c001811ef1c0016080015b02074880380806fa3013718807826e8c8007204ba4c002808917e7000054801a0c4ea00012080110b00313c801e08e574d0000408006081268b00050c8058080032908008210045e5002a024ff0007405c2d80022080a88f007af48008081492700012480288e7acc0024,
  0x8016d9001374800c0800295006abc80140b614c00460804b07000a6880500800fd10ac0d880300821aff0000c8800a08181b10001a480260831a0f0001a88048080786d001018801e278d6400304fe35c0018b05304001e01a1a000060803d9d00043480960800fb3017968800403c660007a081942f0006dc80300804d650045a4801e395a10001e06e3bc0048080eb3f0002fc801e080208900911880ea3eb7cc005208065ad01761080685c3300025e080052914774c8456047d88000a68e494006208075d9009dc0800a1013940084080246b003d2c8066080ba0d000228805c08000ef080015b1f4121001c1e7e4800780801a69119ef8807e0811f8d000fe480600695c4002c57c02c00166a08d8005c080048b4efa00804c25a7780048715ea800a80803341000498800c0c03f000023111d4002a08f762b00003880720827f910001648060020c3c00a6,
  0x80009d0800223061795007a01e838004c91965003680985400174080036d03222883a80800a31005ed8803a262be4002c0800139017114801eb2e280004c1f660800488716f8000e08a9bc700004480300dec7c000c080161900361c801c08012df008f04801e080906d000210809608002f9009e7c8006080033500a0688006080539f00bd0c80a8080008b080016701ed7500241db32c0006197748004a167c0c00360805c0f00b55880100800a3d0052988020142558003c080163d1535b080ac080006b03f1f8808a0205bc002a489e10006655b7bc03d204a520002a0800209221bbc802608016690014c0801e0806ef3000704812008003d1011d1480ee3db4c804920802185000a2c800e08002c5022a18807e105584002e080038f0926708008080037131a0c0801e0800a7f003af480420807fed008f00800403a5d8001a0809535008a64802205ad8000480803ba7002c708006,
  0x80096b0126a4801c0823d0d000dd482600da0a405561219080024030570001e0804dc90051cc802a080006708000e3067c8100200d1b4000220801ec7069864801a027c5800600579b8005a080018d141374806408001192f4144803603f120002608001cf2c53c480660428180040208458002008b05eb000028801607f86c00300801091001cd4804a08000ef1cfd9880cc080166d01edf081920806fd300fe9c818001bf34019870a9b401fe0803eff005e40821c080175d189f88806a08007131e6ccc801e0800aed01c428801e069edc002a08083b1000ac8801e03d89c004e0883ebb0000308032080582b00046c808808006a30067ec8060039bac003608027b90005d0805a0808153000624801a0800607007468805e0901a1d000024802408013f32d4b3c800808039290008a4801e7490980034080018d55d0708080a59170004c358398003c01f8c00006080042537d5d4800c,
  0xa4c0c002e4809c000141933d800100f17e80030081053d0000d8805c0800aed09eb6080ca08d804016a080070900323880b208c25c00660800097574638813231a93400f20dd380006a09ad5ff00000c834e0800a213fad70801808379cd0002a0802c0415b800483343580006080d481005cbc803a0801fff005b08802c1cc4e00006618e3c00060b2c177000008801e29fecc001c0802b6f031a64801e0800cbb1c85e88042080a31f0002dc82fc70ddc402740801357031d1c803008041e7008364801e080016f08002a10410590014374630004c4c78c8002601a704000a1403880038086e075000068809c040d90000a080425503d614802c024c64000a08000e902e530805a3a12d4001a6f315800600800295020558805e0b840400bc5d4d2400be08065f30003d8800603ecdc0002041ca800f40eff400062,
  0x800c0b04d54081b439d128002c0804ac5002900801c3eb54800141eb36000646ee5d8005c08003e58dbfe080b28b4ebc00081c648c016018e55c008c082a6a10002e480e4323554005e0800223013170801e08003a9008f64803e0fdd4800120803ae5005324809408001253a5c3c808408004cd0425ac800612cd0800541515f0000c08008234cbb88801a08038d502a404803a549c30002008159b30001908034080015b25786880140800593007400813e09a2a404680c35740246080044300bc48803a47d4bc002408a4897000054801e08004452c93d0806208036ad0040fc80120e495800540813af300026080240800f670e4ef8807608001e7383184800c0801541000b04800c07cbcc00d20d8678001e0822f870000e4801e080050b0195608012491cf4002a05092800240226e00048175c50003c063c180030022188006e,
  0x8051230016b4809c0829c9f00005c800405d72c008c049684008e7f12980008748c8801a2342204032a08015c10cf3f0803c08002091917488030080035b0b4678803e080352d056e3c805a08004fd00c698809008002690079d8802205e53c003e0810003004df88058021648002c080015b63a520808e07079400ae047208002c492c7000ba211e94000a08001bb98cd18802c083091d0000d0804e080008308001250484cd00180818d4003c08aee7b00004c816608016390052e0835008000e968150081ba081e00b0009fc80de130ef000140b0a9f7000008800a080026508005810148a5000e0827e4b0000b8800c08000430800277071de1001808d7809000070806460bec8000816590800480800b2300c308809c0749f0003a6c897c0074080076102059c80300d72dc006a080fc9500180080240801087000f1880b4080326f00c87080e4080395b0052c8801a08007c90046c480180800f4d0020fc82b2,
  0x8001f7014090801608000b302466c80180539f400240805a7700c51c803e08023dd065c30804c08003a10041b8801e0559d4000608003b94a10908014083fb570000b8809608344e300010c80360804fbb003cb080160803e41004b3c8014266ac40016080195b0531f0801408000e9316b0880060800aed0028e48016080684b0002d0806c08389f30000488018080e177003a088008019a780022100854002408052c90372e4804808002c50fd8fc81402ce18c011a081aa5500009881fe189dac012c08008ad1d67c483d80800b2d0690c48052035340004a12529c0024080993d000cbc8016349bd8002a22773c00b4044514004a0802c350017188036080227300142c802448e2e40016080440b004f388012082ecc000e657478008203315c00aa08023830025108010451bf0000c0803c65015c488078080005358cc0880ea0267cc0018d68144002a0800527003cf08002,
  0xa0f21801f4,
]

theorem S0 : RSFrame.seg 52065359000000 52065359998576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104404114110511115415554415555504514554514554515555545515555515555514555544515554555555555554515555554515555555555555555155555555514555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065358991808 0x0 D0 7646 = true := by decide +kernel

theorem F : RSFrame.finOK 52065359000000 52065360000000 52065359998576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104404114110511115415554415555504514554514554515555545515555515555514555544515554555555555554515555554515555555555555555155555555514555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065359 * 1000000 ≤ n → n < 52065360 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065359000000 52065358991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065359 <= b) (hhi : b < 52065360) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065359 52065360 RSData.cov b hb hlo hhi
