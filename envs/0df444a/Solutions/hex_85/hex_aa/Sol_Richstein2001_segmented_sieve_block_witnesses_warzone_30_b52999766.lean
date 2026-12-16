-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999766
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:10.307942+00:00
-- url     : https://prove2.me/submissions/c6dc8212-8e29-4040-b7fe-8c190b1b3ed5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999766. Every even n in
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
  0x80263f0590b88048059da80078170b38002c0800dd5007780806a5f4894007a0275780142113e5c007863d41c00800800e6b0025cc800c080134f09a7848006d00a20005e2da85400360803d79025bd8800e06938c004e0206c001ae0800047080006103fad50626083064f000a88801c080f8ff0022e08024080007f08001994101d900362fcbec0002080a561000188800608ef10b000014805a0805bc900093880700954d6500001880020979e5100001c806008068ed0003ac801c0820ec30011f4806e18f5f0001608004c135e56c8002168d00000a0808a5f0004bc801a646288002a08007d30062fc803a08004ff0a1bb080361086840038556a240048055424000c08023c50128148012187fb8000a0800043038e8c8062080a1750075b080040db438002a08073bd018444806c0b99dc001408034bb000724802a080134300a4c08024080009503bd08803c0703001604,
  0x800dd3269f8c801008000a708ac6c80720800049048b40803c06d938007408008e10048e0819606a734038609cb239000008821c080068303d67080c603b90c00b8083e04b0000548012bbcd1000c0080efe1000150802c53664800522000005887fac802c297424002804aff4001a01a5b80046184494000c1718040048c15a2c001aa86f10000a46062c001408b3e87000014801c0805d6d000684805c039d3c0432027800000403ea7800323e56cc0084647ef4001608008270191a0805a08000e90f168c80260267a0004008b034b00006081220815349000fbc828062df24002608001bb03a55080a008019b100f2108030371e5000300900b4d000030802008001010307f0801c46d478001408002950284f0801e08008ad13914480660814a950011f881ce03595c0094080040700fb7c805a08072cb0004b0806208038e3001064800a,
  0x577c2c001e0800cfb00c0a8803c0860f610000f08030c8c3100056dbb7140012080876b000b0080d008001fd01e1e0800c0802d71088b488012080023301755c808618392800363c35540034080161307029c804e08006fd065d788036158c64001e0f1800000211e7e4001c0875ff500006c802008005abc897dc80780800493003e7482b8080335b0037dc83420823c59000da083240846e2b000068800a08006a100678c80360903aad000018800602151c003e02e4f0000491c9380030379b4800480800427014a18801e080010d0eca0c801a08001330800209039c390022080aa7100237c80180530f4004a04ec20002e01d9f40024080335f000aa4801863444c002002c52400305859a400182dee04007e080cad9003dc0804c08003010a2348802408022e100e2e0800825331000fc8017b8000408002a1017130807204c5fc000c080071f0044ac8008,
  0x187574000608000d3280f40801c0854b800300800bb70b4e8880440808425004360801008032b3021a8080240313080020045e08007008003050800443004e19005a5c15dc018c0803b1b00407480c0030e04006606f30000069c212400020815c410015d080761cd694011c01d66c00280808483001a1c80060800017163f50800e085d17500022481da080c659001c6082640804d83000a28807008003b300d0c880c6080024b0487ec800e082e11d00007080421c341400400819513000d2c8116054fa00034037728004e37c1940012a28c58001808011590481c880860896deb00001c801808014bd22d47480480807ebb00692c80602ae7ac00346a99bc00420802813009870808629a7dc003a080d37b000ff0815e14ec7c04e008000ef08001e70df025016208094690042708028080112d04854080620836c6b00080c809410be1c004208262930006f080d20804d0500bb8c8024,
  0x1aeec004e4d6508003c0800047069930802a0800329007a64803c13d2140042956640002c080883701329880549557c0000c080002b080003bc3be2900586425e80048080362300124880ea080062f061014826c08009a30bfd8c80280d9cbc00322c9d88004e34fcdc00fc08bf7c700003480580801537011ab482a608017c90019c883740ad8700040080394d01bbd0803e080a897000334801808013bb0b6a64800a0800f4f55bff080380316a0000a0813f2b00021c800808043eb00aa84800a08077ad00e028805c0965f00034be09c8005a0c41c4003808597d30002a4802276de2000306c9e40006c0800283020c58801a08002c5064b5c8094052884001a09bf9803e40d87d0002403491800120846fcf00034c800a100d70000c054588012e08030a3004acc82e208000f1012c28804601c2b400182255ac004e0800551008400801a,
  0xc263ac002c2cc6ec00587e4b9c00800803509008f84807c167f7c0054081147f00215481100282440190058c8c0020080025902209480c608005fb006478803608032990538e481980809deb000fac80d21eca8800100cba7800420800c5b02f4fc8006af741800860800161067e2c809a08306310000a882c6081e26b000124800a6e8c0800e6a4758c008e0801f390013b080020803277045064800a08038e3022ba8800808008ef004178802808cf0fb000078803608029d70009e4801208070ff0147d882ea0800a930c7f8482e00a9104001e080082100d39880320696ac015009784c000402fb2c000e5a6eb0001e0c7a5400060a63acd000008802418088001d4089618001e07ab6401543bc7e4009c02c01c001208036110156d88006025d7c000c080120d0053ac804a031c60014e6421140140080432501ec148010,
  0x3b6b8002a13f95c000208000ef0108d080be0800f7f0cc74480fc0800fbb014c7c80d87c473c003e08019510f0110802408023d50181e8801e0800281be314480060fd1000042080138b059eac808e08018850037e080382ef150007808000d3045e00809abf6b14037a08051c100063883fa08032f302db04801208009ad5115c0801404eb98002808014a129c718800e0801da50dfbdc800601bce0007e080386f0004048028d4168400a80405fc0038aa91740006038ac8004c0800061370f50811a08014b703108c807e08001fd008dc080d80803e41001cb08014036428001008018c70bf568802a8f1c24000208000c5012eb0803c27df78002408000c70cc65080a80d43e0000695b99400dc08058b50003548284080da59007424801e84b888019008036e90011e8828a080040701505c80fa0808209002190800e08001f30562f48012ddb5d000460cf60c00b4,
  0x80acd90001dc800a08062fb004d28804e099054002413fe3c000c0704f4004863b37c001e080015d0b3e50805a0d6a340024082d0fb0002f4800c06b1fc00121b7368001ab250dc004202242000160806ac900857480060239e8001408168dd000340804002cdc0008c0abfe250000088016080134300192c801808008db013e9c800c08003df081114802a080ed4100342080a20800161103734819a93b8e8032485ac20028e6ef68400125b0360000a023dfc002a0800511007ae880d8080b91d0023b8800608082d50107dc8012082e4770000a8801e08000f108002b303cead001a1c7498002e01a8d403080801ca5019a8c803c08014e701e85c801210d5a0000a08017b3141b4c800c0888e2b00012c801e08029d500c198804a0800329006c0480c6028ee8004c080005928308082360800fa303fc44801008276df00065480960800fa701e16880fe0800f0d094fb48022,
  0x168b900012066b9c004c0800233013194826a0800cbb001500803e2c82d4001c05595c00420d80480048080017b090c1880e0081fa5d0001788040040e1801d008370f700042880fa0800a9300b99480e60825c3900008880840399b0009c650f18014808006490088c88032080e54b00115c801008538df00024c80260800b1500374880480815b89000148803a080008b2aa46480506934fc0024085a42d0000bc80880800b9b20ace480560fb450001c0800167080028702d0d9009c0802803005e208030080010105e680803e6465bc00f608d4399000028812001c6e8025220ce9c001028722c03869148a800220db1d40026222b78000a10320c001e081231f003588805c0805b4b00ef30801008065e3000690802a080015108002a5042ffd005a08256b5000d38800c0823f83000b70801808000a3356700801e11502c000c080d5370001a4808a08bd1e500004880320801669205b748024,
  0x80c2ff000258800808114f50010288006b9cf2c00109d7f4c0036080051b2182b0803c0802419004a2880260800f291ad73482e2080163d005ca8801c0470d0008c0f7978002e0801393034ca480d802f88c0008874c34001009e51e300000c800608a5700026080061f0345ec803c080b8c10013e480be0800029080016f10d31100b00800a9f0017f0805408000c5080030101a139003627e08c009c0803d7b000cac81ea0802ee70073b081f40fa2280036bcd884000a06a008004808001b100d788801a0866d450001cc809a085353700003080ae0800e950066fc81ec243ccc0068438754004c4c854c0002841e70004e02de9c002808057b500bd9c801e0800175db751880b60cae1401600815ec500063c824208004e10177088060039bd800be10794c00140820603000ee480c4b187240242db680800160801b3705bbb4801e080014b083d008032080bee70004048006,
  0x800a9900465481540e1fe400185b72bc00a808096a9000b7c804a0800e6b03ae7082080804f49002040807808348ef0001508014155ea8002e9282cc0008080047f0436b48048080a421003034801201d4b8001608000250ea114807a08000b502f97880700801edd10897880260818251001e74815069f49404144fe164001c08069f7011f948036080dd3900171080180800bcf011220800633366c00da01e4a0000c01b718001206b2e4012408000e317b6748006053d900086080546d000994801013bb7c008a478b900048080003d08002331ec30100d20800779016a948054080010f0afbb4802c80766401a808008ef00267c803e0804fdb0204d0816e4bd9e40036c7349800be080004708000b522d5d500300d72d4010e18f030009808001d300c6a08004cd3308002c080026b080049d00c64101b61089d40072a44850003a6a694402d80801aa70889dc800a,
  0x315bdc01ee08006df0382d882b201d8b402da06d14000120f92ac002008002f900d724803601c490000c0c843800120810aff000134819c080004f03a14c809e08000e3023cc0802eb59524000608000e9080015b028a29002002f0d8001c080052931b5a0805a081a4c50010a4804e8bbb10003c0802285001c388018c3e598002a083bd29000414800e020b88009c071740003a0800755005ed4802a08026810050b8811669bbc4004c29d44400fe087da800e4034c1003a2082bb8b000514816208443870000588006080485500042480160818af30021f08012080102b0021fc801808004a9bca4148032063d88007c080164f001380800c7618f800120800241080036d01db75000e08009f7698ca880fa0802b55000e6480fc08011a10307bc83200802a1d002b6c801e0a14400018080adc3008f50801e01fe74002e08036f700e838807e16a9f40084a0fe0c0074,
  0x801d3903c12080b0475f00010e08b57ff00004c83a802e574000408000b508001393024fd004203a338001221036c001408006fb32bccc802408000e304482480183452d40028080afab0002dc805a02604000d209deb400440421e4000407562400300800da3002304804e081ffab0000f080309751b000060808e25001044805408000f107dd9c800601d2b00080142b1000ac0c1848014632f0b40016082475d001260806c080010f0800277048199017cd270d002bc17374800140806e030077b0802808006a30749a0800e1233dc003a081eeb100027080b00805cc30002b0806414965800540800115030e4081ec08016a9001cf8803608004bd03f8dc801408000b308000e90401ed00240801f911055bc80060805d55000a00801c08001cd187c38803812d418005e082ddc3000084804a0800f5307fa9880285c64180056059ecc003cc42adc0024023eb4004c,
  0x80555b001074812e01dc6001804b82600022039dbc003808a724900002c80160801675178680803e0813c4002a08719b900017080100202b0002a0a08cc700000c806e69aa2000100800059080014b0597c1002a02c4fc0044080024bc9676c801003b784004a07c99000160801367283c8c802c08022db029594803c080128f0018dc82b608007e10020e8808c02cb100190081fe1d00129081fe05bd7c0072080586f00153080080800a571ead20801c08004eb004f68800e089b74d00001c801e01b8b0001c08004bd1b253880960801f5104c3ec804809006c00740a1684001e089d5b3000058803401ca700032082aba50001048004080008308000950374f5008008010fd006974815090f10c0390cdbeb40028605cac0036080033d006708801a0800eb90079048004080105101eb6480360817551000a808048082892d0004b0800c080157f000dc8802a62874c000e08008513e75f88004,
  0xba4dac00320801bf70a98f88324080cd25001e708396080015d05a0bc8016155fe800900804bbf000fd8803c08003473f7bc080900b2ce00020087d5e70000e0801012a5c0000e0826d8f0004fc8072080147500464080220806c6700090c800250c278003a08123230000fc805014910400340806fd30006fc803608695dd000030800610cd1c009c080014b11d474805c890744007e082647f000068801806a858003a080065513446c805a0800511017340802608001750198dc8310081ee57000504826408000a307af64818c08001990dc53c80cc080718300303c8092080f82d002a5880180d01c80012081a1650001e4803c59eb1c006611146000288b02f00078041b2000260b0c74001e04d4c8001c0807faf0014a08078822b70005408b9f8006858e758000a08003fd005ae482de0479a80042080685d0013fc800c08079f300094c82a6094a000022,
  0x44a23000046bdb88001208000d313b834802008762430000a4804c87875400205b1ef40004080042dc688a480180800c83044c348068ad1ebc004c080051101adb4803c08003050b66f480a408003d74a85ec81000fa58400720800fa3001f98800201c7ec0018043f3c0016080017b0098588062053e34007008032b301c85480120e94c00066683bd400f0081739b0000b48018080006708002e307df7d40320809401001a80879e103d3c001e0347f800180800d0f00b3088016073794000c08001fd5fb71c8006027108000209396f700001480300cc77ef0000048022080253d00fa20802408000e3010128800c080188f004380801e0807c8b000ce4805c0825e8500046c8006267880002a0809b6f00481c804e0800f43006f5080ac08d7f0900007880aa0801505060b6c809408005b300bdb4800c0800bcb2469cc814408043c7000abc800e080010d01f60080286628b0000205521c0028,
  0x80789700b7f8800a08021e900273c801808002810725dc8074080033703142c8012080107900bb7880300800257322d78800410a0a00086080164501fb04807e3b640800180800101051e18826e080010700efc4800824df6400540e5c34005a0805045002360801608020c5006bf4807e07c12800e015e96800420800b93070774800a0800049067b608032083bccb0002bc80b208022db02a168800608086c300026480420801fa50a8048806808047050005d8808a537164001e028fb8005a7f506400100857d330000e4800602cc5801680800089080022d15b1d9001e0806f4d00522c81a00801af30009ec821ca7dfdc030c080d1b100080c8070315a1400240ceae40006081b383000378801863fa080024080035b019740800804129001d20c1e3c0018dddec4003c04a6ac005c08005ab270e54804e0ac57000708a2d90001808002091212008078080442303b9108050,
  0x3ee3c002e08002e705f2808068d4ac70002e0813b95003e94800e063748000a02a6540008082d5a7000914806cb4c36400480800067430fb4802a08001cf08007730087f9001e080574d00052480285f4594000e081a11d0002508022081b72d00015c816e308fd0031a0829065000074808809ca440014081565900076480160314e800143b7e50002a084a7ad000434803408016c3000a2c80140b7ab2d000004800608000c708002330672a10012149cb40090080856300209c810e080d2c7007e80810203cd0c009a0992c8f00001881140800e09015720802c1f9228004602649c0042080002b08004c108554900963be49400d21351c800320800029080005917e815000c0bf474001008152ff0036cc805a0800409020cb8806e0800757017b1c8036360d70002e080041903387c8122082df000ba0b8c00b00000483fa08004ff008118802a733cd40008080b40b00031c804e0810769000cf88018,
  0x85e8eb00013c8016080040fcf17a080020977af700001c8046af04d002221f27bc028e0800337015b7080741351b80042080123100505c80120800c9101c46080100800035056ac0800e0c0fd4006642b5d800a01e8058003c08007f70098a084b855ba30001234a8dc004804034c002a0800e21038a388012082dd8b00005c800a0423900030027e70001eb9850c001808005110544748012080042501cb008092b763ac0022080267b0bfef880c608674b900021c8012080c91f001e18800214a2bc00a806bd94000c08001e7017534805e08034d3061ec0804228c5e4000251e2b800840803991000c70805a0803fad01156481300756cc003c123684002a080103d00249080181d322000da0804f63009cdc81b002ae44007e096b9001ae02f45401ec08001d30093b4817a08098cf0007f8802ac65cac000204c010005a,
  0x851d1300029480488e04dc003008007370d6f74801e8fd978000c110f70004e0806629006a2c805a0802c93007bc080d408001f7054a48804608014cb00510c808c0800f0b15ead480a803839c00340802a8b010aac803e08000e91d82408042080055d015004807004f9ec003e11a6a0004c5964d8003c080006d0a3a70803e077b940046080008b0b0358800678ee14001e01ed800074222d7803c411f2500020080bea9001bd080160800a57007284810208000ef06d9208018084e32f000090800808178bb00052080120800883d837f4803a0800301025de8801e06b22c000c08001fd0bbddc80a4063454007204bba8002231101c004458210400cc0813e65000f1c83ee1df088003c0800551135ab0805a01ab44002a080020907957880300bbe18008407e120006c5e2b580014080019900e1a080280800d4f0955b08044083c919000068801e,
  0x8a26d300002c80240d70fc01080a115c00900277b402d00802cdb000614801002fed4000c080587301a1e48032176ab0000a080667d000bf4801e081ecaf0001e0807a08003354265a4801c08052eb000ec48110a9987401cc82b5c403aa0832a970001b8803a161c4c00240426240036030cc00056c1a29c000a080044f003900801e080037100f0e480060800b5700a398804406a210000c080025f0fc2d8810602976c014c01edf4004c04644c001e0801433000d208050062c000090025ca000820800ad963ae54800808006a12edffc80105d4d34000608bb60000832f6b0005a2bac2c0046067fb00030d692f000aea25154013a080b5e70001a0832408016b504dcc88106abf5dc004429e1d4004e08004eb008b8880a008012970cca3880c6080561500d1dc80241baa34001a0627a00046,
  0x80151f0066b4800e08001bb633cf8803a059e5c000226e420002808001c1028cb080c0080022d080028700c8110024081f769000618800c4bd5900056080ea5f0011fc80820393c00024057a98016408018a70219d082a6080568300e9b480beafdbf800960e7e7c005a5d8538000c08029750294f0804810000432c85608014080296f03f748801e3a157c002e080489b02e3e080186e62b0005c0802eb7000ab8805e032afc0006080024b0d1f70801a0800ae5001cfc80521edcf80132080188f000bdc82dc08046c007209ece8002c087b5e100004080061527a4003c2c40f40076aa511000140800239080050b007719002e20e6ec0048080059f288174802a0804d0501a7d883a2083b59d00020481e0025cbc0056085afc50000588040080413501a14880020aba640036c6a2b80024080432501778080404b8a00004a250cdc00120336080012,
  0x4132d4005c086b62d00010480e408506400100800949d53d5c800e08038990070e8801e081e461000b0c80220800355017118800c080adff0049b080421d1a1400c6081268b0004e08002201c64019805a7dc00dc3e5bb401380802f57093c9c81380800b5d2eda6c803e0813d470005a88004080060d082e3080182183a0000201a9a400460874bd900003080d808006550925e0806614e80c00380802b6904189482d641567800a808018c7004f18824c179e900078080235100e920804608003fb13d81480b608142270000e880427f7294000c2ce264019808014e3240ee4803408306e900021c80c676942800180a0ba800240871249000030803e0800bdd0fb93c80120808d37001030804c080064d648bb880361102bc000e1fc8b000420807f790008a480c49bfbd4001202a480006c080243d00a0c880120855e5500009c80f00801615002bec80240802c2f00e7fc8054,
  0x29a7000c00801181002ad08028080048b029040803008004a309c4e0809212c97c006008036cd05a6048096184ed001f23ae76c0034288e940012080033b00afe0807e3180840224080f56b0005a480480804efb033dac801c0801e710026dc800808005170072c480220811b670003008096080303b019c74801208061090264908006168a2c006608008bdba4cf8800c10fec0000c08152c9000108801e71f36401325d44b800f2c1a734018c08001b1060c8c8010050994000631ede00062080444b007514804c080478900048c8104080041bd588ac80400801a3f001b848014aed48c00b8080065b048d2c802a08007790f1e908030080336b003270800c03f918001808006f117f5f8801808016c300472880241ec27000360870beb000024804208138c700030080745466f804a408000b501c5b0802e080643900441c800c08002a12c3db480361ee910000ea2929c0028,
  0x55efc00381875a4008402880400b2080051b2538c080d403be8800780810d1b0000f8803a08040a3003ad48048080025708002dd03335501b0080524b00483c806208000a7089c0080de080075100aebc80220800b2900de00805608009890119bc809c08001c108004cf00e895003c0805e0d000cbc80220800017080010f0bbf2100360b9dcc003808002ef26b88c807c07babc0002080019100a98880040805db901548080a408017e90038a88130341088033e0805c6f00b3b4801c080038f0f2b5c80bc0e0464000a08090c1006588803c1d83e00060080138b2ab0a081320802a970017ac81bc824fdc0008080045d03a33c8006022c88002a04a8e400402f750400320800ec30c58108090080078b006070805408878230001288010080007148f4c880f608006550a9014810208002a55c56f8806c080835100528080126e6bd4007408244b700013c801e0802c9f000ae8802408005d5269cb0800c01e5a8030c08001af080078d009bc100d8,
  0xd858800488e7628000e036fbc006a080008b08000fb09fc1900b6083dbc035425d9bc029a5bff400046c53424000808000e9080011b0d2365003410c5fc00722ca22800fe08015050327f4829e0802821004f20800c02d618000e0800d3f0166b48010080011b0fe394801e82b63000500802947000730800a0800c250048e480360939aff000030801e05b4c4000803116c001e13be080046084cd4500009c80260805897002d508016081a5eb0001bc8062080002b080006115df6100e40800b0300252880040d6590006208010f13b34a48034110244005608aa8ab0000b8802e061c5c0042080bb9d00025881b84943c801ea080017500d50c848c1712c400740801f1b04273480120848c25000310802208008db389ea480240b9fc400d80800287028314800e0803167000bf88036128f3c0006091817500002080400b53e000440801ef700a898802a2b2dcc0034,
  0x36e7800d808182c500059880c00800af30016a881a8548868000e080017f159e5c8088080059f05f16c801a0800e59015ec8800c064e400010080008908005ab042ba10072bbe984005a080083f0055988008080817d001c4880120800e1700a3c4802e0549d8000e08007d303e36c8004533b8c00561dade80040255108009c5c3130002a08054e9002094806e0800161010f408052b87e5c0140073a9c04244a0f3401be07f6b8000c080004f06784080540801c81003128800408000b3080078d015991005a255d44008407bbc4002a0800419004c8082220800da33da2a4802a3d8588008002f4f8007e024dcc000605a0a0000408000c1201978801a080079f006cd48028036894002c01badc001803581c004205600800240804fcf025300805a9e005c00223d3d880038080d9f7002a0880040800fbb10233080ec3bb9880058,
  0x2eea4000c07df1400a20801d411747d0806a03b544000e083ed9d0000e0801e080402b00199c80105fd7d400b00733cc00061c0b38002a4854c40028213dd4000c08000e314a86480380804a1d00094c800c0805a7f00590c804e094ff09000028822e026d8c05223756f80046051abc00740807033000f74804208000e301456080c408001af0513d8804e0802ce100066c805c080083f14452480280801ca30252248080080587b00203c80401429d40066072528001a0e81d400640808f9f000294804a0801d090ce2588006454b74002808001f71fc674801e02a6c0000c08572450001c88012447a14004804e6fc013e08004930660a88008080193302c708801808025cf000f38801e080127302d4e48046080107b02109081220802d430124248178080327b016e2480360802dc7000570803008294ef0002d080446fd558009c066d30014e080025911f60481ee,
  0x800edb06774080e00815d69001a008012080042d057904800c08000b5066b24801208078d300f820801c0865995000048802c531170000a080db11001f148104080add500766c80ac0800ffb0016a4808c0800bfb00d6b48256444fd8018e0750bc0118080159b3080f4804e08066f50010508014022f1800366bece40198082d8330004c4800a01bcd800720800be90dff74805008058f900038c804c1fc8cc00204ac06c00a608002bd2857b080a2116e44000e0a269e5000010805a08015412eca9c808808012b908cc94800e0800a13130a3082f80802a1d0bde4080600205800026080037100657480103c090c001a08001fd08002e301efa100640800ed56565f88018080ba5500649881440800ad900e5e082d0080149f0171c081c2027ec400840801949031fec8044032a4c00060b0e60001808010e701771080ae2202d4002a080042d182bc0804c0a8e58002a0801ac90009cc8062080aac9000d708012,
  0x24da0005408012d1348e1880160800295bfcfac800202c1f8001201c1ec003c05be8c009608014a1002f80801c0802ab906940880500ae807d000008800c9b8390000c08004559af0b880460cfd2c001e0800649010e90800c10e648003216ddec00060800d4f034468801221b8b4001647ca48017c08a0ce70000a0813e0816d770002a4803608006550a91f8829a33ab5c00ca08044d70143708030080881b004c50802c0800017380d28800a397a1c0128140c84020e082359700013881ca0801ec50034cc800a8c16f0000808002bd029cc08040671040000635369400660466c801680408d8002608041e7028dd480ae0a43f00022029b8c00f023466c002001faa4002a0aa1e4300000882a4080387d000bd080601c70d00012083fa0100008480020800d55012128801808048550063f8808e37107c00aa080f11b000b688094,
  0xf31a40006080184904f8f0802a08005992e60bc800c0802740012080002b13b5a08008080cd51000670806a17bb840060080266f0c3744837e01f44001a4ae41b8024ca331a0004e0800101080041b0113dd0012080d43b003c60801e08000d3016f1480482a92340030021954003c08016eb001ddc8002080099b00480880120804b49000a6c805402d7cc0030061cc4004e08002f501fdf080a606a224002610b998002a0806fd7003154807e2e4668006cbe3a3000100803d79044370802c080159b003f3880280807a9f0004f8801a0804a89002b9c801802e3cc00060b6398009c080003508000e905e101001c08000e50fa908803e03451c002a0800653069158800c0dc220009c080430703180882562c0bbc02d60a281000900892c2700003080140e32480066080004908000531eafdd005a08003591baf58802838ddf8015237d54c008808000e316ffa48032,
  0x1cbc8c017446fef4007e0800fe9003020801c08001910440b880020de6d40078080016100aba4809608002ab053db8800a0816fc700099c806c080074b2fbfec804a0a9058003408146c50008a0803c0806221005268801e08000b301f53c806c178bfc001a08006a125c1e080100800329074280803008014b714d9608092080024103f014816c0804273048ccc816a039d1000102e1c1003428ce80c004a021ab8005e08004272b9a04801a0800f17001e3880160800a8b114dec801e080493d00ec4080300800527005e208054080058f1f9db8802a78ef34000691066800361c60d4004a0210b8001808044fb0193d8800603298c00640798e400500802a9700091480dc44a33c007a141928006c3a6eb0006a02253c002c080161300129480607b00c400783f3ab401c8080015d080017b010b950054084d56100003480243581e4000cd62bcc00a0,
  0x3f47400060867b7d000030800e02c6cc000c39d27c004c3b9cdc00849956ac0056041ed000545f51c800281a80c8001a080085900336480cc0def34019608062db0283e080a40801f1b003d7880b209c48c005c080a6c900103c828c0855e770001448162080a2f70064e082220801609043f74802408a72e50000b48032b70c5000180800d1f010d80801c71e09800420805815000354800202abc0003a0801021002eec80980800823393bcc800c0332ec0082046e000044378ef8001e0856eb700008c801e0835e0f000500800a0800371085f5c808467c5e4009208021af007f408024430da8001801da08002a0808963001cfc801c08302dd0000548050081f9bd00009480181640ec0028082298b00036c854e0712000130050e200060024360000c07c9f8003e080387100b23c80602504cc004806c524003c,
  0x80166d0025588256080002f04ceccc1ce08000116a96e080200819a3f0024a08034044f2800387a7cb80036081bd45000b74801e1092e000540411e8004c1c28a000bc08002770132f8809c01c69000960c3324700000480d20800851881fe0813c026f8802160800dc7085ecc805a0692e800240a674000120ec7e4003c0206c400500801421001c04803c02332c01b0080bd6b000e84801e08002391dfdb0808a0b695c003008013f3062c3c80180801073003a4c802e1fbf30005001c930002a08007610038fc800a080059500bc28802608005bf00323c801203d1d8002a0800f950046648058029db4000c28e63c000c080158f00552c804e080006b09b7a8844a08000c1a26a2c8200b21b3c005a08006854fcea0802201e1bc000e60a78000041b4d28002408005c9203e50801808006fb37a4008002080e5450021c480600801efd000d0c8070,
  0x80035ba0b310802206c324066cacaba4000e082c23d000068800a0861487000234800808022bd06730480220802bf904c05080120803c65044acc801e08008e900d830800202ffb4000608007370de76080400263a00050080991f00644080102c646000f2d42f34008246c068005c08024fb00658080100805ced002b20800208009e30d173480d08f93dc008a08171850000a880180813b2f0000d8800207397c00549f82ac0022058c38000208135070014d4804e61583800700800167017d48835608016390032a4807e01e3e0004208005150033a4836401bffc005c62acdc0018c225340028087b93d000084800e03b5c00016091197900003c8030273e6400324719d0002e1248e400240efc0401560801b41002280807a5268d4005e679d70006608054f700594c803e05fb8800100cd338000208001010783d4801e,
  0x407cf4005606fed8006aa245cc000208002517741d08070030330004e099934f00000c80380808f6900bf74804c53ab7c00060556e0007a10e37c005208049e101ac288006d6ac7c006ecead6001900800161d8a680803e3873bc003408bfdc100009c802c55c78c00fa0817f5f00033080327f1c9c002a3c3ea8000a0800151011ae4833c0b274c032a08030670007c88060080107b14704880260b7b8400100800c11386acc800c153114002036b0fc001c08001df08004d501019500bca2823c003caa749c0024abce3c002802142c00720805a7f00e61080240800acf0020e8805a080019102661c805a08044f90019e0806808172390001108066491d4400a208001d37a02008058d74510005c08002cf01cc48801240c57c0072080007f08000a308aeb1001e080042501001c80124769f0009c0805ffb00134880f662f44c034e,
  0x800e2f1894f8801e08001f7655eb4801867a7cc032a0800aa901e76880b0080491f003728803425254000960568bc003247def00078080130d190340800cab55d803660807d3900bc74805a080511102a5c8801c93ed300098080ebc10002c080100810b95003a2080365a1ddc00360802db50004f880540cc8a00038d7b4b000160698ac00c6080015d08001f70772c9002a0817c6300047480488ef4c400f208024d9000a90807e791fe40048136214000a5791b0000808021e903f980801c08c74800140803071051ee0806a080005308002a50305f5006c080055d016cbc80326633d0025e52da0403a20800c7702d97081c808001a504f280804c12b8f8001808008f500595880302b1688002a01be1c016e1e07f8000e08004c70058b4801c080040f00ec9480e40809d270057e4801808063f500059480066ce670002608009a903b83480180b204c0010,
  0x5a72c402bcd84dac009e0818199001c6080460800e9b02528480de0805b3d00ba18806c457b0000ae087a91700009c803208013bb120dc081002ba4c000fc080143b036a38800808005770034788006083a37f00037480307fde540088080009d3b9db4800e2588e000124c6904001608045bb003c908002d0755400820806791000918807e0802803049944848608068d1000240800e1805b400304851d400a20802a2f027f808024090ad25000038803c0804729004e4080340807ca300241880540a7eb000800805e73000c10811825bd8000082166500064080474b0012488008080056587320880f408633e50001b08008c44d200096834b5401247bd1dc01ca0804e9b002af8801e0b6774003608068d700035080a80805ebb0002608174080005306f5c8800a0802363004884801e082c5130006a880120802777007b3c80440822ced0001f4802808007c91e9f9c80b608060cd003400801c,
  0x8e740002a0807d75000e6480240800449087a1480140800d5505a35c801208006070039e8803c08010210016608018088ade70001308052080101f4e0e04802c163a440024adc16400d008191170010d48008080173300fe9c80282079fc00080ad2340054083110b0000a4801224b5d00004080be250001c8808a0ca53c00de080ac390010f88038174ff8001e09bd84700001480304915f4002e080010100f570803c2f18e800080800a932620a882a650b1bc05684af97c0036080cfef000fc0808408006d9430f08804a06794c001208015d7180580801c080028308932880e60dcb0400840c9f5c10000048010080031d007d04803629db58000c075c90001e08004690098f4806e2d2c08001008001c100f258801e023fdc005a0800685b79378800804d888004c0803103005d00818e080b07d000374820e08000b50800293030be900380800e8722c318801c08036f70007208026,
  0x80259701b37880260a587400360800a67019bb0811408428a50001588004178da00020080a4b90003a0802403b3f800cc08001cf08001fd008681007e08036b90011e480220801307001bc0803632955c00a40866e8d00004480d02a489c000c0812a37002d0c802601d3f802e8080037302969883fa19ce9c00128125e0006e0819fb10000dc80360828687000218804c080095f023dc0801808002833bcdf0800801e5800082080b69b0013d4806608002dd021e108072034d04005c1c0304000408000a31b91a4802c350774006608015b50147f881181cb6780050080127d001838800c556c00001004c02000360800607010ac48012057030001e0a97040078080007108000bf3288550098087470100004c8142838b900006080100f002ae4800e0e4ed80072dbd8ac0024124064002e080062f16d640817408022e5009f1884ec3ab000012c08003df08008c3003ac900b4,
  0x80365901297080103bf6d0001a08007ed01a7ac805ead82600030080015d01d70080740820885000148801e756b2c012408005db00b7848050080090702191c803608032f9049be880580800ec30036788050082fdd30001e880ac08005ad002ca0806c309078000208004bd0047e4803002ce6c00c40812dc100018c803e04196000ca066b4c003c221afc00504f981400942e77b4007a07b74800ac08008330d068080bc0802e7f048358833608040bd021fbc812008009a903f4cc80060a55b000de08004b108dcac80ac09137400d41c69e400100800a6303a7dc80aa3672200022080b2490008f4801e08002770edba0801e0848f41000084806c08045f70032ac8006080982f000480804208001b108005f300aced0074b0d68c000a08000890555008018080030501b7508104080c1bd0001588046080112d19868482ac0800be901551c81c806b43c00060800239030408808c0becd00154,
  0x80259d000adc8048a196ec004202a770007c1a3208001e0e3fc40042080103d1085b88078080413b000918801a080007111b924802808001c100a3148042080009508000b3039a8100f0085d0770001e0809eb538ac00603b191400d826404401f2080021d4743508034052008003e0773fc0010a9e3e4002a082320700007880fe4946ec04f2c802a8005a0802fd102e70c802204b2a000086b1f50000a08322cf0002f4803e2f93c000580801c8d09ff90803c0801421029628807e08093c7001d34800c0800c31919d1c8068119b34005e08000e3080011b051a990014038890001608009553d494c803006d824000c330324000c088c49b0000cc80243ba9cc007206208800201905f804de65edac00320b02e8002208006f72e563c8072080035f27fea0809c083bdb50005888030b7cb88003803f2a8004c02a8400068,
  0x38b094005208023f3002b68802a05c6f400243d7e4400a81713b400660800115110a30800e080080f0211ac802e788778001808019b500172880080806f8501d2e8806a0800acf04b504832c11833402520806695006328800a0cb544008a080055d03e340801a52b6340004080008b027bc480300800239166ee4800208000e9c76f60800adc6dac0020906e54007c073fd40104081adc10001ac80ac08001cf4ee97c8012080b1f50003f0801a0c34b4b000004802408042e302bad48034080326f000edc80420a35a80006287a5400bc0f729400b2080d4c50007808032069fdc0066080029308003b9006f510034080038f16e4f88044033620003a083f9230004ec82600e6aac0018295a6c01fc0802383009a7480907150ec020684d8b802c43a7b90001608046c70280a4800c035b8c000844b874000a08001f70800347027559005a0816bfb0003e480f8,
  0x8ae89b00003c8174080082912246c80300800971022e84804808000e32af99c82060801ebb04b8c082560800b8d004734805a080025114832080b40b86f8002a0802ea307803c8002644860002a1f84c4004208028d9021a48802a088f46100002c804201db1000780418000016709194003c080335b000564845e86fde000360802e9300fe84800c08000fb03f484802e0801a05014dc080320808a850004248082639a98000c082d7750000c0800624ea0c00321f6270002208017b9002c64808010eba401240804eb30082748080080045504a09c8066081bf130000b882c40800e1d001090800a080659300a5b4800c0802c2f0178bc8062080002bb3b0008030501560000a089d009000054809001b35400420811509002e98806608018130e3814808a4fdbf8002c08008335f48f08102080346300169480cc085452300004480220e5b3000b0032530000a48c35400c209071e50000588246,
  0x8006470e6af081620822f990006e4822e08012bf0027f0801407617800480800dfd0702088088080071f094ea880861ef83c0022080026b02fef8802a032fdc016209da400008023e700012080359900233c80b4bcf14c008a0a1230003c0800be9001e0880360838bbd0002fc80fa0ba55802120c39dc00489e4df400120809017011360806c082c6810001188054080100302036080ba08000e9018ac4800a081ea6300106880665cb9a4011421018c0228d12d4c00080681740010187a4c00aa08097f700c7d080060a5064003004f82c008e080da770030488098087a480010080b6a50029e881761a7f1c00fa080159b019c38800603c0540032387a28002471ab20006008067c1000fa0801e080118d004de4800a2be5d0002a0227c4003804769c00ba0800bf5007798800608013af2b4fbc806608046a900058080ee,
  0x2830800cc08019a3003f00800208015c5000f14809a01f5a800721e8394002c3197bc0028080894d0007a4800c0ee2fc001a3142f00096080159b01ee24800a08003050177f082460ba7a40020080690100025c801e0801669106658808a15f68c006c080010108002bd017c150082080038f00ee9883480800503002e68817408003730054c080080801afb06be90800a08072fd001914800e08116b90049008012083f8a700022480060261500006ac252c00060fc1e80016081f9790009cc801a4ba88801ce0804d95000424800403c0e4004401a8e400060802c9f00c0a0843c3e6928000208001eb09ddd48024080245f001f548070dc9c74008c024e5400100405540018080084100249c80560c42f80048083782b00011880127ae53400544151d4000a49ccc8020a0809127010ca481506e77ec001e080018d1f26d880262520340016,
  0x3e075400544727ac003c0dfbfc0026080166f10ae7880e80803aa5000cd8805a08015490012cc80780800e6b02fbec8032100003d0855408030086a7cb0000a0800c080103d00846880840801357002540801c08016eb087378803808001c1133948833a41a8f401c80297fc000c08726df0000cc80320801ead0057e8806602e4cc006402e0440080276874003a0804289049e3080780805d19000d208036b8812c01ac0801bbf0008ec800c0852d6b00005c800a080102b007770806808003d73a09608040080026503d320806043296000f008004090d2fc0800208000b303cc44802a08000ad1bdd788096080031d0073c4802a29b5980060080326f061558823e07b42c04be080017b24b410800a08a3cd30000e4800c08003018da02c806c08023c505b50c807208004270119e8803004b348000c08005ad04bd5081340946251000028800a080035508009350044ad008024475c00180806965017c44805a0aa9f000ac,
  0xa7f7e8001ea808b4006a0801f97068e388096080544901b2dc801a0803aa9000b68803608063b3002a7c8364080094d00d044833e02d3280094449fd00080184bd0013808000e90800407026841000c02b208002a085a61f00010c804cbf4924001e550c80004e91257c00327ec08000180800a13002bd0805899a7a0002a3aade400600801ee300105c809008ba9400026278a8002408001b70c9220803ca7a5f800169673d400080801a2f0bfcd4800a0800233235cf8801e03e01c001e06a0e0006203c79c001608007cf01365080b48b6cf802841dde8001000800125010680828e18f0e40306080006123305880200800709007c888048182d28019608005ab1cbdec801a0eb1a8001c08036050026d080440803e0f002698800a2a849c00021f8310002808001016d1400803818feb00022087f840024,
  0x5bb260008e095f940012081016b0014a080500800095238c0080fa0bef14005c0800c4105fb9c80660d21e8002413894006c6080155f077644809c08016550054ec803a08036bb004728803e0801541003124801c24482400380801f510047b4804e080059f002b7880127077a40018085d53f000044804002ce440006681fa800120328a4000814729c0040083339100090c8006180000d225948807808006b9064668800c080881f0026a080021eb58400101a313c0036082e90013218bf6405b4080875900977c810804e2cc009c145e7400dc080015d75e2d4815802bde4000a23b980001808009350034508068080110b014a808024080011b00f3c8804c080491f0091208012035694000c07134c000623bba80014545fb0004e0800dfd68623c806a0800251222240801808001b700fd50803c080128f1f120880360806403008f04801a,
  0x12b524004e3169480034080486b0005a0800c05e428005a08089b9002e148006080010d08002e3076ab9000c6d899000628041640082080595700c16880aa2503840016081e7eb0009d880183a09c80008080041b080051500a2b9004808063c10131a8801c0aeea0004e080017b080021d0487ed015e0801feb0182188034080177b007f2080064c3884000c080010f531d4480140809ce900786480765c92c8054201d5fc02da0832c89000510804213266c006208003f5581018802456bd60007e080018d0193348012112f00002e0800aa9006024807e5a38b8003c11b8900014129698008e0805fc5000da48032034f7800281130b8001408137000103433500006080a907001e9c802c51d0b400162f382000200817e4f0007a08006081ada30011a4800608030a90026188012080035f0f6ee48028080015108001e700f15d00b4080232906f26480020723e80024,
  0x80033b23bfa88054a873900022080836f00284480320800269034ca8802e37c584005008007270b77c48052029ec8001e7a67b4002a0807a23014c28800807ec9800520811f7d0003cc8014080618b0002d4801002f07c000e08005bf06ef80806604420401b608062530035c881ba73a9ac020608090af0002d8820a8d8d2c019008001c9cc60e4803808044db00d4e480120800577027500809632103400d681f6d8000804e818001608016c300ea3c805a4e25f8002608b974f000014801608002f90acec0800671385c0018080950900036c8012080d1d50045608018080015b00d8f080360edf3c002c0800b470021bc80101ed6d400320bf558002402ee20010808053f50245b0803401dbc80018127f0801500800edb016e1880801c335800cc1fc9c00408159830030a0803ee700081c802408014d5000bdc800e5acc68008a,
  0xede8000884afdf00002080025900cb0c802a03ec98004e094a84004003b3ac001e0800427c27fc0800e0800265014dbc804c01e45c00063fcf0000500800c41025760800c53d988003a080063d0025bc80d204ffb0017008007f70b2eb083ba08016f7000cec8274421d64017c12ee540022054f78009c0801ead009d80800c08029650019f8801a080387d00d504800a0802c3900066080ae0784d400aa0800dfd0449b0800c08003a901e4e880100801aab002418804a026c9c000a08218b10003f0803003f4b000660a762bd00000c80060803e2f0007f8801e080570b0164f4802c0f8d4400041ac2d4002c0803ec5027514800c04c31c011e4b87f0002c0eb888013209a13c00460800359006d38818614a12c028a08015f7001ec88270080082900209882020985d4100000c801803a95c002a083d60100024080080800373602630800c,
  0x8027b9077594805e0534c00008080df1300055080460802b550007bc80360808fef001cf8801a0800335007364801e081807d0001b8801e24665c001808245390004b4807e080006d042fe080c608237d10000d480a6a0dda800066c887400987dc824001e08061cd019d9083f40801597016338815e08fcd8100005c803c080041b00481481980caab400e408007130d00ac802208004cf0dda48803c02c1c0004e0d9a7c000208029a1008aa080400800b3f0cf720803279ac24006408005110a91ac802add81a0001e08160250029f4800c10875c0044080013301663480227f680000300d3620004e080f1b7000d5c80660800f29009fa882ae080d1e30001ac8498083626f0000f480eea16f10002008195850005b08012032ccc009608007cd0040c0802e038e44001e10ee28005a080035903bebc800c252aec002c05414c001c080d8e900011480d808033eb021dec800e,
  0x49f9c004c0801ce1012b4c804e081966f00009080c008035d501d970803672b19c006008217c1000a8c8014024824005e9642c0005a1e246c009e080e0e3003b508034258c4800740801229001400803c080017b08c9d880040802849002880806c080018d08001b700f229017a0800097138d8c81ee0811ca50013288006080011b08001b700d7b50004080146b02a63c806c49d9c400304347fc019a08071870003e880766ad5bc02f421e664001a1c633000540801bd90014d8802409ef2000308ee100001e080300d00efe4800408002e7080060700d1dd000208018c1002038806008033f100cd78806c094820001e6e299400100804d6b027ec4802408032750006cc80021ebf7800300302c8004008065a1000b8880140821fe900133080d2080c28900248c819608001913355e0832a080a28b000ce480f0146c34001409a849f000014801205af20000a08007cf02c67c8038b9573c0090,
  0x82036500023480da040c8800487d56880210080235300e848801e080114700dbd4806a925c08000c080094f005460801e0800a211685648158080026b01454c8270027ff40228080006508000b305bded0022083504b0004808032081d37700073c80bad5b5d800340c624000c008d3c0002408001c1021408804a05a91c01000802581002814803008001e708005e700c99d001e056d78002c3ea1f0000a080180700a3ec800608032ed008370800c0d4aa8003608006fd054b4c80f67a742001ca118d9c00040800e0915c114802a05e770005a081caf9001974801408ecd0500004c80962c0e180028026da8001a082cfd70009748018080654b0016c4801c028b8400ba056e68000e089d3790000ec806a0801d87001b4880140379d00118080050b0fc0c080b0080075700e26080b40aeba802580800b230184b882f40800137a281e0801c0800199017e9880560811b81000fc4803c,
  0x9e764002a080018d00fc98827c080080f17bb4085680800061080007109cc31009608b5cc0026080af1300255880a006a8d800780800017115a5880780801b3119642880029fff1c0070081405d00141c801a74dc40000a0739ec002011609c001c080015b0125ac80c6080682d00556880383d63b800128d1b14000c1f9544000a080016166577881349f5c000192039914006c080b43d003ae4802e0800f4f00a1e8802405ca60005a0800cfb051a5c80721c5fd801a666cc2c04e408152ef0029c48014a77db4002a760be800060800133110ddc80220382c80092080891100035c800a08001bb1e89d0805cdd62a8000a0804f67000894802408011ef1196f4814a080049d0b8c988032bf9b9c0070080006702709c80ae0801693043608813e704d5400021316c800360816cbb0003648052080097100958880140800053036970800c0803079000f988016,
  0x2bd64000c08003cb2292e480180800509008e14801402587c001802a0d4001c080040916911c808616d91800040800065163470802c082e9310000b8805210887c0038021cdc003a080041b00a1d08020022d3000302d3830000c080204d070af88012660e84001e0800e4b1819e8801625470c002607946000a2080092f039a9480b805c7cc00b439ce1c0302281ec0000a0800185343bfc8056192080015c0800233052e88802408005c9011180801c44b3680006080065b0318cc80961b7f5002ae0800859009304804c08381cd0000b48002159e9800063fa7a4004c0800a9f056bec800e0800fa1153c3880166e01cc004401dadc00e82fb50c0036080063d01f5d880120800d01002eec80480b2f14013e0827d63000af880380833ebd0008a880160806a9100030c802608013bb2b74708054994ca8002a01a1640024,
  0x800f4f346be0801222e05c000c084e431000044802a10000c503eed08010080474d03b1f08078080017f08004c70142810008080710500b6f0800a48db24007416388c010e08018d1006d7883b208997cf00003c809608000a7080010d04d509003c08006cd00c2108014080631d0155188018089e16700006880a808061c9014c18803c4fc010000a298d64003c08020ff001344803c9d824c045c082d8d5000114802a0800d8d518e2080183f0e10003608008ef026e8c803e080358d001e28801e08003a9391d5480640802c3500120c802601f268007008010e7001ab8802c0802717000b808012028114007e0a432000fcb3e4080112a1cd2401d6050eb8000607f724000a662cb8004e47c16c004a08084f7002638800c084c5000122be6dc002408001c108002d7011af5007e0800f290010d8801c319fb0000c0812ac10000d88678083be2b000168801837bbe8003c04a8e00012,
  0x80276d023b148132942b100038080114702fce080104cd100004a08014b103ee34802801a1b400388a22940036081003f004cc080280801c19055c50805008000ef08002b3042a71023aacce64018406c36c000c080040908007db0048fd0068080048b00a964801008011690011ac80180822f370000fc80140802af10792a48070080018508001910a0e9d00080814dbf0025f4807e080395b000658804603912c000e08001c9028f6080220801ead0019a4817454ede4028a0804bdd01f9608024200a0800460809eb3009894806c53ac6c00b664c5f800b2080238f001f5c803208000b30ac0c08088023c7002e20805da30017dc80440602840018080010d0146ec800608e0c7d000028808208013c301782c802c0805b010004e4809c08002a5189ebc80722ccbf004c008000c12b9ad0806208001510800223033a1d003403d824001e080bd35000168800c109a700078082dccd0000c0801e080416b00060c802a08000c73310508008,
  0x801051025404801208021b301b768800608005db0572648018080038b5b8054809c82686c002c08003d7c92c5c8052080179b004b7881560814ddd00051c8098a1466400d0096dd3d00000c814c0801a2f176b94803a01b66000260801df90038cc804608038e301024885cc0816f510008b0800a272de4001408000fb0f0cdc800406a38c007a0832c630000c88022080108503d6ec804e0be338000820f5a8000c08000bf0800209014e91006a093f9c0024aafff4000e080004308001190e9ba9000a08001074208f4805008001d302167c80720803c1700ed20817e0803c850220148060b271cc004a099490012a0920e75000024817002ab0c00760800101080013310a731004a4c9b14006c08002dd01ee9c82342b373c011408005db1e7abc801c0968b7d00000c802a1aaf1800300803215000648802a0d80540072035670005a0810b2f000dec806208250150001a880820807e350039548006080597b00433880ea,
  0x33c38013204f924007208080db0002008024416528008806238800060800709086754800c0802e3902895c801208018a701d6a0800c0809e6f001cf880020800b29005c14803077b7b4000621d7f8000a080103d0105e4802c293d3400460466200062080017f04c1e481f608ee3000f23a6684021c080a9a300031480903205840010128754009c02a06c0030080040700423c803c841ecc001808082810002c4805008030a900073c805a080e2790025c080940901c8003ea5ec14003a4567f802482444a8011408000b304d350804608396400120801127001bc0800e37b2cc005809c5f4005a08a0c000307519e0002c0802b3d03992885340806e450005e080040e7a380018023aa8006c0804067048f30800e080401b00cfac807e7997a8004849cfd80060233eb8000c0ae290000a,
  0x113414001008002c5080031300564d0014480d94001608015492d769880020613f4004e0d1b2801386dacc8022e5382d401ce087161d00013082820800269180f14806c08004e104c154800c042b8c0040322974000208001191c0c7880960800493005b048040912a8c0018080006d0b988c800608001fd219ab08060080071f041910806833fce0002e08051cb006dec8014291314002810c6ec000c0800151012ef4801e0e6148002a08016b504d85c80060812d7300052880301ffbd800cc0ab2a0001e0a4ebc009c0800397024bac8020080741500a1cc800a0801a11005f2880660801a1700fa74802604a60000700803c6b00bfa08026081c4410018ec8046ce74f8004e08010e7434424813a08000bf08001610343a9013c0800aab00174080320bb334058e08078590085c0803415f408001e0800481188cf4800843088c001e03a610002a080bd0d00016c805a,
  0x8007cd08027880fa053994004893f0cc00ba636cf000a20891ab700003c80ea08003f59e9298855a08021b307a3448006080011b00ee48800a080f9fd001824804e08011f5003d0880b608530d700008c801834a32c00062272c000040807361004de8804e02861400ec285844000c28ba5400a80801727108284803c16d74c00360852303000088803a0800c0b13f9d480b60fcce800127b956c00341e618c001208000e50333d88018080655300d008810e031df400ae0f8c40002c0806209000388803a082c00f0001a48102080156b005610800c0801c81001ba884e008015c10099d8804a0801237002d048034040ecc00620a2779b00000880760806e17002f1c81528b21880036210ff400120803419015748801808265790001488178085b10f0001688030080015d0d2978802a0806c5b006a2c803608004e11866d8801e62c3c4006e080065b008ea0804201ca840048,
  0x8001df012b10805c08014b113a008801c0800cf701d88080141000067288958801608011450947f4801208586f90000788014063a60005808004a90153f0800210000494430a4804e0799d000ae8204b4001e286f58001e0800bf525d4f480c4b491a400180800d2d02b44c806208001b708004fd00dfc1007c89c0e8013a08053ff00085480f6028eb800540800649015c4080a023f700000e0801d7100470c801c0803d1f005c94800c080455500165c801e08013f9004908812c0804d27000c0084523894d401507f55a400462284b0000608703c001e080623b008fe88012082398f0000cc80480800fa7078834801e2800003d36e68c03e0801e070032d4803c0806673000fbc802e03d12800060659f40032365ae800300960b80094080011508001cd0220b1003e05f1ec001c0800955057e7c81c478fdc40030080194500116c800c0365a4001c08000a7029bbc8014039b84005a,
  0x2b18a800b4080666100032080220acadc00da080ee67000e08820a080357100f364806409e3c4006e13ee50026a40288c007608003fd922e3080120740340018065c040026747c50001c08a4ed5000018801aad872400401cf074015e26ba080022080079f00a0bc80920800c6d039c8082080d5b70006e080013909cc64801608003c7008ef8812677873401d6080010d080025f01bb91002e08015290083048020065c9c0012082d817000050800a08067310040ec80b4082b11d00012c8014080025705d3f48082257da800c65b29fc0126062190012005307000fe02974c0006080ab0b000208801808003010149a8801e0800827024224802e082fc7d0001e0805408213e3000828800e0801169184ab4803608205570001f0806c0802f1100264880f4950730018202d5b40052a57e78009e0e97dc0526080011903f6008024710b980024,
  0x16f68c00300657b4009e08003479c7070842612a5f401980851e150000dc80340800b15001bfc80327afa8800ac084d5f70001508030080095f043410800c6d6c9800c6024ffc00240e190c008408017b90592a4800c081577b00054c802602bf48008a09290c007e87641800040808ab500b4c0802008002ef004d80802234419c001208034c9000918802469ad100002a489cc0070022fa4004408008db0039948058d92b34008c031c2400820801e070018a880ce09aac1300001c80b80800823597264801e080100f148e9080865ff56c0436034a5801440800713030f90804292ba94002a0ddb68007aa0a86c000a2de0d00012082b5830007ec808a080101f003f48803008002c5008cb880f208028df02c54c800c128fec0006027df0000c0800bcf0d64488064025e90000e0801093001eac80d008007570074648116,
  0x951a800080802159085e9880127509a4001e04f1c8007c08005db19f920801a081883b0000dc80360800527012400803a0832f3900014480120817d11000168803c080136900177080123ff9240050080205100415480c40216b4000e0372880034080009708001f708232100b4080042d02dbb8800208796750000948034080b14d00036c80ba10ab0801580800d8101ca18802e046dac00480802a89002a8480f60802e2d06669080a408008710789c881ea4588ec001a08003a1241600800a080135705910c801808001850c84548062041938001602ed7c023a0283c803200cd6e80096084ff4b00007c801608000894bc0c080183013b0000208019fd01bbd4800a8ed988004a080025900d144801e0801e4908ee88807c199b9001100800427131c308064080002b08008bf06a33900bc069e900078080425b0007a0805208000971f0194808601b8b000fa099504000e564ee0006a,
  0x8a91a700005880180866f5f0001288060623fa8009a394d7c005603684800340822a1b0001e080c8106490000a08427790000b487b6085727d000210808008009c725c61080e203cfe4002439afa4000e080694f001088800a7c47cc002401f9a400260805a01001d80802408241cf000bf8800a0b265c0002080092f04c9a080e401e8c8004008003d10098e8804408003ad0041f0801c080118d00bcb880322aa0f4005a06a3000016080015d00dee4801408243d7000064805a4a4a4800b8080082700a0f8800608059ff01a43c801e6569400170080015d080028d01226105d608005fb03cfbc801008bab2f00009c80180a8b04004809f48c001808079d5002a24803e1dc338004608090250022ec8032080100301178880960802335001e64804008004d50073d4805408001bb080033501fced0002080092b2fdaa08016080036d93393c8066060d6800060815dd9000294806208025730060388088,
  0x613e400940339e4000208d9dc50000208312080003508003f107b7b500780242840022080253d00ea1880180804a1d003bb8800c1f7340000c739698003008011a7019cf8804408017c9005cc08022559eb400120f47b8004809cf931000018801208004eb0ee6ec80a407508c002e08000c1080026b038401008a0800377011fc4801e08000590f73b08002070684007208003a900fa18804c023550000e13610c00c66d412800c4080002f080009d061201002008000670cea40808e0825c7b000bc4803850e9f4002408042f1038dac80820470e8061208004b123073c8180cf3774007408bad9100001c800643a57000420802e39038fcc80480ebd24003a08006ad0128b8803c080062f00267080080800779792ec080100803491074e20803279e0a40100205b0c00a808083d7001c44803608000830800095586f8100020804c2d01202c801e0800ed5003c40803008000a70ccaa080061a146c001e,
  0x3b4f6c00d8089274015e0802ce9038cc0807208010bb03d6b4800a0800fd1002fe880360f789c00068ccf1000060805b97000384808408000ef01c2cc802007fad4006c080214f0fd2f4813c08402e300020481640bd4cc01b403977402b40800e6b0012dc804c8cd144007a3ba8f8001c080024b126d50800276d3ec003c08132d90000dc803a01c86000365f7b1c00245a7bcc0002a986e8003008018c7010598802e807b4c0030249aa40008080017b00b7d483640801c450009b4806609c798009e082fa7900004c802208009850afc6880080800fe90883888048080050b47a0c8801c0200d0002a0801aad01ffd480260805d41003a708048080119b00f9208094080001f08007090eaee9007808004c7226578803c4852b000020803be100a99484f86718cc005e080458f001320803e0801d210b974480400823d95000d14801208002dd076680803e0db3f4003c,
  0x35fab80084024bb000306e26d00042087f35b0000c4800408003df13c134804e0801163004308808408002932a01e0800227b254003026b91c004608007d3001e9080146be3180028080010d08001190db9a9001208000350a0f8c802008001b70d06cc807ea6046800c0080048b009718802a04ed94008a0801d71057fd083a20804a87000334801c199e2404a608002a1048658803408000fb1bd500808408000df0cc078805ccf2b40000a021e4c0024037a640032080015113ee80801c08005ad09b3288006097cec00240801ab91477ec804e2fae58003c080028300be20801a080006505c27c801ece7590002802e1a0001e0a2d5c000e027748007e080d9eb00020c8028080043f01245c800e08000610719608004022c98000c643740003c08001df0800445029a490042072024001e0801039120a98802c0807a23001430803c080136928b9388006082b6e500080c8040,
  0x313a4c00380801db70019b480044fae2c0078080fb75001434803203a400004608076db0128dc81020801c4f037d1086ce44638400540886cc900002c809c0810073000c748028afb7740006080006d0800239074749002c2d77c00012080726700076480de08004630800515008961001e71714c001203b500000c0809ebd0014a88040350bf8000c08030fb001590802c0800dd301ab18804c080034704db2080260800869008864809a043c20001a23b91c00840806f650144ec8052080135725320080980596300022025a3400381eec8400220801b6b00bfe8804a1e8c440016080035fddfb38806c0291c0000608007793125dc8024093c0c005a0537a8035608001e700766c81ccd6b0e403180801d3f0099fc8030080009d051c5480240271440014245704001008032b7090d44808c72c34c001e0805189001180801e1125ec0064080169f2d06cc8002,
  0x416b8001405a460001629cbd40012080016f080046301725100f0080502900a050803208036310175848148aac82c02b20800ae5001a888032188164008e48fa08003edcf3040024084ef350000d480280854601000324801a080074b1233508024368cd800180818e3300036880d60820dbf00042c806608007eb0a4e20806801c6f0001c84e0280038b72d58005a08b2289000074807e414e3800a608002695dadf4804a03ba68003c0646a0011808008ef003ab081fa08026cb005f1485580800503c2c1a480365b80a000880f8eb000a40a34ac1000008802809d5e8f0000188026080002508006110c623d003a0800af3008238803c121500001808007f70138f08032aa5714001c0811d770026ac800e96146800042a9ed000ae08046a902552480320803b59014270801c080150b02ce98806208008214647dc8064c31e6c001e080e5a30012f080020dfda40040,
  0x801a1101af10801e0801a170ae96c803c01d79c000e081d9ff0009e080060803a51069904809608006fd0063e8805808067e5000d388056080103d07aa0480ca0388380080301e38010e48fe1400ba1b2408008a080a9390007dc80c608834f10000c8814a048044000a0800233081ba0803c0802b6f00106880200800dd50da7088028092aa23000018800c08050d502e440803c0800239040d288126080090700d4dc803e198980031001d160006c081399700346881160807fcf00049c801c08002cf009a5c803212b6c0008e06c62400620803f41012c2080b8080461300075080b6d6e69401c0d791e400ec1f036c00180801b7f000d7c801e09af4000e21098e401940de77c003a08007794664a080140b2778000c0346a0004c080394103bf28804a0800949ce224480580800371321a2c80a8080b0e90048cc81800806c9100045c811008572db00011c80600800aa9022d448046,
  0x876a350000c480880800a6102bc5c807a08028f7002170819e080092342274c807612409801be08018eb243cd481e609e6000022080033500735c812e0208a0001e080136900105480040855cc3000264800e233b0000160806ee900dd7c80202644840016080535d0272e880d208016d30084b4801e378708006c08063d90007b08050080010f08006df01249100580812ce50001e08048ccdf50002a8e76f404745e3d1c00cc080197900228c800e0ca1e000280860cf5000030801e2318040174080521300624c800807373c0060b1066400160800f47006810800e4c6744002408001d308002c500dfad00367d8760007e01f2ac005a0252b000180804eb50223c080300802cdb000760802a4c738c004e0843d5700007080ba080036d01c52c81367162b000a4182968006408057c5015d8080ec05259800be08054f7001efc801e08009eb28a130841435dfa8000c,
  0x616af8000c08029ab00181080367d7bcc0064100007f05a75c80424b82c8002a0cd5cc002008002a5031bec80060803be3008c78801c0803551005760803201da9400360875b000240803e4100b758800a080026900978c8128084ac2100022c80460800cbb8529788054097e3000681350e0004e08009f700481c801e0801ead03860880780800a9f00fed88046080008b08001070adcdd01e862bf6c025208068ed00029881560c73915000004811494951c005808175eb000114801e080259700d3c880482256780002021b4400286be5e400b4080238f00299480600801327044b2c81e00818c7f00063c8006080003b075f0080623c75d4007608012470a7a30800808012370054408004046908001e081e8ff00057c80240801543162e4c801a080044f00b38080300eb2a000060800853005fe4801804c7ec0076084411700007880480800ddb037968813808025cf00091881ee03d79c0054,
  0x8000e90800125018d610028048db0003e080bd8f000c7c8064080050b022584806c080010d029fac806e08072a30004a8802403bc30007008016250c8550800808020e701fc6080960c266c01ce080018d080030500a6b900300801499130e38806608011a50163b48034080f38f001794822408311c0022028248007201ddb40036080067f8c0088818e06d2f4028c05cc7c006c08001f3098274805408034450005348014080184d00662c801e080585b005b70801c120a08002a0800c2f03c50480b4081605700036c80320800679143e18805a0557ec00cc1102cc004008082fd000d748156046f800012bffea40014b8483400121cfd90008407b5780024080a40f00b140800a080074f01911c800e08007bb96e030801038fb50007808003fd02b68084bc080013700c91883ae4f064400321d7f88001608012bf01dab4801a08010a5011a588012080017b0b8c4c8006080015d092c088018,
  0x81e8b30003e8818629eeec00ac08000890b52cc82460800d0100478883b60800f17007c0c819018543c0008082604b0001dc802e08c131500006080a4704a98001c1b04e0003c03dab80008510268004c117f000024080035f018a3880440801d8709419080040fb0e8001e4417bc001e0808cdd00e6d0803803fdc001080801669003b9080b2080069d1a55cc802c1b2dac0058080018508002a504449d00020800295018a408018919b10000c1b80780004158a30010a0819c1f0000dc8370080037301cd7c81d611e810003a080013901056c80149c039400640e9c1c001416636c005401f60400307c8ecc00d008015492d2c34817608007090687d0806a080468d0010d480326eb348000408000651b5af0806e080580d01060c800c0802c9f00c994800a0915d800426643ec00260bfbe8014e08002f53aeb9480660501300008,
  0x804de1012bf480320b6e78000a08043a900087c80a408025b100082c8024081693f00014c800408001a50224f4813e083b61b0001e0812e0da4dc0010560bec0014066c94004012cef400b0080051b11c0a4800603eb90001c04ae380006049b3c001408000efc0e614800c170aac000404eccc0030081a8c00563a26980034480990015e080019101778c824614e1d804260804c7f005d948058080073704206c805c080503502546c80220d52d000361d058c00060834c6d0008b8803c08004e108b9e0800c087c429000168801403c8200076080005908001190a9f15003208004d50800623003651000a0f46ec00740803a670007b4800a080026501b9008026134654001604ba680006a5891c0012080033d44362880680f57980024da7bc000480803cf1004510805808001f700720080f604281c009c03c7bc00320965ce30000288078,
  0x617400056082fc6b0000648012080334700059080460218640078080fd190011648018080033b01d0048012a4d4e0002635bbac001e080148d000fb8803c08045c701d020809a1aea94014a080fbe30006a8808c6bda40000608003a107c87480820800e7d1b1b908078080144d0063c080560801d5301153c8036080022d7a6cf8803c081ed310001d0805a082306b0006bc808e742f20000208004cf13fea4800a0801c55000be8802404bd8001400825109000100806008000593babc0809a0a8c240038088dc9500001c8130315abc01ce01b4e000960805f330007bc80620807d4d001fd0800c045808000a0800449251304803e087d57f0000988024080c5470001c08010080108503cae08026118f4c002a19c7000012b7ca84002e080229d035b80803258dbb4000a4213f800c0083b3bd00043881100807e6b000cb882ce08003599a2dec83920852ed90001488024139160003a,
  0x312978001e08004d56893f480b408001c900e574800e098a3800c602a484004c21aa1c002c080006b08000711606f5003a1b56e80066080603700027c8092078e4803d80804fbb000428803408002cf4b49e08072081c35b00009c803c03f84c005cc9a07c003c07a0e40064080052f7793f4801e1473f000444fc0d801920b66d400400ffccc0008180000d5b08dc801025773c000c080d16b0001a480aa08007091110988034081581d00342080607510e0014c080357b06cb3880fc080b37700959080581919a0006c08009430018a88018069d080060c0310801dc0800bb70054e0805e080227500b2ec81bc0801b730032ac819a2729a8001208c317300008c808a056b00005ad4177c0016080073703246080201ac72000160ac8e4003007a7fc00083cdf0c02982ca0cc01460801079107138819208007cd004bec8052,
  0x1d6cb0001e08004a9007fdc8006886d780034080302900d3208020670ee000460497c400da080931100b6e0808201d96400560803c11006f50811e0800ce3001f1482ae0800c611e7288804808516dd0000388030547ec801260241240018080127102558c802a080384700570880700811fc90000d8801204158c00a8080547100081c80c0084df5100021c802c16a18c02569546c0006609f08cd00000c801808011a7004494801e08000f103f6a8807e10350c000e6d17100034080001f080007f719509000e0807f310002fc80360800bdd468c80805a383834001e08004b100a01080249c2978003c0475f0001c7f7b380170081cd410001b8841203c984003808021b5032b9c8070080035b4b614482a2080d4e30007008036082f73100019c800c325dd4003a29e5d800920803a1500203c80060800043080015b162d59002208045a3009954801a3507a0005e08012df006e048006,
  0xcf794001022095c006608006111d0928802466c0c0000e08006d9757dd4800c0d250c005808002a10064bc80d208004690addd8800c01e4200030156cc0005638e1e4002202be9002900355f001d29b2f1400aa081d41f0005388010183198003e03ac040016080bd8b001530801802cf400230d70720004c4c1dd8000808006b910fc1880521217c4009e2a7f28013ecb23840028ce1abc00500a1a6bd0000148004080155f00183c80546d8f3c00f025e834000208000ef028ac8803a08023c905f5448056080c9bf000178803613c424016008005db0050dc82247bab440046080568f011dd880c211a6dc0064065a6c02c4aabf2c002c024904006004090c001c080023b00824480de082f81500007880f008002950093a8804408029d70982d08112080060700813c801a487ce80024,
  0x10a568004a0820ec300032c80061d2888005a01dc2c001e08030df01e02880580805d41000378807a08003c700664481b601f9b8029808005e707c0f880c6060c8402ee046c800062046a4400241e60740022087810004a080dd6f0028048066080006b08001f302f8d1025202e9940004080007f08001391638e500060800eed218b68801e05432400e608009ad01f430804209a4e400400800bc30805bc800e08000670cd990801c9b13d80020161768001608a10e9000024804e087394300003080ba080aa710007ec80320803be100db08803401f950033e65714c025608007f7062f8883440322c0004e1c7e0400880c13ec000cb771f4002c08008530a721c801283138000601843c0003c2a993800e80f29b800020731e400100807b3b00020480487d8944000c236c9400300801aab024dec8020080944500293c800c,
  0xd7b68000e0f0cd400908f76ec002208000e90bb9f8803008005c91424b880300801d7b02c9b8805a08016eb0bd5dc800e2bdff80024085b8c500004080d23dbaac00782f3d1c002a7074e800160800493313ac4803208003f1036748801c08000b30220b080841ff93800420800f290081e4800e285c28003408001e7068d0080cc0800dff25d928802a080138b005eec801402c164002a096f980010080765500a4b880180f2ec8003c9135f000c60817c5d0000b4800808000df080051500ff4501423714f005c00836a610002b0801e080e177000d3c8034347dcc00066c8b8000320e6fb400040531e400720213f0005608143c90000f480d0080615b000864804293f66001100c9f40006c0805d4f0006c8805208001a300b7848044079804001e0804c0d009d0080100806df700bfa080143315b8001c080000b2efc8080420800161046ee480a2,
  0x319d40036080184d001050803007f2f000f810aa40000a198bc40008080a7150070f4802e0800209094a40803c0800ceb004518807208072a30002dc80b615f5180406b4efc401860800089034da0803008006fb009180802c046688001c08279b50000f0800821aba000480dcc30002808000652625008068080887b0044908018080010f028600807c54d15800aa08196550002b4802e08001bb65fe6881a0ce03a8020203063c0032081c8f5000fb080c010a810002808000f1012de080364a0334006e233738000401d730000c08000830424c8802a01b474001e08004276cf0a8800608010b100627c800e028ac000669bee8c0010d88844001208001a3031d1080660809feb005334805008017bf0553fc8046abcc7800aa0801a6905710c814e08001f3080021d058309002c08016e1002e70802439ee8800822aa9bc03f20800397073fc08394,
  0x80011b0c0c0c800c0cc9fc00141c6b6400ca0cf7e0013810000250c76b080600800b6f03129080081d21200004080169f0a68a88078072d68004408006c54fc36080d608000670f11ac8042080149f0011d0803c1890480032080004f08002931ab6ad000a080aa8d000b40805c26f0c800780803bff00069880640805e1b0009308092c638540282096833b0000288054285e00020882e870003c08069f7000288808c0808d410001a0808810000296cdb30800c081dea500148880260840a4b0002bc81e041f1f4017adcf748012c1216600004081fb01000498808a080138103b66480200801d990246ac8070497d54004e234c7800241668c00060029a00001808003373cbeb080060801c5500c32480420396c00018080084100ae30805656e7e400de0800943400c28812c6a6750008e08502c002c08029c30014d480220800de50e8a8880120800ed101b24c803c,
  0x1386a800726e48ac0072373bc000d20800c7700ecdc821208091f300041882380803607004128811a094a64000808119cb000154802898e5cc000e09bc6801320504ec00de08005d52d97d8801c0800161c68400803012a9e0003c0802b3d00097881d61f7dd4001808007f703a274804c080457f004044805004a35c003c080340f000ae480240805beb01fffc826808002a5158394803e02c0f800520807f43009144800e0806ee300f9e883c00cea3800640800989016500801808005650030f0804e9edc840032080065303fbb0803a16b36c00021938b800040801ec70016b080180800a61004020800e24533c00820800071080009d060c010060080bae30008408042100015b39a6bc805a0804bbf000a68815e08008f9ab48948406ab4d400054092b680002081580500134c802a1b95c0003a05076c000e0511f0004c08000896f277880020801edd0007ac8010,
  0x26ca8c00ae0918847000010804c0dc398000e20dd94001e08175d50002e0805408004c7008198802410e110001008000130800133105451002a20ca6c00ba080020902512881b0028578000c080011b1eebb0803808001a5080026500c161008e083b5d500003c8152089315d000020801e08006fd004b2c805409970c002803dfd40014080b83900153480fca8ab9400040800641022ecc800208030670006408012a5a24c0036081fc870003d080160b0274007208046a90017a0825a127f64039a08002d72e3c3881649933500022080c3850010ec8050080a81d00091c802a080015108001f303e3a900280800653004488801402aac00058153b1000120800fad01dfc4805c4ab594004e649b28015637e85400060800f43590c20801008000a3297540800838a6b00082038afc00aa0802c7700167880420810f370001fc800a0800b7ba49f40807e0801b471d9ba480080b92bf10000048016,
  0x926790003208ab94300004c800608db80001208002f500c2cc8070080010107f0bc8002029378000c0a4aa0001e07ae0c000a7ac7f0007408008ad0a5c0880f0029b5800b8261d6802d892910800fc13de1003167d63dc004a09d19000704f3710000e4f59a40046080f72d0030788230080f25700266880040800b5187378080780800e9b001650800c1454880002087422d0000c4802e394f08004808001b7c6ed78800c08025f7002430800c080170f00301880a408001af03c2b0801e0800de700388c80f00800443009914800c044aac000a08000bf2b2ca8801e0420cc009002256c026a080618b01d508805608a554000c02cd1c008e0804bbb000fa8803008006fd2c404880f008db5805ae8c9cfc00040802531002c3480900803f37001cbc801a0802fe701d440800c080023900dd18800c0cba10000608021950016f4800c,
  0x494c4001808107630015fc8014080082115e6448028035c7c00420800b2d036eb88038034d7800d008000b3080019103fbb901b8025da800220800241080070900b6dd004808004e10945b4803693538801ee0814b5b000d04828208016930014f881d408008e9003dd080ca0800ae7003864802408000df080019911934d0086084ed4b000368801208cbe4500002c804206fce0009ac4b78c0008b7abec00280805d6d0003fc802c08035770007ac8028080d99f00018c80060802a8b029fb88018080086904da78805a0800eb1003a2c801a08015b5041b40834008007db1305c08008024ef00030080169f00b8f0806a2bc344001402584400580b5e6c0032080358102c840801c080475d00520881b608030ef02ee84801a4630a8001c02e4d000de0802f1101de1480a805ac9c042c080074f03ff0c8048025e84000667aa900006080cf8900225c801a08003fd00ff508018aa5c40001e082399b00055c800a,
  0x806a8701a42881ae08000ad06ed84800c080254f06ad04804809bb74003c04056c00361a1e1000240802c0907bd0880260561dc0088080568d005124813841b46400da08003fd05cca88048581f3801da085e5230000c482ca0802303002c30806408383d1000048807401b1a00018086838d000170802a0877851000064803c025364009a080856300075080cc08017330b9d78800201a1bc005208000f11955108002080013306b3d4801c04b90c005c0801b23003a24800a035b980006687dec003628bff00012082b853000594807a15cb68004c5feb00008c08364990000c881060800337005c648078c0b0c400a8080040fa50744801201fc380092080191503a66c82fe08003a100ca08822aa5650c00fa0802e93018d50815c080c34f00988880800803469026d688018b47ec800060802b3d001694803c168f64001208001cd00d580800c6df6280022,
  0xd3c28003c08001370800269022c010024080570100bc98800408090c1004590807e080a30900120c80122cdbd000922b3b7c004e4336100364080007108000ad0f16f901263958ec006e07bda000460ebddc0032034390003cb4af580010088299f000078803208006a1028dfc80460804a23003f48811c40d110015c084c619000158818c01cbe0014e3789fc00389433e4000403015c002a0813391001d58802609cf86100001c8028080005908001bb02cdfd00240826ba9000204805c087bc3100008c80340800b03001434807a080030500f200829a85a96c0066080006124d000804e0279ac00820801c2700366080de08006175a11048006180408000c080003d042180805a927d2c00200b639c008a03b128002808012fd00dae88018080259d008508806c080025f0206a08026139b7400520800c6d0068708020082932100007080880800335b7732080da9a6a44002a,
  0xa28c38006a0800d690f80ac801826de04003c0832be70006e4804a2aff2800401c8438001a081ab8b000df4808439ce8400040801e6d0c48fc808a0801bc50192008030187fe000184d3bb000784c6980001e081b6190003e48086082fff5000068804027f8880006080c9eb00018c801e3a7b50000208006b900c8b480460800a8b0196e08030a1cb80004a6b104c004c04f5cc001a0800377083f608004080e3c500262880181132c8000c3ee6500024080b5fd0008e8803c0801837087ff0803012927000b008006650057b08238082f7a700042082460804c6700033c800e08155030003f881180672480024080017504fd4080bc03aac800ac0804ce7000450803808014b103ef8082aa064b8400bc08211df0001548054080051b12272c800608000950b6300801294c8dc0004084496b00018c805008043a5001f6480640800a6700177c8044080582b02e9648036,
  0x80e6ab003454822203a5e000640800b5100a4288032080635f00295c804e36c028002e08057c500860480200800067080008305026d00280ee94400328444780016337bcc002a080050b0bafd880606f9ca8000c08000a308006a302c85100620805d6700503c802a0baff800b20806011001e3c810408004c144677c800a024798002a0b454c006c0801aa70b672480a80800e6b010b24807a08150f10002a880400802c9f00244881760800fd30e7f44820e23f5e001140281b801c20800f170a9614811c08075770004f4801cd2ff2400082adab400180850711000034805a0801e8913e5b08012033154001c082e04300021c809808388cf000134803c02872400b41b6c5c001e08017cb007a78801008017630146e8809808004d5096a288022c1cf44005408006fd02922c801808000d34b4b6c805008006230035cc802e08732130000c0806808001c1019630831e091f8f300001482dc0801b9101c5bc820a,
  0x32fd00048084c9a30001e08110116bc0004208010a30056148096086ab0700017080240800287080049d007e5900b40435e000960be7e690000048010080118334cd1c80842fca3c00320a937800303761a8003c062110004e908cd40354060e3c001e931b100028080b91d000f00819408006ad0059088148080718300e5c880124f36d400a80813f27003a8c800608000890ae8e8805466e6a0002a080774b015dec803206240800040806c190002a080540d7dd80038039bc8001c0800529005a908050088e62700011080460504b4021e0800f430018f880820804bdf00333c800628cf080080cd58680036265eac008a620818003a0803ea102e9bc805c085c3c001e0800ef9003e3080221c58c400060978600030080008306240080361fe6b4008c08000e9072eec80ac1a31fc00aa080443f000a3084ea09ac7b300000c80ec,
  0x3a94800040800d69241b008030080088302c6a080080800a8b04fbd0802e27659400aa039aa0040c3a39c800aa080c7ff00088481b0081ba0900029c81140803a1f029b0c80460880acd000060803608056f300042c801e100001308000716e71c90012080132d41c72480081fb4ac006436a5cc002003929c001603d1100032025cac001c0800f43027d44802608015c100ba28805e08020630154a4803849f5a4001005d09c007408b087f000064804e080059f0bd238811e21e6040024080004f30744c800879bca4001e989df800181884f8048a080092501268481860817bbd0001f8801208016d300daf480021cdc300042080055d5705bc801e931610003a126c0c000c0819e9100012c80e008009ef0a888480760801ecb0c6bb881140809eb300e130800c08026f5028fc880800803235003d58801608008bd01019480260805597007ea0802a081292f00053c801c080841100252c80d2,
  0x1e28c016e080128f1a8c90805a0802273063efc800a0800a990254b880c60819c1b0003b480fe0a9ac000280794d00030080013900ba9080900a089000503c56b0004008056ff00189080020800241020c9c801c08005d11a1ffc8020080042505a064804e08010bb005f0880b80206b8006e048854015a03f34803800809e3b0057b883480498380018052f78001008003cb01171880b002da28004003421800ec0cfee0000408ad38f000048801e1157940060080004f12f174808c084f441000064800a01d3d0001e08001f7080039702711500120803e09000630802c08024f7002998801c0800119021c00805008008db0037a0801c0800aa93f7308800c03b7900044055418000608008e188ebec803a0801ebb0132d8801a023b1c000a35f4c0002a0311dc00440216d40006d8c9c8001002302800901e27a8013a08016c323f81c810e,
  0x7861800140fc0800036080161500cdc4800697b14800dc080410902af30802a02280c01109d2b2c000608000d308004cf016991000a08008c301f7ac805408004fdcb5614800605e6c8005008f728000a08002b30f05dc8030080398b003d4480b4080078b002ebc80a40babec0010b69274005465eecc009e080092303e44082ca080457f001dd483b4080016f423b6c804c7f43f4004208017bf001b4880c60808ecf00033c800c0842ac016e022b780014186c8000220293ac003808005f30e4b74800408005d5017d0c8006083ec2d00007880802b6928005408012470014908052657fb4000808000c502215c8016080269f000e708056661c64009a028d100032472a74003a080153d001a288012021b4c00668dec880050080031300833880829d6a9403c6081883b0000d8807e1349c400ce081abe1001540808a0832b930000c48060,
  0x80075700a61480120e7ae000321e6a04004e074020008408432bb00039880221fbe34004208003a1040830802008047ed0040d0802a0800b7b039c44802e34f620001e29250c00c8067ebc00580800c5b4c383c81ee080125322b80880ca0278ac004208184f9000a5082f00802903001990805a1178cc002808109d500075c80480e256c00c601b8d00084080015d018108810a3a406c0082080183b002490802c5e065800a008005cf8cf32880500ec93800d0092c580050847d68011e0803daf000a5c805008005ad01f13c80160801bd113dc1080260800949001fac8006a2cb38002401bad00030051b9000e8080020b02c100804ea205f4024e08061cd022fe881c808034c90007b8802406419000b20800cc700251480de08019b11d2b3081020821cd1000bdc80d8081b64f00009c804a1bab580036080030501033c80121adda80028,
  0x40002c0038020c2c00180480ec002e05b6b0003008003b9052a108006453aec000259326000640804ac30459488180029c28030205080402ce081ac15000108803c08002c5756a80802646085c004e08000f17de4f8805a9358f4003c082e25b00022c80961acbc0000c10182800581b817800560807ced000434815c082b9870004548064080595d005afc80120802f4b01c9088020080ae6b001e68806008035c30020488070080671300b1a880c6080ab89001fd48006080028d0271b0800e06bbf4002803c93c00960fed48001832d6a801dc59e8500006422d44007c0801ba7121d6480681c05140066829ed0002408001b7da478880dc08008a515d0b080c09f86d000aa05ce94016e08653ef0000e081d20800ec3014a548038080138b04171c80c0080004f08001916ec08501f60800dfd0016e08014082b1710002c88028080588d0020e88012,
  0x9c43150000088064080003d080007f0e2561004e0800db776749c804808001b1389a54803808086b7001cc4805a0810c33000250805e08136790001ec800c082687f00059480b483fba40024020f1c002608c3b47000040800a08004b100dfbc801e080001d08000590dee1100020819dd70005b4800401ade4003608002331e2ad881407d748800a2080775f0064dc801618568800480fd008007e0d89b40078224124002c08116fb00232c8004370e5400360803e0502ebc0801a0800cb300b4ac837208011690065688070080385f000798803c0802f570005d08012032e74001e080064926caf0803e080877700363480b20800b57ac8c308026434d040004080538700063c809c22d31c0054080478300053480020800f59006f88805a3096bc0042087efd70000a080760febd4000c08075b50099fc8054127d64003808056b1000f1483180800dfd01f184805208147050023d08032081da0d00007c803c080b443003b2c8004,
  0x80062b1a8f548018080143b2d3734808a271a000004082b447000828801808001190182888054080064d14166080440a5b180036080b0cf003ab48018081d28500018480b413828c00720808491007db0801286392c00720811ec9000298805808022870da26880380a32d8300000880d2066194012408065fb016404817a0803631004248810e080a5970005f481bc08002cf0e9664844a08003470d368080688d5e90003c0801fe7080d88800a08042850311f4802c08007cf006094800a0801549001a28802a08001cf01a70c801e0801aff00b83880080203f8005a17fa6400244a23340060082374300053c802203b8c800b0080098f00fcf8801608011151512e480aa080007102763881b60800329154d8481c2572c68000a4449cc00200818247000ed48034080b33f0006b4802c02819c001005493c00268cfbe8018408000df3b0c40806e080667d002ef483ae080b6a50006c880ca0dc29c0026,
  0x804e19002b14805408002c50981cc803c0365f4021e08000d308001cf030c6900d008081b300e658800608725c500008480060812fb30027c08030048960006201f66c002801a69400200c87d400b208ddd2f00007880360801c3d001014801e08003b30040808012080bdcd00186c81ce0800de72b95c0839cc801a8002008001a528df48801208da95100001c8142080521b016260802c0809fb3001358801c0800815008af0803218fd7c001c080911300030c804a1d49e0003c1ad50800f602b03401260801039006f10812c032588000a080078d74097c80540804cf300545480180800035080018d1d541d004e0801c331a9cd0801401a338003c080349d0025308004051438004208078e5011bd480500803a79002ecc81ce01f718038e01d72400f60a6260001808006ad7d80b080620800c6d00580c808208022bd03202880e6111e440004150f6c003611f988002408000c5405720800e,
  0x806253022bfc80200bb15c0022322518006c08000f110500082d20802c5700767c804080991c052209b54650000188008080ba2500a4d880040865cff000180803c1221a800722ded84001a080026508002bd0137f1001e080236b09c92c80720805d5b0035b08006091dc5500004c806a080038f0735f080321f1cec001e81db70000c080a5a700207880160802e33080db4809208c0c80016080b57900066c803008020ff035a8480141ef5140072080059f0037d08012080103d001e34805a080b3ed0007e8801e1be8cc000616e4d0001001df7000800803ab701967081fc17d79801d0080c457004b3882340575b0003c080c6350006c880720804c2d0042ac822e080030104283880d22987cc0082080077363777080680800dd3007060811408006830e8918800a080025f080042700a3d500120800dcd016380800c080017f093af8800c0834d3b000450801e08642d3000264800c352ecc002c1c94140028,
  0x80299b005a50801c195cd8007a0285dc006c03045400480208b4009a7b69a80008080742d0073d8802e080b43500084c802408000c108002bd0236dd00ce1b31b80030b58c2800180804fb7000458802e08000c701c6a480960800f9500c900802c080dbeb003b68806a08098c3001b9c855208072e3000a508002905f440024196eac0070cfc5c400300800c7307db7480780ea53400060946af5000018801a02310400040801b59004044801a08005950078c8804e08012b903015481da08227990000f881020973911000014801e0210e80046084800700021c800c08010f3042264801208001d30baea080264c3834002e08d922f00001880bc08008690142c0808a081070b00042480580804bbf00174c801808014b70037bc8006080137b0018c0804a02f08c00280dab14004408004fd008624800c08f66a900001c803a082929700043880a25134bc005a08009a903a9b0801208000110d63bc80a8,
  0x2fd3000260f2ac4000a080146b004110805a459ce40066744db00056028dd400a002f72400020802db3003080810e0261bc007e0ac1227000008803c024410002202c52c001a5669d8001608fd18900003c8018c04d94009c0800e7500fce48032d6c18000945c81e8005c028d20033408008bd0d2e8880081b83f8003c080112d00161080d204747c00de0800b470e53d0826208018eb01dc0480080800fd900e44c80220815bff000138802408088ed003e1080500a1e7000422e4c8c00540813f030001948034080013700cc9c800c080b0050052148002023920008808011d104cef080625173ac003c0843d830000a480888281a4001a1e2350010c080f7cf00067880423d8534001e08017f30312d881081541e800a20800f53219abc80a208006790adbe081ec2cede8019a4a00a400940801073106704809e,
  0x829d770008b480c01171dc003c0812bd50012ac8022091db5f00003080080800209080035b01fee100880bbd10000608e18a1000024801444c7c4009c77be4c00161bc9180080073168024c0608e0006025d0200004080751f001cc8806001f6c800422bec24017c080025928a104833604fa5002a63771ac0054080320902a5b4802e08000ad6518a080501a414000520951240006369e70000c08001af0b84e88026080440900254c8028081e029000204800c0821c95000d5c801808007130344ac803c080027702115c801258585800747103b000242b949800101002ea5003138805408002cf08004d50093010006059f4c003c0804bbb0183e4807806fc0c001807da6c00185cc4cc0006880ce00024080013d01df88806208004930044a4814a51548002d403de4800bc080026b01676081a8080036d0763b081bc097ff470000188024,
  0x800313175d7c80720801efd00af98808c08022210b15508012081c613000d64800c08001070296b4800a08002e30112208018058bf00068becea0001e77a65c0012080018500eb00804603c6cc00840825121000084802008083e700032c801c23dfe40006080982900094880148b7bc0003c01e068005e096185500000c806e57ca30001208040b1029dec801c080004308000970b84dd004a627ac0002a07d8c400400cbff4000e0ba7f0000c08008217cc6d88010080351d000bb8806809d92800189c4688001806e5d800127f4644001e080006d08001390b678900547a95a0014a0804c0100034480ee080c96b0026d081a0082eee50006b0809008000d3142550801e0805471001f0c80243147bc003470c7f400e008002ef1f738c80040808cf30008c4808402493c02b25f05500360080e29d0066f0809011e6b0000c4dfe680002a1ef940024,
  0x5d2d00342080045500b55c8032076fd800100814539000888801e08001510baeac80420d702800aeac395c008a08037f10221e880ba08071d1004f4480320800ef94aac2080060802a9d002f5480180800a8b055ffc80b40800b2301085c8018085c3e700002c801e0965f4f000010800c0802e790007188018080a691008c9881e60846cf10003dc80e2080269b000bb880a4080ab110027d080ae051d3c00781000017080007f8b294d000a5d15f000aa3f493400168d67b0001208009eb05f904802a04a35800ea080025700615c80ce026bd800dc085c8610002d0806e080006b13676c80128138b0000a080299b007dc4807808032f9090fb4805a4d10a8002ca3042000060801051065f748028124854004a0e5870000c0800a31001b8880a62731d40104093d7c700001480180800af10048d4805803dd94000608a603f000018804801f24800c0080006d10189884ec3047d002e2,
  0x1fea1c002aad7b90000c0806377000ce88070465d68006203e7940058080062b002d3c81fe0800fa10e35f8813808002510ea138807e1ba5fc00061476f0001413c258002422f420000c0e4938001e08032150005a4800aa97da80026037e4c00480815a69003314800c08005ab081eb481080825127000dcc800aa003e000141afc380072080725500851c812c0325e400420805e270011688028901db8003826bd7800640800a811b8a30813e7ca5a403ea08000c1080012507aca1018c08003474286288066696f3c009208033cb001eb8802408002b342a1b0800615124c0046080005920acd8801208052e5005c4c818808eae400a202668000a60800f4f00170480c803cfec0006080057700af88806009855800542556d0001e025b8c001008039eb0056f4806c0a18c3f00000c804a1d37b801c0080003d42f88881bc,
  0xfa2b401ac080033d118a8c80480806217019a0c80280815e39001cbc808a087b400018526230001408001c108002ef00c839004001f188006e0801cf90008e4805208000e903ff48801e0800841002ea4807821f4bc004e021360000c080384102cbc880fe13231c0180079b5c001e08003350106f08070033450029cbeda6800d8080c0370028d880041992000098080049d0a5370803a0800ae50f41c480060a6a10000608008dd00729c80c61642f8000c080052f078d20802c085d1e500023880760800b1b002f4c801208002cf09a8a8801e54efac00080b0ca400ac08044d701babc800c0800065080006b3773ad002a080026b00dd28807e082ad5d0001a48036080035f00bc4080bc091da8001e7aca64000a047868008008002419024c880b208002ab0b51048036080103f001f38800608091bb01274480ce0803a31002d80809a080228701b8ac803e0800c61019c3083e80f5a00009e,
  0x801bd90024ac80240802b8d00758c80ee08c4900024080de3d0002b880362cd894001a080017b00c89880040801e0b07b4208008041e10001e08000df06b7ec82be08077e9000248810e080b63300280c819008007373c36fc803808002e309b5fc800c040a74007c06eb740006080154900b8b0801808006fd0040e080080800fd1004610801630d14c00a40c40ac02700805c0501664c801c7260b400500868e9700008c8090080340f042164806a080021d0073508066905694004408001010de22480220802da1069e5880120cbc0400ba0501000042082470100068481340805003003f04806c0801391001ff4808a1b4bc800882cf208009076c1e800480803145013308800c080910300021080240816727000588801e080007f08001190d7e2d00f2180000b7866588270083be870001a8810208001193d195c81ae0810a6f000c7880120809e230005dc803006d854000e08002e3080ca8803411b320008a,
  0x8881000ac380988001a0df114000a084f9e7000150801808003f516c50080420800e9502891480660800bcb108e708002046814002e08040b101d610826c11b8580054080089f003190839608001a502308c80820808b0d00d02080302073c000a2180ccc002a080a6cd0003a8804e97f374001e080008308001a3083a9100a803a6800072698c4c000206f2c800d809035d9000028800a02a1d4000e0800083024548802e0a2684000e0ba140000a0800503caf8cc801208060cd000318801e080006b156ffc80200805f7b002cb4826801e6cc001e18fd8000140810aa5001ec8804008070ff0022088014080a18d000430802e080ba6500120c802a080001308002830c0f010084080161300265880903cda58003e08032e900148c801650b0b00026a1d22c008a28943000640801fb500751880060804a8100d37480300800d7940bef480441203a4029e0812c2f0003488152,
  0x83d844003a080044f1870b0801a080094300275c806a0800065083b08800e080220f00073c80420801615001e28804e08383890003f4806a0800d3f001b48801443b530004208006f722117c801696abc000a8130bf0002005a79000704151100068080206302978080046900a8006608214e100033c80780809f430003e4801e08538002e409c7d8b00000880e47ab7b0003c0800175060ea882a60fbc8400900939dc01da08003370168b8811a0c8dac0040167d8400060801597002b988036081c2670000fc8012080c9b5001368802a02309400060897d800187544e800686599f8000440aca0006008003fd047b2080840311280086080005307120c82f2bbf7e80072082e20b00005480c823b28c01c008003051299548032080051b181a5080a808024cd000f408036091724003a041820001e368814009808004cf015ecc8012,
  0x4f8e4004408014d5007214800471618400060806109012ba0800208017a504ec148028666f0c001e119a9000363b283c00120993c0002a0800167080028d049a4d0006026160003c0847659000078805a0ee1c4000e114548000a93a59c002402a0e4014c1b3efc025e083887f0001a883c010002a50117c8803c08019b1003910807008064430002d0800203ef14000a089bafb000018804208015f700cccc802c0816171000e54801c08004d504392c800c0802d9d02337c801aa7ed98011e0807aed0015e4803c08008834a9bbc80365ddcf80072c4062c00500b790db000004802808573ad000054801a040430001008019ed185910808c080025fd12b98802e01bf6c005c04276400120802f51000500801c081702d00067880240e4a8002720860f0700026c80ca0421c805ee0817959000f3c804408007bb8e75cc809008023b1042974802e01ab980002,
  0x1d250007208027af0073ec810a0bb628001608e5e400b6081c2a30002c080342e4628005405151000aa058e4c00d84bd9540180031084005e05ed10017c0837ca90002d8803c08006f702cc80800c0800cc7044788801808097f700023880b808022db00e118803c08018b3018b7080300746d0001e0800ed500855c801e08000b55adcc8803e0800f07007cac801c08000677246ec800e08010e7002078802e3b301c00181c7c7c000601a310001e14bb6c000e08084af006698803c08005bf035740824037b040059408009f70acf2880520805b1f000c6c80720800c6d0611108026081b8030012c480fc0808dc000401d28c006608a408002a08007457b2814804883fc7c003c080a0e500051c800808004cd008e648034039edc0006089e4130000788084100110000c0803f590470588024776550000ec0907400100836379000654803c,
  0xb58b8010e080010d02bcc480064090f0041202fdb400085fad4c00060af97000100807361000690800c080b39300b23880387253980052080052f7f22f48012080002f080007109798100200800a7f300d40801e08008a50052e4803606c0880136080033d214b3c806c0806917000b4c801a02cae0002a08035e700373c80700fa0d4007e080289700c390801831ee4000120800f4f436d0480de2327a001d408001a3033b5880c0432138001a0d09dc003c37d21c01000ad3dc01081a3e44005679505002f40802cef007328804008086990001f8816208003f1165bf4801a0802b31016010800a32cd0c012c3797dc000e91a8180022080c2d5000b648012027600000e080133700a34c803c10f274002408033a108a58480120899c5300010080545ed038001e75436c007e08008294f1c608280036a20014c0800089022d08801c,
  0x8072d7001b7c8432080150b30e0488052080028300594c803e0f4d6800240801b05102b80802458c2c8000698cc2c005808008f9aa5f2c80489b89bc002c08130400461d6dd80006081a857000f3c806608033cb0562b080620cfd64000a080075520947880120800b231b435c801a0800035080011509df01002201ddcc00206e5ec4008e0d7ee0001e080069d01b6b480a808006bb02dd5c86801492e400fa0834bfd0004e081020811543000174806c080823300e7cc80086ee97c003cd0bfac001e0801a7d00124080242882a8007602760c0012080092b003318801201ea2c007a080019901243080186651a000120800c0b04c2ec801008171df0000e4800208000ef08002a503347900664b967c0012080fa130007a880520800dc90d161c80080800af352eb44800c01c144008408b6040012041d1001842172a80050cdb748002aa70b64010e,
  0x8097930015fc80362da08001a40800035080003b5f7c49043a08078070004c4816803d0cc010c080084104632c80420808f800a408023e30119b080280802221062940802a080009d04491c803e6bb870001e04536400480827b1100091480101469dc00180fa74c001206c0f0000c53e27800fe080013701beb4802e08000490800101036fc1003220e8640010080263f007cec804e080163d002be08050048e8000182c6470008e084d83f0003548206080a3e1000538863c08000c7018190800c081f55b0002a880360800101bf78bc802e0801999000a50809609ed54002a231570000c6c81d8001e3233ac003c2e4f94005046270c004c08000a3067b9c80304c7f04000e02c4b0003a080001f08001bb073f8d008a08d7dcb00001880020e5a74003c4bab2c0036094030f00002080100809f8f003840804e03105c001a01ab9001ae0a613402e4,
  0x80f6530009a08006080877100080c804007269c0056080332f004358807c080003508003a10dcbf1002671e49c02c408004270038cc80340348fc008a1847a0004a1d6cec00044d7bc4003e2735a80022080dca900332480380803d43000424801808025cd00abd4800465daa4005c08001c12d64b481c6021fd800140801003008c3080100831b6b0000f080300892d4f000030800c08000953a95a88012074b14001a0840559000040806408028f70008b8804e0828c250005948092041eb8001608004c70056f4830c08832f30000b482d805335c00ae080d96d0065d8800a0ae87c00b60800fd1024a58804e0800c5f00aed4801208018671f2728816028375800b05670580006dab034003608031450012b080160800449031f74802608009070018b8801003ae78007208016d9004e3c800208010c100131080128042e40004080123719e3248044080151100233c80580801d7b077a848060,
  0x46da70002a080468d001b348048084386d00028c8024080c15b0003d480760800827238428819219116c0026080b6db0015e88480433d48003c1801f0001818b26000a6080000d08002bd1a3e5d0020088040100004c8034071acc00420801a9317149880660a160400e4128bbc000c080009508001390182ad003208017a5004e08800a0e4a8c00260801a1705a11880485dc0380064080406700c1e0808c5d6388009408005d11d7ae0803e099a64006a08011c30170d0803808003053b6860807c5881680006080a41d00315c808a080033502b968805002b7a801ea0816d3500015c807424b1bc003608006fb0a2880803a0807bfd000924800804756400be080268f0028808228080006d08001bb05d39102f00800833203ab080d008021e51499708008081e1490018208036080d92500094480100802e0109e01c807e08008f50089e8801a9fc34c0040a072a4001a05e510001c038d7800ec,
  0x80026900ef3480aaba7e9800942421f0006208deb4001608000d303726080080800f470023508094373ab8003209589ff00001c803c422cec006408020770098348086378a8804c2080f48b00143c812c5fcf6c001202f1080022181a4c000c08023e30108cc801e1de6e0001e080509f0004bc80080803491000c34801c05841c008408023030035c48014080d9a900037c802a08029230010788082085c5c003002658c0006059b98025a080092f294adc800cbb99ac001c08000591919dc801e0800577045498801204376400200800d016d02a480700ea1a400200c764c00aeb3bb08010608022310103ec81620800fb504600884100817a7d00047881300800175019c98800e0800b7b01caec802820322c000c01d64c0014029fbc001003350400082fde0c0034315d4400120800107127110800208516b9000154801e,
  0x80968f00034c817408069a3015e3c830008064c1004804804c080055700554480301ade1c0012082f4bf0004388012237894004208007c90711c08030092ca0003c080076105ab28814608003a9080048b006a0d00c02e11d400460800259080060700a231003205530c001608002dd7e27c08048039cf000ae0800655063d5c806e08000c5080010f046a1900340801a11002fd080f2080289f001f4c8066080b7d10010a081cc08367f10002e880bc0e7350001c0800d2d1d7a68801e019e9c0020080059337440480420810f5b0048b8802a240d2400e402674c004c52a9ac0090080051b00498c80361998d8005a0802a9d00089483a2080782b000420805c4c50e80154033d8000387177d000580800515018ea0802a079284002608011a5006ac080280800e3b0eb0b080de1b4a0400aa080015b0240e0803a0800dd303648c8018098532300000c801408084a900106c807e0827c650000f880a20b7e440004,
  0x8051e3008d4080300801795001a6081ae07aafc006e360b9800c0080b0e1000578805a01fb440012080160902d1108340080a1e300087080500800515018a108054080074b0b3c78800603ea940028080010708002830c6ffd00189ce40c000618d350000c0802011000b8880260859c150001cc80220801e8f00100881200800059401b3880084238a800288e645800b609c2bc03583e56bc003e08001b108002e30084d1000c0801c4b08f738801208c1a40022dcbb70003c080bfd50011e8804208016cf007a1c80d2280000362f1b0c04408498bb00012880c008000c50a0d98805408003f128dbc08058086e5000080801de114230080ca080529300c18c817a02320801e80800acf00dfd8807245cf94000a68517000380801583005cc080427bec3c00123dafc8003a080059900909c8054081dc6f00015c8024080009d080042708dded002a08038570332a0809e0802d0707ced480700361ec00ec,
  0x84c6f900005080220808ad700570c802c0807cf70005cc805202b6b00084080112d0019388048080756b006648801a0314fc001605a6780008080003b04cce880360876ac00880800047080016f087a8d000e3ac6f00114241cd800fc0864dff00025080340805461027eb88032080a6f7003e3c8030080050900313c80a00800d8b008874809208001cd6f5240802a1b40cc002866fd14004e0841d9b000300804208018a7006294803023fea400d4080f3c10012448442081d5e5001710801e080175d057c0c810861f884025a0800ce53b4c50805877094000200801c2d01cc008030080142f00d7e08004256e1800620801ad7000e24809008003016d35dc80281dd804006008034550210fc800c11235c00ce08219050003508034094db800080851c53000268802e03ad9400260800ceb016ab080d8082f441000860807cab9978000c299c1000780496e0003c080089b0040f88074,
  0x8000ef27797882bc08000ad964b0082ba080b4490017e480460803565010b00802c08d5d8006c0801223000f50801808105050002e080420801445020f44801672d410002008001390893b0801e01b82c000a080103d0026a080600f1fe002a2cf586c007c080049d479ff4806025467c00140800aab07624c804004404c00e023e70c001c21d734000208003e5010a00806c082337d0002a881a80800ef90a2df8805608000890e2324802801c6740036080da7b000db08038080008b0a280080be66b4e4000e0846853000058803603e23c0040d8c7ec00b608055c9009cb080640c3318004408036ad002240801008008e1460b60809808b3e37000050801208001bb083fe4800c080c317009e0c80900805989000ac48040045edc007e08971bd0000188036083e51300036c81440aee7c0240100010d041d9c80500803091002dbc80220800241080035501d641044003c1400066084ad5500010c8012,
  0xbff20004c0801cf9001f68806208387b3000094802421fc94009c08051a30002bc807208004e1008fe085d001be0000760a7d3c000c080cbc30001bc801e080049d257ac0801264323c0054088797f000024809c08038e301feb4802ade1428000c08584fb000030801a0800199120fd4808208004a300d81881da032ed4001a02e9f0005a080354102e57c803016546c00361abf10004c2539080018025a88006e6b690c00460800251080028d01e48100e408000971df44881ec2a94e0005608013c3004594801e0299980004030330007a34cebc005e0800a93024b40810881831002be943f5c000e080130700299880660b77b4000c0fe35c000c0808a0b0001ac803c04e17c0060bac23c006468757c002604487000be0804d6b005394803208988450000b0802804a5e00048080ed2f0000f0806e08029650153c4801e,
  0xa1968009a19fd64000c080006713f3bc80480800d2100414c805a112c980032094f64007e080035b00861882280800a3d09ae9881a22f667c003808069f700425c804c2dc4a40008b9630c005e08024790310e0800602c8ec000c36d83c001e829b000008080357d0004d080ae080558500272c800a080042d03708080260814c23001dec8054080bf4d0081448376080026502f3a083540c8b08001ea3854c000c0838963000054800e048db800480807a23012db8801e0f503c001e0801d4b1164808078080006108002810e5d31005e080044f016a4c8018080121d00267c80420809161002820803c08004a902761880260461fc009c129ba400485c20c4004e0801273009f0880460804d2900ab9c803608001b105a300801e65f01c00aa0801ef7005c9080520800dff34f08c80380a5bcc01c008033fd0027b481320be818004e177084003808002411310bc8006,
  0x824feb000198804a0f0e0c00360352d8008216b6fc009e175048002a03455c003c0800b8d091acc8042080c6cd00068880880323b8031410df90010202e70c0022080503f0033a8802408016972cb32080020800e570016dc8034080187700108c8014080154100187c800a03cf4800785d0768008601f774004c081736f00168c80063f24d8005a08000e33f744cc00c080675b019d7c806208031c703063884e619fa2400120800557006d28804c05da80002008101ed00104080b8082b6630001b08054080007108001e71a2c09000208006ad13372480280887cbb0000b4800808000b301e7ac804206f1400010080002f080017f150721005a2e1b5c009e0415300004239dd8003008017f3057648811a121ddc03b6080108701eab880249443e0000a081d98d00059480380dfe5c004c11789400080801147001a5c803c7ca62c000a2360e80038,
  0x33484002808063f50007ec8086067040004c08061f100b77880780babb8001e096a06300000c800608a8fad000090800e0826cdd000394806ac9510000120216b401045538c400e8978504008c05e994018034bcbc000407ff2c006e0800bb7005d8880520f8484004a080156b004130802876d580011008028970aaaa080487df530000a080685d0043a4807e080b1f100024080509f81e000040951231000018808a0800eb900747c802c0801f0d002dc4811219918801e0080094f11c47883480804d33040c388042070f2c000e1e4838000a083210d00027c80061753f800320800e9502764c80823393f000784e402000362638a4005c1f6db4000408007ed0e6fac803c0d3ca4001a0802e1900bf18801c2225d000f61fe4a400ae08e2aad00001880d4793420004e01befc003c01c514006a,
  0x62a6e800b808006230a573880861e3ff4014a0abd869000008819c06576004b080d600024c159df8002602b4440016080230901c53080060800c0b31d3ac805608011a5117b48800abe91f4001a46aa50003006c350001e06ef84001808020c50049f480a60821893001458803e2696d400520800935039798803e0e78bc001c080680300f5048026080178d01c8b8801626b9a4010a080039700c1288052080078b1838648072080010d05247080620591ec004c08026810463448018c58ddc001a08001f7223c70802a1491dc0028c86acc0002080018509a3b8802a0800089069b44810808e101d000034817408005a7056be480ae026e6002a4080013d0a1dd8828408010730414d0813e08006a107eea4814855f53c000e1ab0e8003008006bb00de38801c0800f670022b080320800305022f9c801c2682e400180802c6901a64c801e08029bf01dbf88056,
  0x3cbd34003c0802dc5001cb480060e1580000402fe980006081dc5d000bc480020801433010bf8800c7118f0005808041330493e0804a080042700cc8c801808043a900b3e480b408755e1000134803408225730006cc800e315e5000120e62540006080008b021bc08016954084005008000c50878d4801c0385d4004a08082250003b8809c09f92250000108264089f1b1000028810c08001af07881081280800551ba79c08036081ac5d00055c8006080015108b418804608099d7001254801a080980b00c238808e1db50c002408004fd9a4ab4801a06de10002808002335a8fa0818203659c00dc08015c50e7a2c8294080014b03ab9c80481da66c000c08047fb0020dc805401e78c007a08014e70030988040251148008a080012526dbf4802a08006f700381080080800ce300bd8080c40f14e800141591100006751f0400782585240042d9643000460800241044cdc800e,
  0x80018d00eff0801c07f69800e00800dff001f88803001bfb800b22b1c04006608015cd0035b8802408000b50277208020080010d2d8b60803c2a492800220b14d4005a2d6c9000383a304000ea080078d0fbe4c81aa0800b47011d2882fa260af40228080110b0d55e4809a04fda0000208003a13b6d5c802208001c9080051101c8490042080b54b00092480da0801f97133ba080280800821173730803c080040f00490880021e18740040b662a4000608005511172b880080801b41001ee88016d30914005cade4d400583a9f440014080569b0005b48004923f64008a08038e10006608060080123705b1a0803c0e14c802160802e5b00051c802008034ff000f0480ee042420015c01f8d804bc080009708000c136c991003e2d868c0006132e78000a109c44000ecf83d8004204d29c009002a9dc0018076b4400780217e40018,
  0x1c228000408009050144c08038095470001c0806c2b007ae8800e259ffc00241fdb34004617e15800841cf02000bc55a458043e085b3d500002c8126080891b0004a080900800c730016c0801c486e5800360abd8c00624eefd8001c22f1a000bc062b48003408000251c9bc0800c0dd3b8000224d2ec004201c8e000040ad89800e4081e9a90007b0800c248238001801e0d800600800a1f0428e8803c080be090003f080120805cf9001a4c806008003fb00e34c80240802db5003e6480e40813cb50000fc8006080b5ff0006f0805a16d7cc0002084e401000118803414c7f0002419f218000e0808e7500d8d4804c54932400423188700036024ccc005608002330800509016959013c080ee81000d208066083eddd00006c83b4083aa030001a4817c3188b4004808006830cdebc801e088c02f000098800a048b640032,
  0x908bc003008004c113b22c802a0805035000398800c1eda900016080f95f00015c805a0800d79019dd080502b523001da080179f0b782481b410c97403b0080133707e7cc81560800683a16a088052168d7400320833ffb000680802a0802f41001444800a0800a3d23398880061791fc0030098be0f00000c80de08001df0177f0801208009a916023c8050043e74007808011451a739480c006fbbc000a0800251022038801208001c1009a8c80180800bb75f4da4802a0800335004e0080181000013bbfdd080060d962c00324c53e0002e080065300b0f4803e04da280136080dccf006b6481a608001f70107f083a620d71402be08003ad0084a88036080413f0004bc806208017f5014fa88042064e3400280810f3300018c800e08015f70590c8804c0872ceb0000908060080132700459080140cab88003608094a5000274808e080006560fea0802008b82410000208048080010d1282f080120800dfd06b12c8012,
  0x84a368006c080001708001a50ba9f1005a080157d1c4634806208010f30d83e8804c08001f300eac0800e08037d500640c80400804b070076ec803008013693eff1c801e08054b300a7588036080560b000bac813a080dd2300186880fc083fd0d000410807c080056508007730037090018020598002401bcc0001203210c00021a8a08000608000ad01cbc4803a515d480024081b1b5000150809cadd4c800500800eb9007d78814425b730003a12cad4002a07ef78007e080151700173480180819b230000cc801e159840006c08001255eff6880420800425028fd483300cac14005001ef7400186ebfe4010816fc0c00824dcca0018606902400980238dc000439a284000c0801e1302d5dc800e08046e5009b3880a808003e5140a3880fa0811b21000f6c800c080088302b92c800855b1f40012548008000414223000a408021f50011c88064080035902f7008002,
  0x12e8a80046026a6c001e08005e726f46080c80800a8b1ff91080240800b2d418408802201afc40030080279b011acc80840e64fc004233d3f8012c0ea60002f0083965b0000e08010103800012895249000100228300036096a65900000c8036084d45b0001388020033158000a080610f000bf4808c081177f000b2c801608000610800425040321012286345c00240810d270046548036080052f0e9a28804c07d250009c991368003208f2c8f00001c818a08000ef0e63a08158080bc830003b080240801aff0695a8806a0800c07422f4c806008053f5001a0480684a5384003a0804505000cf0806c0805f770031388026b533f401ec32cfbc02c40801cb5008c6c803419215c002a595590000c08017a5002fe88074080dd6f0072b080be08229c100012c80aa125200002808484b50000f08008494e600028164cd0000c08037c9000528800e4420e4003a,
  0x802c23017610806208003291531c4836a0801efd000b8880320427e4015408cb1400247942a4000608021e9037998809608007bbc6ce7c8038080dbaf00071c806c02b7d401e60800f4f021ce880ba020b0c0048080a49b001b34803008013f9004b8c806412a58400180800dc7001314806e08204490009a080820bbadc00080804b0d000bd4804c0262d400245b998c0036080004905c70080240b0f8800600432d800c87910a8035eb646fc00f830c97400223b2de80018080024179dc58802aa9ffec00120804cf1007470804a0ef6cc00461694d000208d0e3000040803feb043cc8800208005c921514c8040081b9650001bc805a57ba9001200800943011d90803c0817cad00217880f20804fbb00298480ea080017b19ea4080720800509006614830a286c9800d438866000060a5a340016080e39f002f5880ae08010731b17c48032,
  0xb4c24001e08001b700f03080061a1174000c0800cbb0023dc8044024ac400900808f1d0129ac817e4339f8006c08051f50026d0801488f628001c0800089060bd0802a080302900138c804e08000f1080047f034261004e080089b06939c801e0f92e800241b9c00000e2240140550086b64b00009c819a0f1f1001082dd400000c08007f718bab880640805b0f009ae0803001adc0000808009ad418390803a09f5b2300000c801e08018fd00420080060c357c000808057ef00050c8042080201b0175a08028080037700c9f0807e080882100531c80bc08334b500034c80100807b5f000e9480360800083052fb0805c1dcb880012d6673c007808003d1031fb48034083484004e200000708000432250c1002a0803173000c2481e8bb962400060838dbb00043080d8c1a5a000640802ce3002a488056080040700b734805808000c108000f105793d014008007db001e7c80102a912c002601db9001c0,
  0x805341009294803030a8e400385bf754000c08006a104dd64801608032f301e3f08012080ddab000b7c80180805fc5009e64803837670c00760cca80004a0207bc00160800a130024c080067770cc0030081228900054c80060802f27085b78801408004cf04526082e2080e3750006dc8012407f6800343f5970006214ddf4005e0800257023010802c08020e3006878800a17e344010e3b1cd80060080023b00e9b880960801633002c34802408513b900030c800c08002810b256c801e08810310000c080d80807dbf00021080de05ee0c00720802011000b70813435754801ec08608b3000070802204c2e4000e255950006c830798030008008211a4658804c0800af1007e608060082d8d70001e0800c080071f84a3f88098080c641000428807e088f74f00008c800c0310640222100000b823780802e25d094000eab51b8000c08002ab11a53080300436300022,
  0x8033a30008b88042080014b0189fc803c0800e75005eec80620800c2f007e588006080074f16b31c8028080152b009a8c8026082890d00061080a808020000be0651e400481e56dc00e6046b58012c08000e502b0d082100800727012bb081ce08006658979ec81aa081e92f0004c0800a2728d4002a080d4b1000168801208132e90021e4805c0800935045b14806c080c1e1001e44800a16d5b000c0045330008a08005090110ac80020cb27800de09c5b0900001c803a080002508003fb1bb1d900084ecc28002e0829f2f000444806c0801cc903e994802a085b0eb00009080245123b8003208029110009ec801c08097b700051c800c080046302cf4c8054d3a574001ebe977000920804555003cdc8016bdd50001dc051008006407ab80002c08bb09d000058806c061850040e0803d190092e4809008117f700043480520801ecb01e810802408001a508006d300d369000808303e90001a8804008029ed005b98802a,
  0x48903c001a080015b029f90802a110e9400105f178c007a3442e8004e04f8640004b5dc1c00420a3ec0005408002f90c12a880240806439001b9080368b9ecc0006741678001408002c5080033500899101f808001b706fd4083340802669100f0881ca08000b508000df018a4d00c0085794700002c803cdc63040006c85fc00028040ef000500803857044ef0803c0801e710050a8804c0800d81017c4080fe252464019c46b8c40030080089f001fbc80060800281009ea08056080368f01543c8016080123731d808800207778c004c0fef4c00501ad1dc009004412c0004080159b062acc8078080048b0897e4801a096c4001da76180402680569ac02660800ed1001eb0805a0811ecd0001fc8028080a40f00d824807e08003a900dbf080360282cc0002565180002a0800943106ec4802e080008909345080680d7c00011e58932c0006,
  0x7dbd4c003001aa24005c075e5400160804c61001ad080563e836c000c0800fb500eb3c80661bab40002a0800db701531c8036080705700038081300800727aa90a081c81eedf000e00800eb9001f30816604707c02c008001150cbbfc814a080085d00887080040856c800180800281005cb88032081ac470001e4808808005d542224480480cdf8c006c3172a4000c08011c505a294803202d82000c008013f906eda080060801387002af48016080667d01a0b8804443a92000640b50080054080243d0b7ff080c053607000e40767e800380800fef390fe8803c080793f00058080480840711000550801608d7b9d000054802623903803a64bcad403984496cc006402f0dc00382a1b4c00182a3bd4008a096f8000102babe0007215b91c0044080010d080016703488d001801d104001c084c57d0000cc807e079d700006,
  0x1a140001e080020902026c8030273ecc00cc0800443005f9c8112080608500046881a401c1a001be080122b0994fc81800800397006df4803c080031d084eec8096300e000016b8f4ac003c14175c00129990d8000c3dde2000967e0b1c00200808a4100980c8064293f04002406f63c0002080057700992080de89c5f400a803a64c003c080315d037d5c80dc08006d90cb0ac802a142c50000808000e308003fb01310100280800469005af0801408001910106a880120800aa9523c9c802a5e7f900004081e089000588816e08000fb09144c80b408013f316623c80500806e03001acc800408492cb0000e4801a0800f290040d8823e08039bb000aec809608001d3011040807202784c003603e6100048080044f51d0e0832a81b664007e36e9d000080800517078800800408006651223b88020080871f0031a8801e0807ba9001484806c0802681056fd4802e08062dd0079c8811a,
  0x811fff000970805e080013d08001a5037fed0008533644004e028bf8000c08004bdc60a7082380800ae70b3b8082e80d58d0015e08008831a249c8016388b180006080060709a7f48032034aa800180800a990e9af8802e02a954000e1b27d0008a08002cf005eb480dc0c6bdc00120614400008132af00036081d43d0005748012083a48900046082a01819a000060801e4d045544802208029a1072f90802a080949f00026480600800d8b05f1cc803c08722e10001a481b6083295700067880380a5358004e0811f63001d1480160251a0001a0803bad002d8c800a10ace80054080002b1e8a9081642032a8000a4f2d7402463ea25801e2d71c14001008000e508001670345e50018080fbc30014ac80268640b8004647cd84030c26454c002425c2e400380800529011c0c8006b98340000c09d5fd90000088016089afc001ad3a0180084,
  0x8003df004704807a0800293017348803c080420500c740808e081bfa1000e7c8044089dd770000a4801c05733c000201a1e0002e08000e5029f34806e2a1bc8009008001b70570388078047cc800ee080016f00fdd480de080020bae3d808030080259d03cd20814a29e2e401f4082e4dd0005b48036080399b00059880360a7554000c0808d79007d3c801e0800e35022448801c082afb50006c0800c0800dd31150f8806e0810da50001548138080184d005aec807008649a90000e4830001bbf4001e080009d084b4080080802ce300271080700aedb000500febd00028b7daa0000c0813e650002b8802c0772f0002a0f80fc01d806852c000208125050001a8805805b78800840800277009cf0808691315c002208115eb000f60801a066e14013c08033b900924c802608028ed00137881420800e5714a9b480ae080085104b018800c08085db00663080300f2c7000200800427356e708030,
  0x8a15a3000018818c085d400090474a200030080094d00534080244a36b8001a196f9c00c408186a3001284800cc23c04005c0298540024284eac009a08952990000308050080034700bc908028498f00001e080b47700752480c8080e1e5000cdc8108ba7b3400486099c4041a0800c2f008f2082e208002570800293006c2d0106020fd0000208110c9000c64801e0801297007e70804c662508001408042b5016c9080040800107401ce8800c0855ccd00015080601edc50000c0395e80042080c6eb0010ec803c0368f4001e0804b0b0016208038098fb0007635436c000208004cd04c0008024080036d02357880280800dfd1dd0a880b40807621014a00806813f2d001fc0801b4700bc8880200806ceb000c9883c0080f6970002c8809608018d100951480040a17b40018080722501413c80440807fed002fe4802208182c90008b8819e0951ded00002481aad2cd080006,
  0x26a264012c114e64017c080021d00dbc4805e46b5a00042080099b02d0b4803e0877dc50000208024080075728d128804c080078d005d0080080800511003b9080780802e6f004400800c0b5e93f000008814e08089db000f0c81c20c60d8000e08004550e81548016049f800008094383f00001080125a42f401720c49c8003c180e700266b92d84008a080442900187080a607d7cc024e025088001808013570030b880a0a98948000c1762200024124698011a08053ab00075c80a2752460000808ce87500007080a048063000080805387005780809608038ff01304c80160801951001638804208054e9025eb480e609e684b00000880900804b43033a7881c81d87680046086a5c10000e48006080011528f6b082f60d53d4001208001e732e88080360eb7a401140548bc00a0081c9f7000294801e080002f2ab43080442a48b800342488800054,
  0x5cf0c001608009eb1923f0801e08012b3024144800c0829b630000cc80080800d3d0019648004080064d0e52b4801a0800bcf30b29080220803d6f01ea74818c08000ef08001150995ad0026817688002a115274003c080c10100044c80f40800ad917c61c81e60806c590028c880120800cb92d65ac8048137874004e0805411000df8800e18c71c00100fcad4016408043bd0006bc819e080033b044c1881620802b550016f4803054a39401f80d4114005eb6da380018174a68000c0800cb3001500801a08000ad8843d480a803482c004008010f10157ec807e080003b813000c0c0ada480006e07c84400226bf9a0000608009a9001824824e085a48005e0804efb00081c80620800a750033f8806408004d50dc830817003b65000546d1c48000a0f0234001e080010d07e5e880a808002a105f868800628bd5c0024083c1eb00005480bc81853c00280800b8901158c8120,
  0x63e198003c0803cc7000790801008005db00c750801a08001010375dc80040800f47005a2481320800a81001ef080e00e9c9000100800e87002670804a08a030d00004c8076069810051e08043b50077d480162ce158006cc7035000260809a1300017c806608009490d84d880124d7844003646cbf8009c11b390001e0800edb0c36f480960801a3f000898800a0817a1f0000b480120853611000090801e17f58c001801c5cc0366080ccd10012a88012080013d00d854804408084410049cc80060800d4f139d60804c08011a1012c78800208f8e4f00002c805a286430004e08018e526bdbc80180800f4300e284807c08001070b2f7480980a1c7cd0000148040080092f5385b48180080b08d00017482f00800043080010d800535000c4948e400de968bb8007808003c71d5fe880040800c25703170808c080276d00899881d221ef64001e9814c800247d8890006808012fd001120815ab9fba40008,
  0xde4fc00ac384774010a080723b017048805e01d19c00c25a16d800ca438654001e081fe530000788032080032b102c64808aa24be00070057a8000da01d5b400d80803c0d002f848102066068008a6a507c01c208020ef0020808142562284003e08002f5d25180805e01d27400c28fc24000064ff88c001098def400060806cfd02131880c00d9ab8001a69ca9c002808168dd00093c800208001bb080020b017c01008e080013d00bea4802a08002ab07cc508072080142102cdb480247954bc01520802a8902084081d408006d35bdb788034180001f25bab080f20855a5300002c852659b980003808011fb0168d0803408000a701e61880189f7a88001e03840c00124e7b780008026f98004e0bee640016080001308001b70c6841000e0800125080038f042b9d003c0fc7340022080042501e8b880a406a7e0011e4141a4015e,
  0x80826f0074c0801e0800ad9103bbc8024ddc1f401440793fc02ca0eaaa0001c080023b0a1ce88066080006508000ad02ef4500080801c2b000c44812c08148e700346c80480802a970017ec806a081f471001110800208097f700017c801608004e102c5e0802009b420001e13b6c4037008001190100448036a786c8001edb209400020891abf00002880a20bd4e40088aee04c00200807d9f0006a4801c05df6c0024044a24000e5815e8000c775510000a1d199c02a065fba400f20801669108ec880280301c800f80213f80012b48494000a0b496000125af60c0014138cdc02b608006bb20ec388206083a26500008c808e0432c0007e08270370001148146049888004e06a7bc00420800b930ae908802a09e624000a081f8ad0011d0805c1b1b68000a01b99c003c08008830aae44803c0801e6d034fd48050,
  0xaeaadf00000880160803bb90005348006080008b08001b1050a010030080240501f9208024862f98013408002d703d4b086061de22c001805c254001e0800151607558803408002dd08f250803c086cc430001688032080021d5be5b480400801c4b0ccc3c80ae03b5c8001e080319f004e6c807408036c006a080350907c1a08008090b0070000108054080014b011d98800a080c39500150c801a080035500b1a0802e07fbcc001808000530476dc801e0801d35018888800c08000c7079680810e080052909101480fe03980801c602aedc005c0817b6700097482440801a9301e03c802a08062a5000978816e08118bb00135c81aa08009590087a8812c089640002c02ce28001e04bfa4000c082b89700008c803a01aca000240426d8002c46e8000006080e5a50003ec801c080c2e3000c54806e0ea520002401f858006603c53c000a080035500f5288068c8fe480042056a7c0012,
  0x84736b000070804801e580002408423710002f8800ac386c400364c49b8007e080052f16b354803208134470000c880ca080127903c87c8098080016fb7c6dc80c40801a11144d4481ee190f9000240e5358000a0801a8905337c8020098424300001c802e05efc800021336fc001206ef90001008000df08001c90284d1001210000250800097146dcd004271902800aa080004910d03c82fa3d360002b609c3fc001a0800493c364a080785c8a50001206b3e400660800223014c8080340806bdb000408802408005810062d0802a05cea4005a027b28001417cd2000361aa3a400280800a6107c5fc8006080064d2efc98806e237bd4016693e370004a080e933000b448066060e900036034f0c0016228dc8001e080ede500021c802a08008a5002f28800c08039fb007110800e36baa4001804b19c00420c3940013008504d90000608014,
  0x8660590000e081ce0803145008014804c08775f30000b480260807efb000ce0809cac5c58022edd7a1c00a2080006108000d302e22900040801d7b001f808020080092f049840802a0942ac0016bb344000540f3ca800900808f4b001c68802a54c78c009c080025f0187a4801812269400a8c67fbc00424abbd80006070b6c0026ad2b100016b16f24000e08041210014a8802a0804253035944805a9e854000780803eff01121083641dd70802ac0807b2b0026d08050,
]

theorem S0 : RSFrame.seg 52999766000000 52999766996852 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510104404414104501055514110451514550510554514101555144455554410514510514544514550114414115514514414515554515115514554444514414514145155500515414554514514454554545154515515554415510415554514514515504104554515511515454514554514515554510414514514555555554515515555555510555555554555555555555554555554555555555515555515414555555555555555515555555555515555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999765991808 0x0 D0 7623 = true := by decide +kernel

theorem F : RSFrame.finOK 52999766000000 52999767000000 52999766996852 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510104404414104501055514110451514550510554514101555144455554410514510514544514550114414115514514414515554515115514554444514414514145155500515414554514514454554545154515515554415510415554514514515504104554515511515454514554514515554510414514514555555554515515555555510555555554555555555555554555554555555555515555515414555555555555555515555555555515555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999766 * 1000000 ≤ n → n < 52999767 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999766000000 52999765991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999766 <= b) (hhi : b < 52999767) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999766 52999767 RSData.cov b hb hlo hhi
