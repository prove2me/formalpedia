-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065372
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:05.162597+00:00
-- url     : https://prove2.me/submissions/76121ca9-7395-4c5a-9bb0-23ad83181b3f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065372. Every even n in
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
  0x2ae9f000180802479000d008004080080507e768802008000950827f8805a08011ef3d8ca480b4080da7b0071fc800c6e95f4003a026610000c0882e1700004880620801ff30007e4803403db2400e40804d9b00378c80480801bd9002c94809608022250a5d3880061f57bc000e01d660003c080962f002d8880122e866400120742a0004c0800745020a48800801fe980042080329904ace4802a080016f176560809a0857cd10002f480422fe33800140802ee700050085a4a13028022a0cf614002208028bd011520803808002dd04237080240807c69005158801c029d300048386820009611b4dc00069519d8000e29396c006a08028070054d88014082f2df000410800c0800c31008ca880660e52bc005e080003b080004928b9310048a0212000c008067bd00036080020802ba900716c800692bfd000340809a130011e88012080881900a44c80620a2ec01624,
  0x38ae4400600c1e667000004828608003377f1fb88092023924008432081c01000800761005e2c80426c061800c80812ec50002d8810e7e0c1c0060580f0c027608015910068b0801c282e58002a08002e78a9ef4803c5437ec0188080013d018f94801208040610027888034352dd0003c080006d0819a8801203dd4c004839e2ec00020800f43001840806c0802a4f00a05880640801c27000f60823c08023dd0a26f881b653552c01d80803a5100eb44800e3c86f0000c080058f0078c8803a0807a5700078c804208003b912cea080060809cd7002cc48048080d3c90005048014081c23b00013c807076ccd40090180000b67590c80aa083ea800040252c0008a080e98f002b5c814a0f66a800200b3ef2700000880600805fc5007118803c020aa0007ea14acc00880800db747d27c81440800f172aa77c822e0801fb501e6f0814c08007bba7dcb882da05a234001a,
  0x29221c00b28f7e10040a08ca2c00d808038650067fc821a01ba38001408064010007f080405b557000240808717007db88054100006b844c80802acb511c0036080a6d5001d4080140ca3b8010e6d8cf40070b7e904004804d3040024080c77500017480720fa260003c0ed258002608451ed000064801605877000b608003290105448042080110503ac00801205282c00040804c0d000b948066080b2a90005e880361a4954009254fd2801cc083ca0002c08000a3545bd8805e0800f471116e4801e0801ef70118b0822408004935ebc0881d8030858023c0802b3d003c208030083e5b50002c08030082be650000a0801c08029690073388024080022d0082e0801eb62b0c00128ab580001208004bd5efefc80500ad62400643d881c00540bdfcc008ad6f5780012080038b080048100819d000e0a58d80054029dd00036,
  0x803ae1015d08803c08002c50a9d10803808010210a85c0801608004c1003f3c80d408003130c386c80400800e170086dc80481d40fc0026080ac0900035082d6080365300232481300805a29001524803c0803fcd004d64803208006650096e8802408002650096e0801c08016132c8d88808a19c92c021c08c515b00003c813408021d7000a54807c08031a900054c803c8ed57400440842f9d0005148016080020b03e1f08030082230008030b63000de080061f0369ac80300515d400222a987000245f7708005c080152b01171080282484c0004a08003a9080049300c73500f63091c0012c09ec780082080da1d005ba480e64cffb800040856500054080050b098ef8805c080110b132a90802a18ebf400580803c01000474800c080066500735c80501debbc01b60801d9903bdf88028336288000c0800481324720800c159c4800120908941000054806e080091d00c488807e0ea10400cc,
  0x800a638da29c8036086d60d0000908038080099b1caa80800c08031ed0006b880163d32e4018808096a9000a1c82440278ac00420a3b6000720633cc0026196910004c6c1f08017431f470019e0825601000e34806e080142109e84880a608014e3010b6c8188041044000c631054001008001254a90ac802a08008050052b0802091655000180804c67000700802a08001a3040d6c8034084237f0001148020169aec00720800935001ba0801e08062fb0067f48042080056508eca0806008000ef0df2a0802a428f8c00100800c89016014820a081d64d000d9881e802c908003c0802881001690802808002330b0e808032080016f0f8744800c080789500ac6c80402450dc00620520400172080044359f604805a0803b9b007ed880a2086e3ab00002480d2745140002c08000fb252748803c24e750002808017b308fe20820c08018f5089fc8803408005cb15bbe08038038db00004,
  0x8001d3016ecc8018080305b00d25480620800089080026505ce31001e086efed0001c4825608001b7014a78809e08006830095fc80184cfeac0070080019101da84805608024a10eed9080b807fc8000c80a53100040077d9000680803eb901832080164a35740012080314b01af70815c08013370570a8819a0802d49006964800c08047dd03086c8064080113900b31c80c008016d910a04c801808009430028bc804a080641500c140800c08003e5004868803c081bda3000bf0807c0928281000018806608005291bfabc84327beb680024026340000e0800c0701c5ec80949ba18c001a08c07ff00006880400801acf0aed6880785a8208001ed0a694005a0800257080063d006e89003208004eb38783c800675ca48002a08fd7c025208003fb1e7000805e08007cd002afc80380805a9500086c80540a592c005a1a5af800c008b099900002880940853e9d0000308084039cd8014c053410006013b350000a,
  0xaba84000a11e7b800240803d9d014fa080480867e4d0000308066080023b4a10848150080043f6af02c808008a55bf000044808e08001330193988002080cbc3000344810c08470e30000b4816ac6230800fa080030502d57c808422e42c003c67d10c0050080eea300019c81a40ced3400d60800e7100d230800224fa7c00780803be103fafc808a6baae8001608000c5045204801408001cf0314d480283393840008058694002a0d6d80003445568800ba080858700150c819a080c325000310843c080035f21358880084b101800640806a6700186080320800fef32986c80460809bbd004bf0802a08002a130a3d4801e080029302892080080800ed10432b080181a81200024080015d05e948801293d28c000ca27024004008263a100053480060800059036c90800208052e500f4ac802e0803ca700171080720828c3700050482060800011d3400080eea9bccc01a0080029500e06c8010,
  0x23b34016e1ef0c8002808003f5006a68801808006f101e108801208028db036ce4800c01d8740008107ef40012080b08d00129880580806cc70045a88054058cb000e608393650000ac804608024f507d088801e080013706504c800c080d7fb0081fc80620818017001ba080a209832c0130080c8a1000f6c80205c2b14000c0802a13009bec80423f0ce000e202a984006c0800e27020b74800803460c007c277a34000e05eea0000a0810e2b0022bc802408011a500876c80600800101018984806c01b0cc0084754be400f20800355007040814a055c0401ba0800f0d004b1881d0107fd800227accc4005c160e4400120612f8003a0800d870e748c804e08000df0de6d8805a0806e8100023480680c111d900000480a2cf32e001e407fd8800b6067cdc0012081480f000148801e053e640034775434015c4fe84c0038,
  0xc5e280030080007f973ad880040801ca30076e08054b772180054031530000c8b7fe8004208002e304016480c0080f5b700026480f208008ad008ff083520802a1d09f30c803c0800755690a2c815209daad9000010802e2ac174003e032f78000408003f1003e70807807ba80000808030b9000a30804204c3dc0090176b1c00b2080824300034880de33c92400384c2a0401240521340008080276b00176c80340bc5d40026035e9000d608016d3007bb4821e53ef18002408024cd00280083040800d55003108805c080011908002c50509c100060db9d400700823f35000e0480140c9421b000004805a036658003a0830cf100029480962bd478003247a4b40082080000bbe5690801810d1c000f815899000a60c4ca4001878479400206d9484009402508c00b00900bc003c081781900122c804c033d4404c4,
  0x802581000a3c8202080222b0034b082ea99af0c0036203650004ea13fbc0084081bbc003a04c3080026080067900733c817e2e371000300377d00012779154003608004b110878080627c153c005a09118ad0000288030082a28100041880a008006b900fa3880ae271cd401980801b6b004704802008026dd0a1b24800c08006cd8a4ccc80180274c4000608000fb08001e7026859005401a7e000284ec3f0000208029d500292c804e080b80f005e70801e01f274003c5195e40216ab6110031e0814e2d000104801609066e5000018805a7d10b4005c0800bfb002cd48006080015b6b5d50802208039a101277480f00800925003e7c808a0800989210b28802095b7d8009639ba8c000a2f96b80108641ad8000c080064d15a7708096080c6b9005d0c822a08016450021508006080157f1a665c8046375ca800088f6788007c079b900014,
  0x800d21063084804895d68400660860871000030818215ddb403ae080040913b7308034039f4800265a76fc006405841c00081cab84000a59d9f00024042708003c95cb50003005ffd0003c08240e900031880300b83f8000e082bec500005c800a0800a814b1c38807247658c000c08003970206348158348c4c0078d7ef5401f88085dc038a0801d3f0055a881024e521c0052945d2000300b36400024081f9510000a8804817bb78003608eed05000054803008002f900d6a4806c0806b590005dc8008080d94500013c80542c82a402460af180009a08008830076bc8042081f5af0001f8801808000a701c2a8802c080a49b0002c0804608004fd010164803e08000df080011b07364900880ffbb800960369fc002608015d7004e10804008001b1018090808008002e3049610801c0365280020020cd80040081e62b0000a88092,
  0x34e2dc0354080032917585480d4080aa170004ac8156080049d0ed998820203167400540593ac001a0801591008668803c08092990001f080160809007002cc4800e02b6a80006100018502272c801ebc56600072088f9a700007c80540b6384002e8c39e8001208001fd04f8cc80268651c80004080963b000540801e29cff400360800259009b8880b608000fb4ca32480040800fa10080dc80b008006bb002bfc81a80a5912d00000c848e0807ef1003fe8805a027b3c0012080024b84fe80801008003df03fae0800808039cd0011908102c187fc001c080026b6a7ab48084202fec000e08008cb525610800a09465df00000c803808005db0139ac80160800025080007147f6410056080755f0002cc801608360d900007880782c1078003202fecc00040853d25000324801a080129700e49881b0080045d5ea2e880d8080cc4d00668880b40801c090392e080a208009d90075bc800408001df0b54f48012194e500042,
  0xa7c9004143deb7800227dd774000208003b90455808028080394d00f2708090387210009c08008290188888006080f01f00021c8020080002f08004550f7355002e13e2d000060803e0500a05c80182fb254001a08009fd1d96c0801808001850576b0800ace91b4007a080014b0800151018c690052980f7c00b422faf40026082d553000370807c058c68005008003cb08005270084b900ee08001b708002f5017845008c2ebd54002808018e500093c809c08011d706c414800c068d6c002608002958436f8800c080059902242080580873309000030837e08006df0345b481b0131a840012032850033c0ee4580030352788006808082cf003118800c08008a514a9d080a0080462504c9b0800808000672dd4e0803050e1000028080a907003390804408a03800720818a9100271c807e080094d048fb8800a032634001a498800006004c7c0001208004eb15277c800c57a09401c0,
  0xcaa96000b81700d0004444abd800ee0e15c400540800335008394809608016e10e368882780815df7000248809025e9e8003608003370c527c802a182228001008002a50e66b880180802ce3009f18801a080b1d30001f4800408076b700063c80060800989bff4f0807a080006d02b8ec801008007cf016fa48002080ddf5000d48808201f194003e143a6800242c2150004c080146b001a888078080ae8b004578801208219130010bc8516081f90d0000a8802602bb1c00240800a7f053f54801608004c700b1a880aa54c8ec003c32d5d400ee0801f9900b7908032080b2c3002af4800c1c99cc02a6871e98001608023a70014648032091632300002880460801349000fb480980801051180cbc803a74e2a800183b7708002c084326d000220803c0ac29800280800751106db8801808000431b6e88804209e663b00000c800e080fcc50040488030085992900002880b40800b990578008108,
  0xbc1d800f801da28027c1bafa0021a0800bb7447144811608006110b0e00804642c174008a08007d31f33e0802a080011501ac34800e27b1d0002208063e901938c802a08000ad3fef58800e0801d8700096480180208e400048284d40012080074f06c2a0806c08032590035588050153f68007e081ef3d0000748028080058f151b3c80960809a7f009ff081a0031b5000be09abb4005401a4fc009012d2b4007a08281c30007a8803602a79400a80806a6700157480940800a57185ed4823c0804bbf00bec4822cc1815c00f2037960003a07a3c40032080022330b878804208cd43500007c803a0807c1b012bd0801a03b3fc005e1547a0003e08010fd00b83c802e7951f8000c0408f0006e1174cc000c0d0a2c009c24609403d808d9bc005808022bd006114801208000e308002090f258100483ec430002408001610800257016c690104,
  0xbb68dc0214080094f0017ac805c08098cf008e3480780800db7037bbc802e3afec000b00800e1701c5a0810e08092e700027480be0382080074080006505dca080120814ce7000d24800a08013af051948800604673400360d0590002c080118d020458806a12f74400660405d801f205a7740068080cf1900029c84260802291007f288012080a1ad00163c801208042230235f0803a08b554002430b1fc001208000e90cabf080620800409ab7f0c81420800ae5277a5881467048f4000620d53000a6080230300092480540815f2b00066c802407ec0c002005c36c00b20800b6583fc70801e46a7e400f2086c71b0001d0808430f4280004080a7930017a0806808007454cc9708046080403f0131ac806c080009d01bf6c800e0801c8b002230801208009ef03e974804cb8d9c401e01d049c0086070408011408087850008e0803408001750560b8802c16a0e0004c,
  0x4a698002e080187d21e13c80501c96240082166cf80212be3a3c03ee0803c1104c24880840359400006248ae4017601dc78002a08002771261c48040083cd270002f4803e13dff8002a0803b2d002ffc802412feec0082027648005c08064a30019a0801e0800a1300871480460805c7d000348802a34545c001401a50c0016080066521fc90800e08818c002808862c006e195368008408005d10347608070304500000c08296d10000a88018080045d41b668807a080a72d002fe4809a08015cd15f21080082fba80000a0965c40026279ca000781e41f0007206ec840114080353b04586c802801a964011a3699600296a540e4007e14264800540800b7b4dccb0801c802248002464593000aa4a9404002a08018710684e881f20800737010a6c80700800f530027248036080259700ba488086,
  0x83fa690000ac80640879c5b000024808c82a1ac024408000970aad54805a0523b0002605aa4c0084c908cc002490491c009a080086900a440803610e9fc000208000e5c884308084bd06b8017a081186d00440c823e0800067080008b022ab90116080097700505c8010080163d0013a4802c080460902a86c801c06a554000c03d14c001e080100f01d298800203a004014401b11c00ca0812b800d40800cb5015a60800631bbbc002208003350e7e1080025c5d54007c080079d081f84801ecf4968001e2aef340036178bf00056081be650008a4831c080141b00240c815e08130e1003df0807e42827c0036080198101be3880220800239054bc480c20800503011fe0802e08008dd31c44c802a02a7b000c608027b900390c80a40a2cbc0028080048b0212948026046640019c080147501300880b4080017508002dd00d4a1008008025e108fde0803c3e25880030,
  0x80f7b10004d8804008005db091518826a08008c304f1ac8276b52eb800020ea5d4001008008156a3bb480620801d7100331080420bc63c00b802310c0002130bc800d02e1a78002467869000600810421001590805c0903e8006c0204400018080160f005ad0808820000053dc380800e019bac0030080732100ada4804e447cf8001208002f5007f3c802a0800df3001450801808032ed050e4080040800a8b00baa88014080029500ca70804808002c501bd00801c0802a1d0008b8802a0800e59007224800e080e56d001868803661bf140262080374f00229880d20801069004d0480380bf6341000004800a046b0004f2c7d904004e35d780001a02b84400181034ec00061faad00018061360000a2ca9cc002c08001a50d94ec80580806d4f0006cc8018180000b080006144c0f5000e0803ba700a918800c08006d911daa080400ef9a000447a05180156,
  0x802c2305ba90800c505a98000c080430f0005e080e204392c00448bc214004008001077b52bc800604c27801ec76c41000500801c99080cf082506e6370021008187d9000c30804e08018c1005acc800608bae1b0000488078246708003808003d104c4c88018b80c580018376c280024097c57b000020803a63ef1c003e083d037000170807e08024df028d5c815c080071f0044bc8114044c2c009a026ee0023013da40001628e81c00bc26d14c0036080e66f001750801008114df000510800c080763d000e8880b667def40196082604b0004e08050080085102824080180a35d001c208002950800517008c850010080031308cf348018080be150043d4803c0405fc0012046e60001e080097709cb9480620803623000920804002c220001ec41d84001a08037f702ad908034db8d78003c0ff87000c6080101f050e1482840835a970003bc8012,
  0x429460001e5deb84007c0819bbf00090c809013fc74002c083e7e9000074816e23d80800fcbffae000280801a7d031fb0803c080015b080026b0166990036080836500057c802c0b7dfbf000004800408007ed001d7c80740807aa50002848010555714007e08020ed018df8806e07cdbc026e60beb0004e028e9c001208003f57b16b0802c0800ffb0017a880c00489e8029a0b79bc009a0800b5d00c27080a83c58800024080dcb70004c8800e080016108005bf01b08d00100719f400de09e340000c080253d0210d8800c080e73d000150805608008db01facc80fc03e9e4003a080edfb001608806c080035f0ab1e0803801d570001808000f10cc280806a080194922788c82fc06ab4c001ed6d5e8001e63550c007c01ec840026080025f063448808208000c70ff6cc804a1eaa60000a0800cb900231c800608056390003c080620800133080017b126125004279db1802f4,
  0x5e01800040382b0000c5766d80030080011900ed78801a1d724400422fbfc0005808004a3055fb08002096f255000014805a08003d708006d3003d190028082848005a08004c10061bc80320801ef70095b080129fd204001008016970035c4801205bde800b008002390204e880220d1ba4001405a9bc00120802a250087c8803a08027e301677c800e055c18006a08007130eb55480481327d401b20801b0506a3408244045e5800d866edd800128330ac007a1026b00070023fd0000cbdfd9800180b4c4800200dcac8002a0802eeb00064c8100045f3c01d00804f4020e08021950012d8806808001f7d9356880163128ac004a08036350415d8800a059634001415589400180800239012104805a4d05d800945c1de00090080016f080018d03e401003c0800ffd00f0488008080115f00e0a88034088a700038,
  0x800bc30076e0806e081731700031c805408006a3010574800a130ae80078081ba3d0003d88030080032b40d9b8805c01af0001aa08006b901e9d4802a159fc8001e08005a706c73c8030080b6ef00861480d608004250189f0801e092f34002a08018fd1c6080808008134510018808010082a3c7000060801e08013c3170fc4801805d2040080080112d002b8481a208001eb12bfd0854c0ccac8000808360190005a88066080cb350002548024080d6e10001f480220807c490072f080aa08008a50330d4801208018e5002938803a0801da5110544805a08001af008f70801408010910bafb8803a052be4001e65d8b80092080017b00b3cc804e081045d0014a8802a08075fb0045dc803608002e30fbf788052080e1c10003fc80e4080667300069c800e18d450005a28a7dc001601b870003808000f10aee20809615bc9c00049b43fc00060804109005460801455a48803003129e800101517e805f0,
  0x20744012c9fd7140040082494f000f0c809075021c00300800a9f01476c81ee0801ec701ef88827c0800f0d00f91080840801349072d78800a0804e9b005cdc801a054bc0007c08069bb0007c88020080be8b002338805841c718000608017f3063d2c8014082635f0005ec8066074158010e09ab64005803450c034e0828c6d00027080180809b1d00f840800208002b32272ac804008005570145ec80320e9158001203348400460800d01002208801e08053db0065dc8008080043f08005d1003fad000a23bd8800120216b4003208044c90055c0802e036f5400b00800a3901381c8226082b82f00025880dad6da8c006608112eb0001188058080972500067880a489f140000c2acd480046933d74026c224f9c026208004930094808008080317300355080107584f0003802a22000f402bb78008408002813ab510806c3299b8001e0800377006abc801e,
  0x6f32c005e836ad800120800cbb046b54800e08003a900626880580342a800060801f1b015e4c803c08024fb002cac804a178750001602e494001a76471000720ab704009a019f6800420800b3f03dc448026a71ab8002402ede000fa08230d5000204807208004555e2768805a01cf1400500d739c002e08004cf0c26e88126080109d0042fc80200880fc90000348286080003b0459c0811a081e3a900024c806e01a53002b20878fd300005c80b42ccdd4008a0800a1f01ecd0801e0800337435ecc803ca2aa6c003a08bfb9700004880d20801cb7003bdc804a0800b511af6b08076aee8a4000c580f2c006610000531aac60803208105f100011c80f609259000281455000018038070001208004434ad3fc803e08069f700199080040800617418128803c036ed0005a2540940056083703f00029080fa08004b1013d7c801e080076d15bd608032,
  0x31644002c0804c550176fc800a08005a702c7608012083ecef00003c805c080170f00ff7c802e2e03680020671f380046080002f08001bb0dde1500c2080041b006b18801e0800a570019248012080cfb500170880240c23b0001008000e50bdd50800e08001b700e1ac8070080227500099c81b80802c930193fc811a13a270000a08006f1c48f6c823079ab64041208050b7002b0881340808f9900049080247f8e080064083a9b10000608002080020b080023901131500fa08049e700a848800e0b6b4c0010080034711e98c80020800eb10061b88024052ca0004008001cf00c960802408000b51606c8810e0803a6300d86c80020807d1b0005c8801c0868c3f0000c080141b8b58003c2976a0000c096458d000028803a0800fbb0092ac804a38570000fa0807c8b0020c481520b5018042408000e508000e90947a10242154f94003614cfb0000c080032b047f4880120327dc000a3ddca000500803d970005c08006,
  0x2f21d8001c3fe2b0001e0800b232eb42c800e09eec1b000008805a0eb59400ee08015cd000a98804e080033724a734803e080059568831080340801b7f025d5880321789240022080065b0dd6a080840801faf01ab088044080112d009e90807202b24c00fa0803dc100046881ca0f422c02460805419003f3882280a0b055000008806008000ad048ff8800c080024b00637080b2080ca55000dd4800e08f1e5900001080360802479002fd480886a6bb400140800449004b1c800408032b30139a4802c080d6030001fc801c0804783000474800c080124101b5c4801e3133e00092080015d04a534c084080075100233c80700800d030068f48048785094004205d840002a036684000c092ef8d0000248072080f779000e7080420800c91016e9c80180803bb900075c800c0800cb954027c80fc07194c038a080015b080033704363900380815ae1000658814e129ad4017c0800dc9002d2c80180393a4001028368c003c,
  0x80055d262b54806e08013d504d8a0811808001bb957090806e080028100cf4480ae1bdaa8010044b30800200cdfe8001c0800047080006b56bf81000e09a48e700001c807c082b5b500015c81d6411dc002140804be501597881f4080156523b6d08004b4712800120873b0500009c80260800d0100ae88803408025190165f0805c08002939cfb788004283350001839b2200008080179f000eb08018080b9cb00ac6080ae0817aeb000d9c8060080030507b1dc801e08771710001488078080191b000968804c080599f006cc0801202c5440174a6be04006e08004070068d880283b75b8004808011ef004c98801a0801e6d00755c807c46d4cc00067fdf4000a404c318000c3093e005400800f6b2c7ca080240800139080036d012bc900041174b000247a503800860895f40016080457f0004b08098080157d1369a0801c080013d1180c8806c715a10007e0802fa5000e1c828e0805b1f0079088068,
  0xdeff0001a0800be90216ec8018606cd401da08041bd0072f882a408013570588308006083e6a500021c803e081d857000248801c08046cf001ef0802a0800685022b6c805c08132e9001a74807c0a80cf100000c804202ea28003618716400660800061080022d0a7fd101ec08c4a800320a9034001c0803217012e1c801408014bd000e248028080150b0deb34802c08024c501252c803a080217300a5d8805a01f95c01b68fee18008649360400727da1a8003c08433f9000110803c8cd7d8000c08231d7000140801e08002c50086248070083cc13000684805a080060701b39080ec0866a801181cb64800f00801e7101d4a882963844c4009408009776b220c800e081169f0019d8803a4a6d8400080f90ac007c02e2b400320286e8007634ec0c0002027e08003c08004550ad1708042c0f1040132081b9c50000988076080229f0009fc808c0814ffb001e5c8094,
  0x80d08500372c80320cb0080112862224005a0801a17000de085f40802bcd001218804208687bf000024800c3d7afc006802a11c001c08037df00354c808c080085f0079dc80ee08064f90005a080cc5d01f8001e2ebf9c000e159350007e080fb7d0014d4806008001af009ed4807004044c0026080029500cc88803a08003e502e674804a06e840006a082ddd5000594800e084d7890000708030080038f0041f0808403c538000c1af3f0001208002770121f4809c0832b1b00038c83c02ec40c00ca125ca0000c08003d106fd988080b7b588000408005510c9fc0842e080e70d0002b4801c0800d81002e5c80120a8048002a67473c00240801307008bd480020803a2b0134488028080114705f02880ea02421c004e087f33d0000a8808c8154b000580802fb30005a0804e0aa7cc008602fd38000a080b17f003024804e08024d707e108808c080312d014ff08040,
  0x80206915fe8880182a7ff8000208009770096bc806a080384b018e7080080801b7f02b3c0802a0801bd9026fd485ac04ed6c012c71204c01d408854510000dc819e09e8ef9000008800402aed000148a2a880010082112500109880420bcc64003609f28fb000018808602376400240803871037e94800407188c0006080228501e5d08018073080000c0800d1f009768803620ffdc0012056118001408370d50003d0800c25b9880004080033d0084908036909dbc00e406f8c4005c0800b6500214c803408049450052a484f4b066a401b404d67c00720ad0880030080185501df88804a87d774001c0801e0706ac8c804808008db0022d4808c02959400122c689000880800e094a76008188080143b067d90800c021518001208200290008fc803608004550163a8805e08e2fc000608010c101cf80802c0800a610ca118804008008bd0c01388066,
  0x8670d30002148052043758003208085a5006e5482e20819661000560835a0689d400b413c4140016aef168001e43e084000c034a04000631c24800020b6f9c000a080040708a420805003d4c0000c080204d02d238805e479b4400960801b9d150840800e0801279331604803408053ff02946c80060800a61ac62f0802a0802aeb00f2c48096080bfe3003870800c08010210321a8806808006f1034748804c20b230000614dd2c0018102abc00ba0800119054d80805c0dd5e8036c0806dcd0002b08016d8237c00661b95580050082457b0006f882880337e8035208038c902010c8054080017508001eb044d2500360450f000200a5910000408008f9004cf8804ecdd9c4003e03e0f00018220400000a0e088c002a1b2ad8002c032440004602cc64001483ee5c00402964fc003699b5e00024,
  0x800bf511f970802401e43800023e341c005229baa0006808002ef2df1f080d804aae000040208380054830670008a0680c400d405ef7c0012388970000401f0c8006868c408000a119934002a0820b9f000a5080784e6060021008cb80006e50b60c002808a8dc300009c80200801c19007864802a04714000b40817b0f000d8880160829c7b000534822a021058007c5ad9e002600326e000180253900058080927100f2408002083629900020c80040801ebb0222e4801e0804e79002c58806e083663b00023c8036080444b02ec90801052a4f0002a0800905024f54800e08005cf05c92080c6256cfc00b4034a0c0034117b940230080032901ae848190031bcc0030080006102721c807e08005d10a9a28801408013810460c0804608007ed003dec807208002d703c5d0800c0802f4105b9f8801a0810a2d000c44800c,
  0x8016f9000b64803e0800907049a20821c080130d0a74b8828808008f90027e881a808007b5004cc88012081c93d0000b4808a08000ef0126f080ce097e5c00a808006234c85cc81320cc700001808016190c92308028065880004e0927d4700003c809008417af0002dc8026080672700023880940802b55016cb080180802011003ba0801e080468b00036c802c081234d0023bc80340554c40078082c0a70006cc80205c712400e20805b9700a3b0801e07be04011408001cd080020901b02501bc0801b2301d214805608006cd043898803c31d93001080801a3f1b4760807e3b767c034e080a5c50002a881420499ec002016fbbc004c022e0c00de0801d53000930801a080413b000d54804608001c10188108002603254000c109fc4001606f6d800440801ad7117e60800a08100ab00116480120825469001158802c2f177003d001a31000d454266801367795ec00240800a810061748042,
  0x8007e11c72bc80c631e438018608006230030e48048080ae13000a1480800a0b64000a08005fb04b6d8801a2f624c0024081047b000bcc801801ccf4000a0802b7b0018a8801e0800c770a5504803c08055b700132c805a7651500062361364018c05689405fa0805c4d00202080107185c0000e08044f9009694800c08b372b000014802208008ef05bc68800608087170005dc8072d3513800240d7eb000cc08061b50020e88024023af0000c08001eb0a59788006080215b09837c8042082ede10000a8800608107150007bc800e0801c3d0e8ca0800a08006835c3544807e6395700078080085f008ca08054371958001e1720d40024081b9d7000f3c80180801813026eec804249458000980e9510002e080065b0172748018080016702202c8008d2ee840078915dfc001e01d998000429e980001a08000c5080025f02f0bd001c175d1c001e85e858001e,
  0x7f9060002e276d7400721c78e0001e08000ef01bfcc801e080031335c56880060800455028a348092884978009c0800ce328c58080dc080384101bbe881f4088263d0000a0807223bab40054080052700855480220802b4b0016b0805c0802c2f0922a88028080b3a5008f58808006d40800420800a13025da480a2080033711f6c082c45d084800fa080475d00a20c810a0f599000720d8404001e0814fab0019d0802203e3f40006080015d025740808408001f731e4f8802c08057af000520801c08000254e6c78803202f2cc001c080002f6ee3bc801e08018eb036ab0808a8f3c4c00c81376fc0006ccc320009a080435700e784803e056810020808002930394e08096aa283c001e0800089080008b51b8c900620807a930005fc8054080107900271c84bc08030370529348012080c437000d90801c037fc8000c08027c500756080440482d80048084c08002e0805a770005c4800c,
  0x8003fb0800755005979033a01cefc003804cdec005408029d7058cac8004081bc9b00035480020855c4f000050800a0c303c001e104820002a1ce72c002a041c8800060800c1102d0b48054a7eddc00546e0c34001405015c000a0800c83059ee0802c0801faf000ab8805a0809c9d006e4480460807669000be8810408024f50040c08292080429d000b7c800c080040708193c8020880aec0024080106917f3a4809408002090800259045cfd01820800853001ed0840205ee34001e1afdb000280801a4d070bc0804808096cb00039080321b1d6c00785e2724002a0802c93016ec88004080036d409680803c0811525000498800663e5ec00d2080109302a8b8804e080011508003c703947500022ddaa800820801a1700257480365f1d08001e01a2a4000608002cf1857008090080044900c4208032080c0050001ac81367285b001aa30000036df95480b4080b7a900801c80ba0812c1d0001e08020,
  0x81eeef00124480b208a650500006081b80635f0002e0804e8500d7ac801808005950a427480480801079002ed48038080d20d001f7c801c0825b0100008480020800425028028801c025650002a08001f7080028100812500661ed830007a5f953c00240b345c001e40a8a8003c2aefe0004605f67c038c08020290ae17c80e20a88e8020404e1b0000c0801d89002fb88002081eb7d00023c805a080035f1704a080180803b1100125080cc0811e5d000508804c080016f00fcc080200819f97000c808018080062f047d70802201c74c0092806848005e08311a1000054803c2564c4001a081ee8900008080180806917000e908222081f42f00022c81f859858c00d809dafc0022080017b021108803c08003fd3f96f080186d2a80008c08507c70001a88012080245f001e1480281fc764000c08006170026c480060811b0007806c9600018080085d008df08044081b1f30013d88210,
  0x8d43b8013c1f5f600018081ad3b001350800c039378000c0d5a80002008034d3000940801214c5f4000c0800d2b00275c802408005db067a84801cd8861c003e38c9f800be0800bcb8cfc948066346ec00002081003f0005848030aa1104004e8f5840002a08013f901847c801c080303b008dcc801e0800a8507d6b8803c080645d000780801e080924700021c80320800ffd53b7e080040804fff038e6880081e7b2801ba3061440086080737f0079a88090091838021a13610404a0152efc02340801345001864800a0822d090000d880683159c8002a8606e400120803bf5016550802436c688000408291d9000ba0801e6647f4004474935c001cadff7c000c08b76cb0000b480861f9a80000408795050000a8800c080059f1b6a208072080028dc2ccc480fe783880001608001bb009ccc85dc10cd7c002008003b30d8f64800c,
  0x90334000a0902c530000188038037928005a080151f00c0ac8040043704005ac7b120000608023bf01331480080301f4001608000f108001751042c900300833dff0005b8801a0802d3b05a3ec800401c47c002a52a3880018029a4800a4098f5000280801345002460807a080a6cd00086c801808e251f00004c8066221a50000408049970242b880186a1c28011a080008b080031d047a5500020e6c00053e080856d00651c83120812dbb0001e080320803b59000c44800408010e70087cc801e080108500397880060241bc0048030e34007e0800d85009660801a08001cd00dc548004080172300900c802c0d85e4004e0802eb1060c708012081823500040c800c0803f8b01b04480120c24100028080124107d040801e0a8414005c12898c00ee080071f00507080500800eef13a3908004080325d093078809e08017cb00ba7c8012028da800640d09e0029a085f8510000fc840a,
  0x80045d00434c802409a81c00400afcd4000e08003b9008b00800c0807f870002f88028080774101a0b8804430deb00082083ba850002dc802008028d501c264803c05c9cc004e01c018000a35cbbc002a4850d00080ae2870010e01d05404800800c6116867c802a084d03900026080780801a690035f0801e080a6f10052ac81b608108950022d8808e479ebc02060809b51000aa0800c08011830023d8804208000c10d6cb480a0080ab0d006d2c800e0817711000358803a08002090156e480120801f75000c90800608005650b268c80060413e8001e08003f50100a4800c03aa4c000c0828a3900024c804408000a76604648006d96948001008d1c800061289dc001208000a30b1d38802c025f1000240ae28030000088028118a58012c0801ca50a7fa080b60c23bc01540807aa500adac86ce0ff470002a055f1c00a6080051500cf30802008001bb466cf08042,
  0x800301066b8c803008005cf021d0480d206ba080406080155f028bcc8018119e5c00443511340060080ca7500082c80420802d610315208060083765b0000a0800a0823f09000384809e0806187006bb081800800d690bd550821c11bda8004e10df9c005a634b88005e08a3c8500009c80380800f0d0030d4801608017d51e97b080261f90b4005e08002d7114be8802427a1a0001e086e9770000b4802a0800a9f0dc11080500805ea5005290802a1f6ba4001c2ed7e400560800ad94e4858804c05bf20001408002bda610d88136081a69f0000fc83125981e8008608012b3027214806a040c6801740415e0025e2f41ec002c52e674001c0807ef7004bb4802c64f88c01140e8bd4002808333170001a4801408002511d6744801c7cf02c004a02339000121c8554006c082f4bf00004c80180af1740046095f079000018800c1260c0006e,
  0x80175d1434f48042080195b020788822008037df0295f8836245ab140216080f3770001a8800607da8c0016080036d00e520802a030edc0092080064102c85880b40800281005c80808e080064900e28c80784fd394001e08006071a30e8804201d8ec00ae080071f0fed18800c0802f27000540800e08001f302497c8046080010708001cd05545900989b958800043bb2600008129830002408003f50088e880c008008f900de08800c080c2cf000430802e0801a3503a5e480a208008bd30435081ac0270b802fe08000a302600483dad5ebe800ca080014b010e54801e0804d2f0005e8801208039bb00a80c800259f5f000060c3a840016080016f06925880203f9b080012091fb40034080f0f70001748066080068330f900803c080fd1900019880420800949002c4c80900800a1300872480240803e050065f4800e12b980001c0840c610005888014080e7f1000260800c080035b0940b880180413080036,
  0x639c400240810bb30005d4809a0801ead0f62a0801aa7a66400420824151000c0880041c94a00042080000d080016f196fa5003c3f456c00800800565007f24802e0801b3b00d7b88030080c72d008718808a08027af0256d480aa08003590dc0008094081d953000d38800208cb4cd000014803a08000b508000c12651a1000e66170c00ee0286680014080098528bf40802a08008ad01a774804208246f70001d88034080269f0645008066089a949000024801a080055d023e0080420519340058050a8401224c40d8010208003f520013485320802c9306fae0809021870000540804783039888808605aa34000c080d2f10008e4801006faa4001208011ab003c30805002f9b001a80804219032100800688b7140014083141d000074801608040df004560801e05cd3c0012053dc0005cccddc8001203b6240006080058f003d28803602788c004061f8fc00de0801a2d1930b08032,
  0x29b08003608002dd080043f00cf9d00443eab74003038089c0102aaf810006008023b1003370800a3415a4003802867c00223a2378003c08000e90a3d7080b4080047f045d98803008028bb0013f88020080def10004b880e40800be10025a080581a80b000187b504000185fd3300042080843b00054c803801aaa40076206790004a1399b4006008138b300013480540ab15404fe0bc408009414f2b0004a080296903673c803a2059680032080120d00df3480647f211400c00801949002c9480320800971289f48803a085e9010000b4801808030ef00618c8042080014b08001bb055f51000c08031c703721880bc081be15000140801208161d7002cfc805adb011801da6bbdd4005818a77c001808053f5008d3c802c0801c0900283480062f3150001e41fefc000a08028d500066080c60800a75001a648098083057d00029c802ecefb0804d6,
  0x8036bb00816c80500bdcec01560801a3f226ac8817403e3e000285d2610002a10aa84001e8568c00006083691300030c805408056d500624c8014a781840094d24f5c00380bc224004c07fd4c00180800061026934801e08043f10007c88018080353b07e6788198026598024239562c006a0261f0001a01d07400301c0f04003404662c002a08107fb00024080840808ac70006d881f834975800c0080033b05bab8804a05131c008a04e760012423ec08000e0800a57099a6c800c0a66e40004146a24007e0cc0600032081859500067c808e0801979000de0803e931d5c00180800f6b00e0fc807008014a1076d7c80260807eeb001f78825e7a97bc0448197db40072080c17b0013c8804410000971383b080104c863000ea02e0bc00b40829d4014c10c7bc005845c6240012,
  0x85262d000210801208010a300558c802065b2a400280e76fc005c08120770001c4811e080220904b70880e60d8a54017443a32400845d232c03e80a2ad400e4083ebc7000054805662ef4800162916fc007a0e5478000a510ccc006e03f4280042062e64001008028df00d68c80380a461400e8041574003808006491105b480dc0803f0b000534809c080226700b82c81d406018c0074094784002e2c61d8001ea8b274001405170400720800469637060802808001f3007c508014256d9800be0801933000f8482c009ef74029e09171000260800bb7033914802a08291230000d0800a1cec0c002008487d900010c80226907680066a2fd1400c0da7c0c00480ebb6c005608033a104ec5081a4080a8fd0006b8805408010e71cab00804e32b6b400060801a21019cb8807008001cd3a01888012,
  0x497f8800480800a7b5e8eb8806c698880006608018d9001914814a1000e0004808008f5b2bb10801a08006a300e8648078080364d025d5c8586a558e00050afbd40000a035c1c00141a038c00701288bc001a080715d003c508034080003d08001151580e90006080184301a544806808005bf1043a480469d6ce000080805395000cd0800a080010708003b904f0ed007a08016cf001a488010047178001e0804505001404800e080003b08002ab09b81100700853d0d000150801a0579f4002a080048b09c6888012084d5930000dc803c023fb4010e080085d01b49080ca7969bc02f60801f510789b0807cdabf98042808342130001a8801808870e9000088803c0802a65001480801c2410080078250b48006c080022d016680805a08031ff00144c800e080e33b0041b0800c08027b300c24880420800ffb0127648058823d4c00060803dc90024d880240800f171617f08078080099b001fe0800833af300040,
  0x1b0a80004e080acab00057c806608002330b56f880680e69c800ba04c66c000408006ad00c03c80060800eb70047408008249470009c45e468007254269c00100802753004ddc8042050910003608006f10194ac80ce0fa6b800285d93780638080035b080058f0062a900342910c0003808000474369d080040802581000b2880b4083bac700006080240801aab0e7d3880120801b65003cfc803c080035f33272481220803a63000e6880164836cc0036125ee0002c218d68001608001fd9df404800208002094d85388010073db8000c0803df3000d20800c080040900559880080803541009f38802808000e524835880440800293008e608010080019199c0c08032173bfc003c08014bd001264801008001af053afc802a03f63000d80806d7f00804080241747f8000e05d874001e039fa0002e08ecfab000024806c08028bd0124a4802a0817795000108800608015b502f5bc8012,
  0x10000ad0abd8480400801247003054802002a56c008a01a198000c0842781000050802808055b1001c20806c0800c318421a880cc080b00500abf08062080060d090d1c815619ae0002d034b26001ba080134902cab4840a0801d21006308800a08008230fa02c807e080210d00ac98801a08002f5092cfc80168c0aa800200800c2f017558801208004fd3c47d480280800be108115c801a08ca57d000080800613af6c001001b6fc000802c23400602c29e400220805f950023408024080316d0017b8802408a750004e093621d00000c8032be3f10000408005650038288002a820bc006060197c016832314c00342059d4002a080017f00cca8806c0800c0b09d680803006bee0022808009550156f083de08015f700596481460800eed00116881a801b858001a1addac00520817cad0001e080202547a00012424744009607cd30001808011ab08ae208010,
  0x4dec1c001c0c08dc0036139ba8007408003fd01cde0800a0834cff0001a4806608000c702a0c08006039f3c0024080268f000a74822408002ab0d26148280080337300b514814a08003f50109b08020067630001208008ef00e93c80760297c000cc019bd801e803c9c80064400d7000380801b6b005360802a0805fcf00076c80181539dc00d802068400d262fbd80022b69dfc0036080305900c67880240800b57174090802c73e1e8000cd4cba0000a08001bb080037300c9cd003608000fbc229e0803c0802fed015318808a080021d02a63c80ba8003a003da028a540334080050306a59c8038640ba4000c08000e3080017f015b5d002a02d81800540d27c000161f57d4003006d83c0032080f3af0003d0800a083fa990001bc8066c230d0014a0f50640050080be6f00094c803c080da7d0065a48034083579700039c801412ea74000c,
  0x802bbd03216c803c0801115003024801408024cb00325c801c0807267002b2c80d208007e10dc2008032142ab40076082d4930002d08008958fa0009c080a4e10016788090080452b000598819ebda604006a03736800c208015b5052da480100800c83060894805c11031400a20290480510080739f0044088022106c2c005c080045d0883f4800608000651aa4f0801637f254006c1232ac001e080010107bed0802a06744c006e0802303000d00801008001f70077a0802408052c9011bf8802408001df1a9550802a0801edd0a2e4c803c080094f004554800cd0a4cc001a0fa20800040800607002af08056080286705102c8016080011b154638801e73bd44006c08084cd0007bc801408003470045ec80d2080075702cb78801c035f40000208045ad01daec8306083c8bf0000b080040800eef0e6cb88002059e840016080dae9000d38807e486834001e080cd1f000e4080360806ccb0128348014,
  0x6f4b80036080017f08003c700edad0070080068300c33c8026d629700022d196f4043a08030d70044c8812a2e51a4012e081e515000da8803608fe837000034803608111710015708034021a680054042a20001e0a98cc00063eaf180056083b92300051480a00800e5900335481b2080c18b0009b88028083395b000198800614f0dc002a08a605b0000d880380801a0300330880e8080135d005e388014080095902c8d0809a5ebb4c02420801c4f005368806627880c023e79203001bc115db8003001beb80054081aebd000210801408011c30f047880220801bc5000cfc803808076630003f4802e08000ef080017f10cdb90044a87510002a0864157000244803a0faf98000c242d9000980810f330005e0801208057b500060481a42d20bc00a0601044022808000e50bc4fc802a0281100032090e9c000635dfe000221f464c0030b26d0400c0,
  0xa286b800200abc38000c1ff69000060802bfd01057c805410e5fc0036080a1ad0002b0800c088332300002880360ef5fc002242805803ea0cd62c002696c90800042301c000b669c4fc003c02a764000608111b30001908004080007108001cf0cb659002c081429f001e70806008027170d6bb0800408012b501a988807a080009505512c80043fc54c0038793bdc0112307308044c08017090bac80815001a7200012d3de540016082e1810000f0800207aedc00241e221c0018080b26900c104802e08041ef000b28800e09b5c4003a07e3d800a40802cb700322081000230a0002c8684a8000a08041cb001164802c0bd76400100800edb0099b4803202867800100800fe90016f880020e224400520329d0001208009e31996d480bc0802acd006914806c05f374013c0cb7fc01b60804109006e588098,
  0x819b0d0017dc800808007e120279c803c4dff74005a0267f800340800f0700660080d2080a81d0081cc804a326ea801081dcdc8001e080204d063b9c801c08006fd02376c804a08024b503bb3080220802e070015848290080059f01cc048012317d580028080177b019998802a08000b308001af027bc50068085b0eb00029c800a08040f7007b6080540802c5700979880c6071994004808013ff00620480c00802dc70068ac83200800fe9002a2c80d0044c3401dc081ad110006ac807c0b6394003207d978003408000c502340080380c2290000a08165bf00099c8014080085300a7bc80a20b2e1000ba3386a40010043c44001408003ad004e94807208002dd33cb90802e081c1ef00035480a808001a300d704803c0800ae5728f4c802a080013900e1a8804404ea300016080064105db04804e080a4ad000ee880e40801d21004ce0846e0802c9300b844801208050e3001ce080064fc9a400ce0b531c70000088088,
  0x8fffa0002008002cf1158a0800c7fcfa8001c08122c90000f0805408001610286988012755cac00505c50b40076080a13500016880c60c3cb40090057fcc000240b4a8021c08007bb01bcd0800a080562f000c54802408048ef00a17c807282f5900012080ad530028a4806c0809cfd0007bc8054080269b08b194805a08086d70010c8802608003b3033664801c0801ec7000834800c080006b1f35e480140800e7d067bdc803436de0c000e691ff0004c100001fbb7b088096113034006072b244008a39c28800980bfb58047e08013670db90c803008028ed00867c800237df98001604be6400060800251219ed08054080070909cdc8802a0801fbb00165c800826473c003008681c000c071ccc000c08370f30000ac804208004eb5bfa90800c0814b0f000178801c08003d7090ba08012a8aaf400ea08005e71f47d8805a0800fbb5ca47480560808c53000c3883b2,
  0x801aab004378813008010730512b8800608001d300a52480ae08006470040808032043f9c002e9894c00050080002908000c507e52100586e7450008008051490253f082ee081435d0001cc80580800cf111685c803e08008291758b8803c08080bd00055080d008017e9026910802c0827769000728803401ec90003208030c706ed8c80227c8c7800500d15e800100800e6b5115d8808a080157f0226d484346c40f4008e08016eb014550800c04a5080014080023ba22b90802a083e5f10000f48028956bd4001e08004274a421080240802a8b0029b880540804d65003d8080260801e6d00914c80160800373017aa880120801307000bdc80ec23704c008e080029512381080480800b7b003ea080ba080109d009ad48018080013d0112d480f27387e8000a08009d9321ce480ae0800db7002c28802c083d97b000070801213fcf40030080004903aea4824610810001f21017a4025208022ed00158880240227500028,
  0x800fa7002f5480a2080088352d5a0807c1000049376908801e080011508002e705d15d004232a0780032026da4001c451eb4000e09b99001e66308240046080243d020c5880020d21040028080042d9e2c44804808730a90001d48026080570100c8788214080fe5f001080809c0800f5b2d3f7880020801237025a4480160800f59008f888024336e10007a0801613199fc4813e0943a001500813bdf0004c081ae20831400967d1d080074089030002a0800ce303eefc80420809e87000bc880700817681000e88803c08002411609e0802a7b00cc00240800e3b1a76cc8072a93c20012201acb4002a080011ba5f7b88072080201d028cdc80340d6a4c0062081e9d70003288142080235100198c828813cb3c00503d473400480803c5b001234800401a244008c080a38700028c804e0a0d725000008814801e708014c06fc50003c3a7ba8002a080565f00b9cc801e,
  0x8bf29f00001c804ccd509c00200802aeb02209c803c056c84001215eea0004c094398000803a5c800760806251014ba4801201d7d8001808130c1000288809c08000bf909a808024080121d045d388006042edc006604b8a001340803b2d00089880180869d80298080e8190007988638c74138000a08070ab0031ec800201def0002e080221b062f6480380a907c003aa2fff00008086c311000140802a0808e690007cc808a080194902e838800a0823c6f00119480840ceafc001e08006cd07e000803001da600062b32d6c00ba27d438000a048c3c00321a71700042080490d00035c8016088a5830000c0800806ea5000120829acd00007480880813c870006b48012062a780122081a479000e4480829f9a50013e0801de10008ac811608006fb080076d002d0900400800935056058803e080b5ab0031948472080077303d7b880302804880062,
  0x8ad3c80012215e2c00380816d290002b4800a08217810009f0803c0803cdf03feb880543793b0003e0914c7100002c802e08040b10008e880c6080035b0399e480020801aad1844f880a801b8d8007008001d3503a488104191d1004260908cfd00002c8222080443f00e980801e3581cc005208006d32e13a0800c0c1e48001e033f6c000c08027e3001ecc80060868a07000078806662e95c0084080509f00035480360827449000d088078080006d910b78803e0804e9500a5dc80163c6ed0008420b6c800543758a0005006550000a208006bb3e72cc801219448800ea0aa93c004c080b15b0001ec8078080010d05a414800c08001a50086c4803c0802773000d5c80500ddaf400ac08001f700ad6480440800dab095434803409c5fa300000c806c08001cf08003f5032fdd01b008006830029dc8200b4954401d4084610500029c803a0800277494df080aecd8f24002c0803373000fa48054,
  0x801ff30016f48004080051107391480120803daf003c7880181a3508002408020ef0033908014105d88001e02cb3c006402810400200e2544001e08058b501b2688058080019106d6c8809608000df080020b10980d0156080006d080050905178104a62b4c84008801ae2c01ee0404f8000c2d3550001007215001b23c2524003620464000040800407080075700382900080814d31001298800aa075bc0014080571f000ba4804e025330003c080e6630018b8800a3e8d94007412969400420b7ef800040843aef0003f0801e080031d03f3b480120802e85000810802608003d100f62c807819aa640004080003d0f834c8072080035f7293d880a208000ad6e553c8668a200bc0022080906d0007508038252b0000460465b4003e02336800c60288d4001c08006c5002ed480d4080214107e5cc80c608002b3ac690080780800907005830800a08030fd0734dc8042,
  0x8008ef003c6c800e6b5f7000242a7fa8004c0800b03028fb081b8080a70f001a808328080153d0632d0807410707800460ce6f400147496d4008e081b5c5001428800c080332f07d16080141b2eb8003c08a0e9d00004080061e51d4005a0802d89028100828e059b5400dc05b4c401a004c82c000a0a90c8002a0801e2b0140dc800208392b100008080343e242800140934700022080029301c55480243c5214001a349f9000280800443300de0800c08002e301cd588092586c1c002a084a257000410805a04def4022e080039702e9c080a00c450000601b4bc00302080006d04bb8c801c080035508003fb00b575001408025b1008f3c801c080028d03f2dc80300800f5900114c803c0d9494002008000b303ea1c8004d5fc8400724b0120013259da14019a0801f49000d5880d0083b39f0000d88080b665480046081706500189c8044,
  0x23870000408f63170000488012026db4003c0cacd40012080007106ae788096080013701bc9c800e08005ab94f72080040807fed0002e8802c08002091c504080580801cb5043530806c08000ef7a194880780800a3170ccf88020081e0f70000c882a63cffac00040800d79002afc801408013ed000cec802814763c00260810ed90050f0807221bc14000a29a498001e2eebac01da2d7ab802ee08095b700b9f480200da41c001608002330c7140804e2a89c400d20f3c00003c5e50d80120055ab800900814f53000f188002141bcc001808009f501b374806a0819d29000ea08086195bbc01180847d670002f4811a2be210002ca437b800600a6a180018080c3ad002c08801e0806449000de4803608005f313bac08022611c4c002608014e30b8b50801c08005515a56e880d2582c0c0020080e6ab00024480180804c930023fc80420cce20003a,
  0x800191c830b880020d534400ee083fe9b00028880063add6c000208114dd003c28803c0853873000050800a08049e500da348020081f1bf000f2c80d01db97400321df3a800780800551002be8805a0814f1500184c82700800f95007d0c829e080ba7900766880f80800dc7001b288030080006502dd4880f408255950009008024030138002a3693b4000c211134001e0828487000270805620cd9400a0026c640032080243d0f3d4080161add2c00060801b25204cd8802408004cf1134c080182694f0002c0839ae500045880d0080100f003c7880320800d0f00dd54803065ec4c002a0800a3d28d200800a080690b0003fc80321317f8005a08d82090000648078080040901a02c8018084c74b0001fc804c081cc490016bc80480803ebf00167480d462b0e4051c080c73900020c80160800b6f05f580831a044a9400f0085b1cf00010c806a097a88001e9c6b640038b6af1c001e,
  0x62764006408110810005dc82300800cf101000483f008095b1000374804608005bf02f088805c100003b08000e50452e1001c713c88003c6aad900014173528007e0fd1a400241dee1c00160800641003be8800c08ad8000c8023bd0002208538c003c05ac3c00420875037000030803007f6b0004804f140004208004fd011184803e0802bcd004f40800a1993a40012080c7bd000438802c61de70001009e9d0002a088c3350000e480241216d4002a2425200018080037308003ad0092710030084e58300009081140803f370004f8806608019511e39e480b6028bd0001e528a2400886d9704002a0802ba501b7b0800c31eaf8003023d7c8005a0800329012f0c80a408082b50006948196083b5850000f083b408f92a7000018803c0808777005670810808008cb141f0080320802d43003644809c08000f10ee984803c47f6fc00167ab5c00084,
  0x3957c0036080030500edd8805472e79000d8749340012208000b308000b5075f15018014ca2c00be0800aa919a70080fc0839bad00058880bc08005158ce19080d01756b0000e04129c0030082f06300012480e4407144012c0804bad00076c81e4081a9f90007748026080017b0e51c0800a0802c170116c4806e1135d0004c08002c50094c8804808000ef080035b010159002a0edad4001e0804133000b8880260d0b740040056e2c004a080014b080017f09a9d9000a0476640038a4a914003a31494003b60800905008984812a0800139080035f01d881018e08298cd0001948022080083f3fb76080383e123000287d3be0003e0800611006dc480340ece5c0030080008903de3c804479573c0016080184306493880aa0800fbb01e06480ca080011901b48080de080026500e2ec802c0803be300a6c480fc2ec64c00c6032a88000a08007eb73992c809608038210587e8802c021fd00012,
  0x80316700097c800408121b10005c4800e08059b3002050801059feb000320e25ec000409a31400200800d8703f6448022058e60041c09ea9800ca08018c101365c804e080074f27490880b6080063d076954800a080127307141880a82fb45800020800e75001ad4804e08051a1001f18806c01c630000ad9242c00060f9bd000f008026f5001cb080140815d63001e588036036b2c0018080368f003f648030080017b05bdec80120856af100032880400ead98003028b3d800785b1aa80086052ec404e008030b90010b4800608005771708c0804008124cf000e408326c8f8cc0034080249b00111c80020e9ab800520801fe7019be480060c217800201318280046080f58d0048b48042080006b0c7ff8807e03999c010a080a1870006b88064080010d00e3d08026c277e4007205888000460800eb100287480600808f9f00488480742cbd540064,
  0x80100300d9f080601463f000d603132c000cb80e0c01c40c27a47000004800c08cf4eb00001c80180552dc000608005cb04c250801c0803c7101edc8801e4e5bbc00080bbea4002a0804dc90004788102085dcf70001f4809a080169303b160807e080396b002a6c8152988100009a72129c0038a045b4008233acc8003809cf880004080005993a5608018080019105e9b08026080d577001414805a04303000d2082211100010481cc08005fb12314481c4443d44002a080d8cd0006588018082c8ab00035880160802753000e4c800c08003f12aad4c80503b822c000c081049900012482800b5fd4000802a67401aa19a30800a601dae4001808070390179ac8006080e339004f80804e1244c40030b62ca4001408003e5581a4c80d005fc3400720825e43000858801a08079cf011d0481d2080017f0800199081f0103320803aa905d10480660639b0001e,
  0x800ae70f3afc803608019ed0095c0804208009710034e480820515b800780802d8900142882600805c6f001aa8806a7a92a4005415782400020802b27009038803a080130d08085c801408035770004ac804c2833d4041428881c00b6092cc0002294d6f4009002328c006e080078d009a0080280800e1d0517b0801a9643dc001205d1e8001c080022332b4a0806e09b3b1700001481200800bb700562480040fb4e400080800bc30157ac801e0336d000b2084f02700006c801ac19ad80028221ce802ae0201d4003c0833b9b000064800416acf4008602a46000820754ec001a810d48001e4d41b400220800fe91ad7c880020decc40022052c200042082134d00120c802c863654056830000034c3784c0b40805e8b001f148066080032942bd0080260808951001904801008000c53e44a480440802f45005444801e08501470000708060,
  0x836ccd00029c80460800a4900931880180800529006ac8801408019db1599e08034353868001e080015b08001f30372250104080157f02ebdc80d6b971c80188ce682801a808042b50279d8800804e508015c08017ff0060e080540808d9b0009b880040811a13001650803e04a89400ea104f2003dc09d9d5500001880309aaf88000808002a50441688016082ee2f000384802a085a8050001c880305c122800180803b23055038801401c6c0004008007db00c3c080a208006491a96f4812240a6c8000a08002650189848062aa2fa000340803d6f006f1880a2080022d239bbc8020026f5400060802ff902a3288324723020008208006f701a2a480266b4fb0005808092d700e6a080a40800aab0132388132317f2c00e8080ed3d000c8481f20801a870030c08030080019136ada080780800a1f0ea3f0801a0800d3f45199480040567b4008c08030790009f480543a80d40046080a5fb0005e8809e,
  0x80e8330010bc80260806427005a80801e06ff1c00a20809413004f008024030e080012ac91a4004206bed000064513ac004e08025e1073d08804c181170001a02fc2400300865a9d00005c80480802a6b001d748030080023300ebc4800c0834d83000064806c28ccb400c408003dfa96eb48290095a165000014817a080007f080015102ffc10016080266900d14c80785ac59400b608000ad326ee8808e08002651dc214806008024bb0ab054800208209470003b8804c04a04000e6088bf4000609501800a00849267000378802408001f30d9da0805a07380c006c08000ef076b0c803e212ca8008260d254002037a0fc0030036754013608000290a7f5882420801dd717f8ac800c080316100e45c814a0800fd9001f18827a080023b0162b4801e08e177500004880ba08021af0178a48018041c64000803fa4c001c080143b02e2848020080d72700055c804610da300056,
  0x85a611000118806c0800e59318bf0801e080fc6d0021dc802e024d68000e0801c2b008ac4807e05716000dc08000a308002bd02305900e6080043f01045c800a080bd35000888802c08024f50078708034080a247003f48809e48aebc007014931c000202e438003a042e6400620802ddf000b5080703178b001861d2cd402ac094dc7100000c8108094ddc001a080384105afb88054080085d00c4c081a8cae1500024080187700b688801408002bd2b5f8080ba29f2cc0006080005904510080b80801fff002b50801a0804a030026fc803c867dc4001266fec0003c0d3ac8003441f0a00036080467900096c80620d609001ae0800dff001014807e104538000e040bac003c8efb7c001e0a8e91d00000880a20579dc00060bf7e8001c08b80000ea081cf2b0002ac801e0fae300078062100001a08189ef000b3c804219bb6800be,
  0x80a7bf000b2c810247e3400388044370024e08004a3005d948016024918007e080082950a654800808007db042a84802e053a0000440b5346d000008801608002c502040c803c02a0fc002c93c14c00040e1cb400780806cfd002e4480201dc95400fa0daa9000440800c2f013438805229361c0012080008908001672c7001005c07d76800642b21800140076400009ad71e4c0024082d94d000264802c0802e0d00149c8028036b7c006e1ab900007c727398006e2c773c00460800107080017501d3a10320137c600222027424002a08001a3080076d009809000a082f2a500012c801201c23000420801e3d03a2cc80320800e5d0065d8807620580c001e17e380000c080b25b0002e8805460114000ae73f46400f228648001a2022bfc00320fdd98004611687400480800a9359a75c805a08001d3312c1880b0,
  0x803a150027608014080064d004448801c0800a852118c08036af83e400080805ae500161c800c080448f001844801e08011fb035450800c08004690544a88004022890005008006df002270802a082bad10000dc805a0800283011d2880186261e800223d02e401920800a8b01f95081fe0800f9541132483000807af500117c800208026cb006c70806c04ebf800340fba9000624d65b4006a080092f4abc9882700839bef0000a8803808011e70308c8801c08009f7021e10800c08487430000488008080161300bc38801212756400961224880036080605300ac848010089705100003c800e08015830042d0804008213290003f08056247d8c001e081684d000b08800aa3b3cc001a084d311000320800c080667d0002c8801cc80eb000020e4ed400a8d193cc007208019cf001ca8806c08688db0000808094184db80008080d4f500017880280801d7b05ea58805c0800463babbc080dc08000a30ae8588122,
  0x3e3f40074081c85300104c8010b02f5c00b4090e3400620f3b00007e08007ed19a0a4800a08011392b9d1080aa0802527000f04802808074a701a124824e0801de1001070802219929c001824333c00140800f6b001c24804e08000c10860d880c60800b1b0016f48034080871f00adac80360800823008aa8804e78246c04bc01fddc010a080228507e9508058080181300c540803204297c005a08017a502dbf8804201e02c0030c904940088080130723cf7c8072087a83900003080a20a04f2b00000c802c03643c001e080c7ff0084c880700853f17000348801401c390002a08000a32b6054803402d1d4004244e350003208010e7031fc481ba65a8e805d01ba1e80002080663b00050c8024039c8c00d208007452501d8801002d468001e08070870077ac8056086a61b00014080120818c9d00040480640a4214003e07442800b4143c500028,
  0x8002ab005a4880ae60f0fc001a07d03800c4080006508000678faf0100380bca7000ac02f0b800020801f9100324481ae080d4ab0024a8803605124c007a0800f470c6ae881cc0983a002581e40b00210080059f00d050810808001bb6c0600800208073c100963480cc080080f01fd14800608031210027f8806008007e10098f8801213bd3c004201f1f0000a02652c00a4091b939000034801811072c003a080006121327080120f6d44000cd767fc000208006a1004a50800cabcc9800040800b3f0041d080c20d561c004208469db0002d882be082a34700010481f208005ad221408804c0800509007e3080120800fa7086904802a560958006213b65c028234a77002e00800ec3001590800e080033d0280ac8022080b683001fb080a2080006b0800641036bdd0054080ba2900234c803808094e700670c801627d218000c3d26f000149299f8003c08000f1080028300f491005e,
  0x49b30800120800cf10ce26c802235b7d00044326c98006c080063d008ff0807c15c108016a0854d400c486e49400c6080007102c5508402b01804001e0808bdb001d708036096c3c00740e762c003c181724000412d32c003619641000020801d4102868480060800e9b4065a080040818f11000a98800801a40800786178d80138057cc800461a213400ce0809e5f009880808a080051542fb9c806a080042d13f2d8833c833fa0001a08000c70867348018082885f00047c801e0339800016083f57b0002c48092080026b01abd080fa0800815d6743c81c40807b0100317c829297cc50002c0800a9331763880060bf324003c08000b301e26c805e080adf3009228806e0827fc00240bda4c0046080eac5001f688008081aba9001418802808005812f002880542a3cc00080080008b08ffc0803009e720005a54053c000a,
  0x4777c0124080ad5f0003248078080388f02f39480180811b3700059481080800b990a5f2480201216ac0078369efc007e44edf0000a081a0f30000b4805a091fc80188080050b00b668800c34ace000a825901002be3f70e4001c0800c9501ac64803808005db00721c8036080285d0230c080dc02c65801321800017da0424814a0ed8d0000208005f308ca6480640800ae75088cc802a2b2b70007a08070cf0002548010080023b011544803605bad000140801391033ff880880800dbd038ce8808408011a701eab0803c64657801c4178fd0006c02d6c800ac0800a9753d600809e1c7d8c02320340e000a40ba688019608001a54b0d448086087df53000020801008007c92affc080120804c9901fb2480088be3f4003c080102b0105f48018094e8c000a080005902e5308038169ae0013ea577e401420800053058f2080de087a3e90000548026,
  0x80aa1500179880a80b4039900000880343ab240002a080350900852c80420800595002ec8808c0d2710000608bdf4300002c80060800d0f141dd880b20805ddd000894800c4220ac003005b044001808010b1002994800c21fc6c000608010bb0019c880180800fad0056e880180814fef000198804808007bb0cfcd8801e624954004e0802f0502d9c08020b2660005b225ba3c000c0b2b4c0016bc1eb8006208000ad08001c9149205003a098be000061ecc6c00120802a1d001a708012080150b007b0c80440802ed3022e04831608007cf015e588018050d78000c0802467010650800e0490cc008e0800f0b0010688014080048101103080540841a3d0001288024080010101fb80807008013ff1f7d6080128d381c001e026ac00030087beef00006080065b41e4001e085ce0100013880080801b3b006008805a2f84d4003c22951c00b2080059f00e718815e2ce46c0084,
  0x1085140006155be800160800a3927450c80143d77140016080f1b7003d38800c18e1f000fe174a3c00be19ee58001412c8f000e80808759008700819457f988031608018b900413480c608001b700dce08326083ad9b00007c803413b924000c0823f83000c24803891ed24002a080004f048530801e0803b110029a48016345c180084c7e420001aac60fc00040802513003f24801e08129610006d8805a0db834000827718c002e08001330113b880ce20ce1c0022080035508004bd00457900200800aab0a9808800c03a990001c08004cf033108801208012530064d48018080b827002ba480060801de10010c880140803a510369d08142059fc400022730880048087d6f5000058824c34976002580802bf30034f081ec02f5e8001e0807aa5012c5c8040080427d0018b48036080009d0a755080120807d03003cb48012080095f00286880ce08027350c248c81aa,
  0x80eb810005b0819602b014004808005a7086b1480b40826d110004ec801408000e30db7548012030fe000160804601013ac480540828d050002ac8026080024b605f80800a0802ea3048a5c80b00804f49008f8c802a0804bd90020a8807c080007f080037306b64100ce08001d307d17c805822c95c00aa06e5600010080045d019b00800808018b3000a10801252c36c001e0809e2300113081e4080bc3b00328880688fd9b800fc27c40001240800151080020902824900144e8710009c367588001e08047fb019b94804c08fe0c500002480c208001c1030e00805e2a93fc00a8131ab400f82e3b74001608025190da4a880364955c4000e09009070000108064080110536a66880680929d800a008040a300091881b6080051100542480e608016db0292c081120a057bd00000c800e080007f06e300802e08035bd0016ec8056080039707799880a851e7b800b8063a0800aa0d015c00e20e7de00086,
  0x800935034e54805c160b4400700801d950c453c802c0b9264029a0800b6524b2a8807208005ad050aac81080283040028082752300027c800c08000fb0700d480240803ffd00102c802c61fa84000408000b308002c505421d001808018c7001bb480060800f4d1ed12880320805083001b7c80d821da1400100801c4b083f7c805406216c047c08152ef000134803a080038b0112b0808c080080510524881de13466400f64111b000320fc8fc001c08054350244a481f2080d829005550803c046398002a07554c00260822661000578800c247420005a0d1354011a01fa08000408002b3006ed08002080abd70087dc801608171df000180806208001f7019334805479f8340036080321d001858805e081290700231c807a08003d10045b880e2080900d0007bc81343e0704046608000e5010200801808003df004ad0800208069890009c4801e0806629001270800c0809931000ae8806a54999c004a,
  0x4a748002c080100300c32080060808461001214801608000ef02c80880801fd398000a24819c006e01dd9800100801543011718816408006c524f8b081f20800fb51499ec80be081dea500141081b0057d5000500806d7f000230800c081941b0021f88048080074f0025d8802808002cf177f488006080008908000a3186475000c1252bc00d40800a9905013481980800509009c94806c08085d300042482640818d7500140c80f018f4b4003408000c515cc9c801e025758002408002a525d370802a01f34400fc06111c007e03d60800261b287c0048158bdc00220802e8500b3e881e630edb400261bb2700024080238f0f866880b8936108003808e348003c463df0001c0732d8000808001eb03bc1880640802cdb04b1e08020080835300392082940aa371300000881482827380170080008905411880060800d8d6bf32480d010b1ec002a0bfa780006,
  0x800f170252f480e40801a4d0350e480b20801273000d98801202dd8c009608006c500418881ce08cbc5300003c808608011a5017350801c080adf9000228801408004e130fcb080a2507ca400d60800191087840826608007db1855f480940800e1704941c805039c844004008b41930000248164071ad400a23feba00024031d680006082b6db00019c80100800869082a64803667b3c0009c0800eb7207d08807208009891438d480740800185061184821c08000fb0a846c801c0800fa34a3bec80de09123000fe07d0840166029d7800322a6bbc00100a2b1c00b008021c004e0802383003718801604e6540068080269f0806e48034080006d080060d035d55000c8da77c0012080326b0162d8802610a9ec000440eaa4004e2fabe8020c5eb7a0016c04dcb80032bc77cc001004acc40068049ba4004608017b9005da8804808027b90007088030,
  0x9bcf0003602c5f4004608011ab050ec880422a59c4007e058278001809cce0d00001880260817357000394802a0803db5001a48801c088a35b0000308066080009702c8d4800e433c2801cc080036d008fd08398080eaad0025a080220803059000cb480080800241732a94801208052430080a8804207f19c000a080063d0989d0802608059450002ec8028900a2c002a080015116bf6080c608002cf055d64800c08034c9004cbc8018829cec0066123540000e080763d00030480be0800047080017f032ce9004e0a971c038c03ac3c002208065a1000c908006035dcc00624db7600090045340008a080abbb00152c848a0808963001398808c080055d012080805a02234c003450ed040036082342b0000d88014080062f00287080f001a6f000700285f0002c08009f7008378802225d3940018bb5bdc004e08833cb00007880ae08008230020048042080092bd7cf58804a,
  0x12ce880084080327b004f808254080071319181880b844f658000c0f14d000c80890c00022086e44000c08003a903366c8008080396b00a444800c085aa33000064805e051a8000d824b2b0003613ea440008080e15900050c80700808a7900168c801a08021e9001040803408001e7159e588008046618007008007cf003348801462d8c0003a08001b1080030100a8fd00aa08049d3001478803c0800d8101b0808052080357700060c8024080e87500057c80020800a67006b30809608005cb098d6480d20847869000140816c241d5802f60800f5b06b2f4800608001f701411082d60819cc3000554804208019cf000dc0805204823400060800abd01b3308032080158f00217c800a12a1b80006d00434000e081165d0018d080fa0800e1d04bb3480d8080cf4d0019bc801a080017f08001fd083979001215f434005a1bba400034628f68001201ecfc00183e388c0066080056508005ab0065590014,
  0xec8e4008a080016738f848806c080030108004250051e1005a080016f0bfb1c80120803c71000548800c08016f90070d0808e080035b09486c83b408015650cc81c82be0802f450371d0802a080017b0243848008045c340012080035b05c0a8804e08009f70185cc802a080534b0002a8801ead79c40058c5028c004801fbe4001859f1840056243a600034083b891000228803808003e5009658801e64bc1c0010087c5400086513ac001201c5e800de0800e3b34e97c80520816e050001088272040204002a28e62000280800be9563c70801a080fa970008548054089f6a90000ac80160806811009f4880420802ae3011f94800e4bec78001808046010238d8804608bdc400420800239038358807251f2040002080050906c980801ea6a66c0018756f9400060800709007cd8804e1d314400546c2b3c040e08004fd05d4a88004080025908f6a080548c42e80138,
  0xa229c00160800eb9039540806209f434004e02fa2000e20cf2f40044080ca8d0004b481fe08404f30002188030081baaf0002a8808e08095f9000f6c803804226c00340801051002a6c8050080092b00968c80340199a400983b951c01aa0455d800768b8294014a080060d03f708803c09f6c0002a080585b00731480720800b2902e75880f602b14c0020080564b014f248016096bd0008008518f5000290800c01fc88013c080002908002e33fdfe1004a087d86300002c8108080023b00c41c805208cbbdb00007880bc0fc32000e82c34900078080b9e7000960802608ae22d00002c801808063ef00682c802a08168fd000d108172080314b0012cc803204545802ce0800a490023f4806e08000610c67d08042080033b004864800467137c01b6080d5df000ac8800e020084004008077f300045c803603b19001380800d8b7121a0801e210e64002408003d70055148068,
  0x83e0a7000240824c026a480350080018d0a8f58802808408d30000d88048157368000e080384b03dcf4814e080010703cab0807808007d324b400802c1e2d98001008000bf03ad8880020800a21001694804608003f100e358807a2f9224000c080fc97001ad4807e08009857b81d0800c082f8f90001e8800616fafc0040084e9f700036c8038082f96500005c80a008011e7001cbc80f6080312701a1f0817c32a7e8011e08889c007a066478001008002ab0c2e688032071e7c00dc33d5e400c208021f5000f68806c2ae77000c008012bf003350807004fad0002c080013d01feb880ba7272dc024a0b685000120805da300ebbc8018080029308002dd0126550156080038b841fb0800e086e0f300010c807c08013c3011a0c82c40800d79012f0c8032080157d0046f0809004103000040340c80018c5be1800241cd670005cc4ef28008a080161b0282c481ba1c6a100032,
  0x19d73400240800d0300a96c80280813a030000cc80020381f8003c0801cb7007f308076080100f0041948006a55b380032ce9804001c080c6dd004e2480242e994400020800dff0027b080280288c0001e080b38100030c802606a808008e0800ceb428e5c805a092bf80026080625102608c804295a6b80060080002b4c8cb880544de85000302ae5d00046080f7f10002dc8074082f6c007008012c1006edc80e603a9d000a20a98ac04f208000f101a63881ce04dddc0034080ab07000a4480601dfe14003834e82c000a08002cf00894080501338e0001e0804801002a0480a60800049461a188018043308001408007db6815c0800a0807d6300024c807e9786f0003030000030800071817391006638fc34003227916000b8133770000e7d84b40016523938003c1304700002057d0c002409b430f00001c82f2,
  0x82466b000c78801266ebbc000c0809f73002e74801a081b27d0001888034084e4ff0000f0800e234ae400c6080042d006d7880060801d6901870c80363451d0009c0804d2f0006f88016035f340086862820004e081ce9d000e54801c0800fb3005d84800e20c5f0005826fa00000608001cf0747b4820008022730444bc84141ddb6c004c13502400260802d1d03731880100809401001968806c7ed590006608131b3000114806e0814ef7000ea8801208017e102755c806c080062b3b194c801e0e3cb000340800dbd003648802a67cf44001a08003770474a08066751ea40042c9e1d000400802a13006e708048080061702e5c08120080213503bb808060aa2a4000026a093c00b2080015d018cd8859a583dac00f20248c0004e0832f63000134806014cdc400240800959027f8c807e152b6000b2080016f01efe480a2080e16d001608800e080bd9500218c806c,
  0x80026b005dd8802c53d5b0004208005270072a480360e3500000406e9e8008a0946ec003cacf8b4008a0801c2d00b5c8800c0738c0004abdd04c0096044f8000280804a7d0015f08012349944001208082fd0147a880bc066eb000b8080004308001d353a9010152080009d05279c800a60a6f80008b9c6680022042654006c08004bd00765c812c08008ef9af9d4812ed70a88003408004fd004e00803c08009c701f0f880ec080e65700019080fc0841cd7000418804c4d5f2001e6080d6bd0002dc8012080a1a50004508032327704000a2eca8801707868d8001c080130d005e208084080031323eb78801408331070000508012055004005a08591cb000178806608008410a0b7c800c091513b00001c804849ae2400100801d23092694812673b0d8008c0887f310000208060081adef0000a0806409a5d803ce083c5210000448036080025fa035508004,
  0x806c190039b8805e0821dc003c38892c005c082cc4005e0800ceb14e32080060c5a0c0024080137b00434480200e2b8c001c23283c02240249ac0130371b5c01ec080c11900129c838a080025700b7c0809e080d4ab000274800c0800be163509c801c01e714000c0801da5001be4800e08004b1042800801e08006f1028964806a0edf3000680309a00018137f30002a3374e4000c036c4400124af920001c2f920800060801e250061d480ae19e5400056080cdd90005248010080004f0f6504805408002870eeadc82c605c8c000bad42e3400fc14f71405ca0c80c0004608062db00564c800e081993700026880280800a7f00b14880980907b09000028801c6823e00006080f7810038ac802c085274000a02c6b80018031bd8006c08003f52918a0802a0a6823b00000c805c0822acf000e8c801803110c002e,
  0x8517e1000208814830e11801d00cf808001608000ef01f70480382a9194001e08008db0088908048080122300f3a080340801e130eb4e881da08020510bdd1482fa080a28b009150807a3f2194001c3a497c00620802f0b001b20805208001f7103e0c80120810d270034388056080432501003c81120806791000e28800208010f110da4c801e080305b0029188034080beb5002820803006f18000c208009a39aef64801008003d10061448026082557f000070807008001bb1d9bb0800208069b50032cc80100f31d4000e10000fb027f50801e178d3c002a048fa0004e08001332c386c812c080067f058874863c080af8b000374800a0802813022620809c08256e100010880060801d7d0e4bc4800e08067cd018a00801011742000120997b3100000c800c093c240050376b440016080077300eec880f608025cf0ffad480487f34c40002942c38007e05ca340048287b8400ae099806d0000108054,
  0x1c57000004080127d0be968812c01f620001a08002770731548022080011500d12880cc0a8150000208042070005b4802a6be4680010080cce90002e880680800c7700cb6880640809725002b8080443f1f8800640800047067890812c1a99880078153a3800d4080042500d3c083c6080521901f73c802a08055e70173e0801e0800709013de48064a837d40078081451f000384800e029b10000608047b1001c0c802a50b150002a36b2c40030080062f29a21483580800821004ee48024081854d00192c8006080f8630002588008080103901e548804015ea4801cac1bd1c001c03651c003c056664001a1e5e70002208000a70c8664802484a0ec00600801f0f110e2c810e08000611a5d88810208005d100d884800c080c9890005dc8080ae4b7c00c40826a5f00008481ca080d943000670800c080d6850006c8800a1a4714000601c728002c0819c250001008024,
  0x2278402da0826ebd000648834808064ab0175c880140801a17008da0801649524c00123c56700060088190d000150803e08002650099d480ae0809de700198880100817ae5000348803c0800923006ae0800201b62c000c0800191023f9c804278500000181b9a3000540802335000e78804624951c02a008008ad88dde480c608010731fe75080384f3e200006101f6c0030080120d19837482b84199cc015a03d3b0012008004eb016950806801fac0002408085cd011798802a1702dc000a08008510fc5d0808c0801159004358800c08f5aa100002080a0080594d0266a0800808038a704f330804008116ab002a90803c0801945001bd88026080661d00e92c804608005b30072c080020800aed09133c84560ac5b000b808059b30068a0800c466608002608077590007fc806602cab00192080351d06ff74801c070b0c005a0806221010fe0802008033a100a420806a86a62401a6,
  0x8013ed0018cc800613ee88009e0800d1300dc94818c0840f6d000074821406075c048c080570502b4c480ae08021d7089028801a0304b4004208007db0e0bf0800c0af0e69000008800a08dce400140820363000d9c801027d86c002008c7979000014801c82181400420802bf9004c208030ada600001405c2e8003a30852c011a07f0b00002032044004e297c10000c01d70800040800e094dadb080d40800c910f4a38807004e79803140800ab500adc0804e080503f002dd48022080136700e76082120800293008b5480a808006cd012afc80a0084b6fd00012c800802779400180839d510000c4800c0800f0711ba8c807c13a81401d60801d7b0100f080460813c0f0001bc801e08273e30006a8807a082c7e3000104803408010f105817c80060b0d000024074538003c0800c8902dcc080601e2580000c080316d038538801a55e17c000a0801a7d001920804a,
  0x810aff0000e4802405eac400120803d7b0046b080fc0805597005118803c08000e314c1c080268dd79c005408264910007f4800c33332c001c11b3bc006672843000320803eef01802c800608004fd056a40801c08007ed006d688048080017502f3288068080103f0022e8807c08001f70800241074a31000e080760f0038248034099854700000c80140801d7d000874808212db000042769ecc0030d527fc00e6028d90003424d12803720869a9d0000e480de0800e9507daa8804e2145b40012182bf803f20801c4010c08a2f550000e4801a08012bf04c3b88024056630001e080002f080004f21979d000c20fc0c00460323d0003e0800a31033dfc801e03f328001208553ab00031c805a08005770819e0804608163f7002c04805660d8b8002207239c001e08b6f80020080143b0037e880040800eb10bac6080b60800b23010b1c801c080006d2693ac800608010a5022cb08036,
  0x80013908002e701e9cd006805a07c004608168d10000c0803882fd50004637a55c00740801cf903e60c80ae0800107050680803c41f038011e2d65f400a4c4102c00c60dd16804020ca571b00000481860801a230354c8802e082f2ed000174806c080295d01b234804225b3f0003c080269f001b18800c08000d308000ef1388a10018080007108001750268b1009c0800a8b041208804a0419bc002425687c003a2c6418005c080da770004108052080415904c50c8006080f65300018080e008004493e3840806c0800097080014b0193e9000408001bb0397208024080340101f8d8802a5ad77c006c1fffa40020019da40010080004304a10c80900950940008080074f132f2c800c44a524005808088030009248206080481901602885160800059037294800401b354004e3f751800021153cc001c0504b4000c0aa6dc00440800dab01252c80f6080489700503080640415f80006,
  0x825d3f00006c8012b1a8180014031df0000a08016bd000d4480c823ae8c0028185e8c002a08001fd00a6f8801a0800f31004a2480120801931001a508004103158004e080364f01e384803e22db9000420433e40006080da5f003dc0809a2525040014732914000c08c6ee70000148016045c600012080398b0428c48014083c059000064801808011590b4e8c8028028aac001a08039b3023aa08012a7fda40036098470002a04361c000a23f4480032677efc0042be7bc000520ffe7c008c0c00f4001e08000d308000e303930900d80c1d9801c6ac4c0400d80bfc04002c184a6c002e08001370222788630083ac010000488002032a5c0046080002fb0e338800e08004fd00311c805404fa8c000a0800d1f40596080320592b40006080298303503080160808023001d4c8030040b6c001e01c2a80006,
  0x8005db002a3c812c4dab9400a40807f4b001aec803a0813d1d002df0800c080392f000eb880440803f6701e23080300802b6d000610808e0810ca9000744800e080078d31a2588046055ecc00600888da700003c800e4a07d00010080148d01e87080780807027017e8080b4373638006808311cf00005880041cadc0003e436ffc004807ba7c0102080003b85151080ca0bf4fc02540845c1900022481300967ec018c080051b0bdb1c819e080118103c0c0801a0800c250f4c1c801e085fdb5000070805408004a903cf6880ac080058f004b30807e0800a1f03fbc4801e0800a813d5a68800c0cf1800048080006508000b30d9fb1000e28523c00a20800a1343c5108036080413f00041c808a0800679002ff0803408042070003a880060827bdb0003fc8020081d7bf000184806c96b2fc00760838a1f0001c8809608003ad0741848098100b1c041e0800f6700120083de0800125029b8c804a080149900e6b0804840c7200022,
  0x803f7d01a78480b40222cc001808079b70013a4802608032d10014e08100083d87d000120801a0ecb0400220801afb0555d88024088c0810000608030080007f1f0f80803e0803a6705b08480040803ae104cb24801a0800277024788806a0800095d693a480300808fc90002dc80185a2c94002a81eeb0000645f4d4005a080023b015db0802a080006108000df057a2d009e2e4b40009410ee58003c0800281006120802008378cb000320800c727ee80046080110b062b8c812208016e50d2928800c08143c30034a080a00808587001da0801e08018d10120b4801a08010b1238d90806408000ad0522d8806c46f3b000c858580000160800a8500e574803c08000e3ce40b4806208031d5006118806a0f389400540cf084001e01dee0009c31f6f8006c0800737009f3080120800097d99eb4801e08000f108004a901ce31008c08937800640800bc3060810802a0d75d40030080254b00972c802a0801159398c888222,
  0x2de0400440801f850291448028081bfd900012c80300800c5b4b6a5c80500429d4002a0809e8f001090800c08019970009e880c4080285100e8b08024c21b28002cd5d690001608085db001be480f008001010f2094800208075b9000940802a0cac41f00000481260809f3b001ba08114087daad00003881aa080007f06190480ae080038bbc82b8823e0802011009a448002a0296800040800827011ac080541dc8680318033f18004801ee280048080015d080017501bf790024b7de00001408002f9b132a88012109f94002a3aade000660c0038100000480164892280008080142f0090b880c60800ed51cbd1c800a04a6280008080955d0018e8805e08000e308001b701d58d00140801bd70079dc8094537c6c00140806641001d24807c3c1e84006c0809b7700135c806e0804e350305788312081af4028210000252088208318080048b7e23b0801604203c0012061ce0000208009550125bc804c,
  0x843ec100024c804a0800f5b001b50801e080affd00228480d00d398c0386119b28003c19b55000660809947008654801c9f2afc0048578db400685d97fc0528028bd4000a08005570f6cd880020808f450002bc80040803dcf000abc808a245a78003208000f10f34cc8024076cf4001608001c92c12d0803608017f3002004800e180a78009a032c7c00140811227000e2c803a080009d67aef88068081bfb5000ec88004080001712b40080064ac8bc0008080028d00628c804c0804f2d00230480380e57fc002e08005658e3c80805408000e9c19db880905526a8000c081d30b0005a0800c08bc26700001880060801093003aec807a081f6a50015b8800c0803ba70075508046081643900036c8020097d98b00001c803a08005110920d0805c0800eef0060c88130080015108001af0398e90516080da2900012c827e08d30fd000070800602401c000402b704005a0800f4f59b7e880320800133080036d03269d0004,
  0xc4b36400161a067000b40af5a800b601a52401780811b67002904802a0804c930021788062082642f00008c8052352ad0001e080007f9a7a9c800208073810078b08012af721c002401c754007008175130004ec80260823b85000838803c0800e9b06db40802a080195105b4b4802a08e8f9100003880280805c7d00235880140587e0005a02a02c004c0804325009d8c800c097dc400361b7cb000e40801e01001ea880e4080010f08001cf0300c1029608023271164d4835a02daa0012a08fcf400f008000d308008e1016435010a08040eb00c4e88042082467700026c8012080026b0296b0804009fb7000266fe97400040fc63c002c081fe130010648036079fe8002853c868006e03c274005a01bbf8000c9d6f60001271c8cc00880800acf007674803e048fd0007cb5a4a8004208000fb0814d4800c10000115d270c804e8f0e80004e,
  0x80654b0009108082093714700003c804411ec9c01720846fb1000060803e099f373000014802ab143d000a008013df00a530801a029dd4000a08030a300e9888138081de19000e88800e0bc4dc01780800293015a2c802a08007ed060c188056080089b024adc80dc08079d500573c8036080098500c67880120f69b400c652a6880086861b8400120803263014d988012090fac004604b5b800020800cbb002bfc801208e9f9f000010801e0811e5d0003a480e80804229000564844c0804bb30078dc80ca08bba800bc08018b90c1fc0803c1a6dc80058385ff800b058e3080168a6b7b800220813c7b000bdc80484399140044080134f00322c803408074b7000924802008003c702cabc806637316800120c8dbc013c08000f10155dc8006087b87b0000308078080136d0db180802408000e9019ed880b610000e30ecda4850a080ae59001e6880ca08003375ffd3c80380ce324003c,
  0x169c9c002a0c86680016023e1400323028a800284bf97800020859ca100002c805a043a500024080017f012a4880586bbb4800420807e0100057c80061a3e9800321c1074000c02797400160cbb2000300801e17001080802601bdb400f4594c0c00ce08008f9050f5080460205bc0008028dcc00240805c470014a4805a08155d70003088022080011901f9d48750081202b001a0480f0080000b3daf0480121a7a500018684300001e3c1df4006208001c9069a00806608d80c000610000436e81f8804c0804273001050801486a4d8000603d054001208040f703894880060801039002adc801c7048a400021c7930002208043c7000cb480c2080179f010c58801e315e8c004e080019901c9308096080f047000154808e07345800140802345048c20840608002ab0800779005c4d001e02a5e8000c08000df0a99808038,
  0x2bff000041637e8001e080079d04e8c480a20a093800489e3cb8003c080155f0489c0806c0800eef0038b883fc080008908000c53ed4b10036ad931c007208008f58d5460808c08047bf003de8800acc53ac00240e811c000e0378100048080363b010900803c0823b93000a78800408007794f9c8080a80d48b0006e082857f0001b480160807bf101261882e202382c00ce09cef8007078cbe8001408003590062c0801e086535f0001cc80120800b0300e860805454ab080096509adc0034080305500141c81d0081833d00034c80f00805afb00199c8084085b4630000dc801c080016f0951fc80c20450a0003a08018d902484c8002689038002a0807e7900197c802e2b5048003602de34000e0801ddb001e1080180800989134b00801e121fcc00340800e5700282c8102027888001e0816fa9001cbc80020802da10008a881d20802b3f07056c80d230c690076a,
  0xa51a4001802046c00ba08177890000f080120802d1d001494800e0574d000940801ec515e0288014080b501000140808240949400025b9598005208000290603e4801a08000b3036560801c08020650072a8804a060e5c000cbda774005a0801a1700576880580a36f800841207b002ba08003ad13bde48486080123105d11081ec4b2fc8001c08079af001e00800c1939980032080090527aec4801e2f5d38001608004d503e52c803c080247d000b4c8054082b69300006c80481cd34c001405d41c000408d4c0f00008480420801069002e6880360806191007b9c8038043f1c001234fb28002a4a63d4001c080040f01bbf480aa0800e0900cec8800a01d3dc002ab4c3f000660800445005a24802041b40c00040800fa1018b94803c786e4c002c0808ecf00f57480520801b551aef3880180800a7b003c48803c080d8fb000fc080180802a6b04d0108020,
  0x391390004e08d5e4000a080014b8558a08086080a099005414811a0800dc71b626080400326a000060801fff009084800608005295e9cc880980849717000068801e08134ef0003448030080009d01afa4803c08016450657ac802201d040003608006110091748002120f7000f4d2301800cc0803bcb002e5080320804bf7001714805201cbd8007808016ed0027d8808a08009eb00696c802a02f0d0001e1ac5d400180a11fc001e05d1980018080044f1a1d38803c14922000780805c290009f0800e080aa830009ac808e08010c900f4c880180800eb9003d388096080518900dbcc8018080353b000edc80660813ceb0001208030080565d00bdc080f22f335400360e627002d608086d700b01480909bbc4c006a0800b23aea71080e60809a610004dc829e0800a8b00a4b8807e08000651acebc807a1cb878001202e61c000a832f20006c34bdc800200bf608000a,
  0x29cbc00640819cd30001ec801405d7cc00be149bf800060800a7b21116480300824e8100014480a4312e4400121605d00048476660004e042e3c0022082ebe3000840806c068058003219d4a4010e080266900dd98801e368e3c000c08001f75dfa3c80120443b00172080010d0407c48230083594700029c835208ab785000018803e02e56400600877ced000064805a04c928000a0d5a5c0008080e37d000464800c1deb4c000aa219f8002c070630003c0800f432b8008803c066a000022134b8c004208004630098b880b008004fd51e57880460800fe900e7cc81c405aa7c001e080e101000868806408027af000fc080060800d2b0046d48014080947b0011b48006080127d061880801008001a303c9608012080065b08006d3002c7d0092080013d6b15c8819608db07100003c80d2080040900d9f8800e3b09bc009a0800fd300355880aa08009f5005c5c83ea,
  0x43390c012c0ff28c0112080009d080060701fcf9000c080051b3850e080080803f4100f85080d6080ecdd001fd48038071ef4001e08162b3000478801e0808a5f0012748036083aa17000350800a098714100000c800807c75401d40800059080008b06927503e8080606b002964802a08035330018608008080035f398d5080d82e9420001008000c1016800806e08000a702dbcc800a082d919000690810e0802239056acc801808055b100cdbc8012050ee0000603321c005418105c019804b384001401adec000a18678000020800d01002504800c080d6400280bc61c002408059e300380480c20802947003b18801802c9c8001865d4b8001c08000a3020c108018185e800186be3e5400ce49f5e800f0080041924dfd881f60800f5301f50c810e080033d8fd15080326123c4002405a3bc003605f678005208f31c004eae1db80030080006108001510431e902a2,
  0x6e63600054bd1fd8002e22fb3c002a08011ef00475880200804513004d38801e0d7ffc0028058f1400c8b437e4015a02b458017c0800a63011300800a08004193fbb14805c01ce5c00520806929012090805a081b037000c8480a807c50c010e3fe31000c63515c4006e080371b0014c8803c1e5870001c049ba80108080007f08000c1028729017004b75800120810bd70003048034086d87700003c803e59c8a002dc0800ab500491880d60b8854002a449f58005402160000a808009e3002d30803208010a50d702c801e082737d0000d0801c08001751e44e8803693900c001a38c40800540bd11001487a7c0003c8da4530000408000d30800257074e09004208000a318fd448018c10a04005401b1bc0018080137b27030c8056c022d0005a9d624c0004080138b00651c803e57819801303d3cc80092,
  0x80015108004cf015f91003c08000df080052703595900803b4a1800f4069b700120080116907e630821c083ec800a294494c000c0800125080035502910d0044063cdc00600800f670c27d480420801f91000970805e0800b7b01c95c802008011a542a25c804608000c7019848807a08002dd1024348058080013304b744800e031288003a08342130001448062a91b900094023dd8019a298f6401ec0800b5d0447dc81da08007091242c880063588ec00e808041e700372c805602b9c000100801345026e2080aa08005651eacf4815402dc9c011c08002571a8cfc8006080107b4bcaa0801c08dd7cb00004880120800125080033d036b65006e0b664800160800035080029307140d000608003fd050b5080980801e3d001040802a080032b007dcc8028080545f00039c80021bae28001008000c10d26188044be5e30048a0801aad1b54cc8036080377f000bd0801210aeec0104032aec01362b10580074080044f0039708048,
  0x800ec300554880c00801733003ae882387d7ac800e02a4a9800420ecadc011e0800c070114a880fe0892ac00060838c0b0000d080580801537042f008002258704006c07092400460513a8000c08004a969e580802408387f10000788048080158f035538818c03081000cc08002f5059ce8806e303fc4000c3669ac002206d14000c80801cf30bb57080a008040eb000b7084e8080015d01132080220926dc001e0218a0000c080008908002a5055939000e08005b3225b0c80f6103880004802393000100941d0005c080144501f5b8800a08026dd03a1c4800e08057d100cbc88088080539500fe88801211c094000c09b06400b6080b3c50050b08010d6ccb0005412f948000608012fd032214800208003a17c4ea8805e0800a13015624802c08074e700244c801e01ae4801a808bc08300001881220809cc1000754817e146d4800085aa018001c,
  0x800e4b094b14804e0813481001c2880100818e290000a8804245066c001e081d04d0009488032029ef4000a0801931029d90806c020cb800780803833001128807ececc1c022808003f500623480b60802c770062b0814a03966403ee08001259b35e0801a080122b001924801c08004b10800829004315000208009a9004b70802808001071495e080f608739850000b4803002d084007a58e62000360821329000c7c8024d9789400940801433232104802002f06c0016bdd638001e0572f40060080094300321c811c033a1c00a0223c440174082f40d0000fc80383b692400960800e57256160817a02502403f625cd00008e0f1a1c009648c6480012080358d0130bc8026458008000a0b061c001254fd500014233828000408387d30001208012080002f1dbe24803e0931981000040802e080121d026a9c80664296180080ab6ab80078,
  0x384f8004c01e3f000c606b124041cd7d01c01b4080227f001b6c8026080426101ba88801ea26bcc004608001c107ad3080480808df50025808002081cf4b00028c804e0803f65000460801e080124707105c800419c914001a08004250800655003f9900b408004e1050500808208007550183e480b60b317001740800af30507c8806008006a163422880580801b4f01c30880020993e2f00001480160800b1500cfd8808a08005110345e480120813c2500015080360802c870b2b8481c408000f107798c80400817bcf00090c8002a013d80048081a9c90018b880301b4ce80442081937b0021fc80500801cc90e1d3480a00825caf0000b480303e6e8c00981bce0c00cc08ade61000034801070c3bc005c080018d0ff704802e08001f36ac8a8808408001a506f360804e1c14cc01280802fb305e2ac80e401b014004c08003b302e2b4800296005000ae69ca9c000409f294003c09559e900000c8038,
  0x22ec40012b2d4b800164e804c00bc08038c502707c801e08422f90001a8802a0800c253b1a7c803a0801a2d001800801a08107150029448028080116900195c80f2188788006c0802513052dc0806a084d6650000848558080efc300213c84040802d6100058c8012133130001808077e90003e080060a17a400600804cf1002aa4803c34b574003608014710015b0803408004190144d880020802b97005284801c01a2d40026080acab006ec0802e0804bb301740c806c080bcf300129c801e0442b000060800a930411b4808602b378006008001c9087ea88004081362700045080020217ac001c0807a57007d94803808038e300618480a60804dc9020c2880380800f67001a68809670df14004608010c9014730811c080ed5b000f588040080004f25bee88048080061f3b8d28804a01b7f400c40801855002db4815208004c110a5288018056878005842fd3800480d6158002a0800d2100fb64800e,
  0x47334024e08001850464988030080125f0347d8804608730c00b408025bd0005dc8264024c5402821e289800361f84a4005002ff8400160803cd1000d2080020a93fc00240800e8f0010ac80404aa93c00140802ce901aa5c801c0616d40012954d50004204031400120801a0300f76880200800eb902c8488024080263f00dca080d00801b2f001b0080140dfb98007808010e703fb48801e08000e50c665c808408007f704444480c696b998006610f8c4001e47da1000b80800209741ae081e6d8b01c05dc182bbc005a080058174dee8801403fac0003c080002b4def18803608ce23f000034804008001bb008c4c80e002eec400160cd2900006067854002a18ccf00038046060002e0800b570044f4803293c0e0005e0802e2d0015fc8014080010f08003290127f5003c081916b000b3c80781348fc000c08091c90002448018,
  0x22ba800360395c4001415a1d400580e20a40536036ba800120b5c240052138660000e084a779000044802463ce5c0006313670003406985800022532f400580802b99001974800c0787ec0026080399b00b1b0802e022464009c080124700192c805608000c102639080700800b99027f90801a33c89c002895cc7c0054080028d12c0e4802a080114737581080b008010250131508084080100f000e9881de598e54000208013d9026ba88082597bdc0012d3d880008a080cf9b0007d484ac0800d3d0e76f4800a60a200001e035844004a08006a3010070803c09f2a801189b65f8001e08030df016644800e08011f50b8430801269a58c002a0af8973000008801c861780003c0800ac1006e288012082f04b00008480021c1560004e17282c0084204d9c008a1e2d3800f608543c0094,
  0x6d69c00120803b81011440801815d5500028080511100f6c0801a17e3640022094774b0000188060080032902d9d88450bb72f800420802e070014648008080018d01408480cc0316cc000608015c5123a708010080069d3699908014079138004008149a70001c8803e081213f000f14801208150c10001d88160088e56d000078804e08012b5061be4801a08002b30837388058080004f080044304d8f9002602ca4c001606b190003e080040f003fdc801c026e5c00e60f4f30017a0800db72dc5bc805e08018130049e0802c08024bb00dc4880463d6194011022cbbc008a08231010006f88006080a729000f4c80e408046c900032c80120953300028080001d08002bd0b9a01000206a8bc03d601bed00006034b0c0012080066503096080240562680024a9e750001801f560005a03c864000e0813a2d0006d080160800cb300396c8048021c5400120806f3d000a50806c,
  0x81006f0002d880f00804a4100a178806c08009ef0020f080461594d4004e4efd68003603c894000e0800761a95860804c08075b900211880060ec07c00900800a8b4785cc803c0829e2700008480120564c0005a08126ef0000e4806c8cfa3c0032070990003a02a14400680285ac0016080364d0626a0806208049ab00c70c801052884c0054083ed070000548012080006b044d908018080051ba28100801e08021d700086480080842c7100028c806a39c9600122030d0c0172081720700037880680801337000c8880ba0802cb3017254802a0800059080038b06cb61003436e74800320803509001a4480ca08011830081c08078080a9d90017d080901097100024038b38039c021d5000061c392c005a351f90005610a57c00341a964c00500767a4008208a7d350000a8802602ef7c001e080134312f9d080160353ac002a093a9470000308026,
  0x8013912ccf6481d61491d0000694ea0401b4080081500bebc840e08001f7337ec0803c0824bc90007c8805c0800a6300595080120809133007b2c800c155c6c000a0834c0001285269c006020bd1c00380801a69012b84802205fc88002c0805c4d0003b0800c02e3b8005e0800b9919296c80367ea53000440223a8005abb2524030a08000250b634080c00800137063240813e0bfb8c002c080933d00019480a8080032b60fc34808408a8ebf00002c8096081c7b1000518837608018d700291c807436a8040006080254301a10880460800049080007f03e9f500200802b690a99e4800a0800833006be880060803167027abc8048080164f0f4254805011dab40016083ea310000c0800c08eca2900004880380804fa900ad988034080110b1901d080122c9cdc004808168cb0001448038874ab400107e1a0401f4080541100424c81c8080042508b5ec808218a29001b208240f700036480d2,
  0x8001af03d6148038279154002a08003f506d3d0803aaacb8c005c081a99f001e6480160a7dd8006e152224001c08007cd00378c801e0800277c126188008080080f03e7588046cba5c4003c392214012e022fd8005ac2c73400120800bb90023c0802e1c19040162d40fa0055e1bd89c01985dd824003e11eaa8001e08020e703d24c806601df30000a0800823003f9c800608000b31391108072080004304c614806e08005cb01c1f0801e081744f0023bc80f608007c9053548800a08036e30005dc801434e25c0012080275f0084b880780460a8000cd43140000cae4378003c0803e2f00f11080062ca9dc0112080156b0ce100809203782c0070041d0c001408028750006a4805a080071f0155e080220396e40014080015b111f4480540817b0f00061480cc080052f08570c8148425acc008c0809949004204803a026b9800ae,
  0x8024f501aff88010080397d00295884884f45780388080042d004ea8801405ef9000160d914c00263f84b80016080199903291c801e3320d000561b4fcc00d6a1e3c8001a080015d41af14800c0803023050854800c08004bd01aa6480940290c40032080002f21fb08803c080011508001fd02d111003019b4f0003cc62938000a331314002a039150003008221590000f0801808317ab0000c0801e281f4c00800803b59002164800c0800b5d00269c80d2080019108001b704bba9004c1396b00050183ad000908fb2d001d44f5ff8004c08a98ef00003086e03046f0001002a1b0000e08002e70082548004b3d8f400420800fad005268802408000e53ab4e08012082d3410006e4807e8007c0001e05df9c000208008530e9980801608008bd2700cc800c0822d11000174804e0a03e000421381140002082a3fd00066880120fc6a40040,
  0x915ba100002880ac0351f0003249d35c002408016f9265c6c8042019de0002808002a1009f908012096010900000c801a1719080006081d5d50000d4821c930524017a080028300a9c0801208029c3005dd4800a080020901e258800c024c30004410b9b800040800f7f217560800608003f5080059f00486d00500a0b2c001c0800fe900c2348024085f67d0001448026082430500092880521f75a4002401e2940078144d44014c08427df00007c80120a1d10004037c41000720ecc64000c100004fa13c7c8012080029508a8108284020b18029e080c8ef000624800811f404006c080404303e654804c08f8d4004e226350003e080b11f0001fc80d009d0b7b00000c804e01f6f8003008001a300b808802c33ec60000c211b38000414b1400038080c8030093708072076ccc00100802a650d7acc8062080f743001cb8805208003711200248026,
  0x2cd1c8001408005cf060e3080100800abd02469080861aca4c0034080f0a300288c800e15a3c001da080069d0635548018080142f01816c803a1dcec8001e080033b0071348050c8080c002a080327b0005f8800a0cc354005a411ab0000c0800b4700b7a8801802d40800320f937c0004281e2c000c08036e9010efc801e088c38003613a99400b005048c01a8080007f08002f9118bb5059670dae0028667187400180800b2d00270c803e0db2180022080799100612c806076d3c400025edfe000240819961000db8800c0e5d800054082a21d0000e880101fe1680008033db80034081598f000b4080023fc01c0030080018d038e3c804009c2f400061459b0004408012b90dd458800a3dbb04007e0805f35014f888062086bd430000a480820801607000c9081140800d2b0013f881b25974cc0312045ac0000c,
  0x8002b30056b4802a302ff0000c08024a1002b188034081fdd500021080120be1640012708258005a0800251006234801e080005902fd78800c080166f000a20802408008e97a92c8805a081c73300033c816e1354f8005a0802ae3003d44852e19570801b80882831000028809a0800f5b01c38c80a808a3b3500008480120715200032024e8c006c0804c8d003af4801804ca0c00122ff210001c080025f0a501880aa080059f03cb3c800c08aaac004808007d30148b4801e698aa0001008342f70000c0804a0817b85000ee4802a2d342800940907b0003ecd9034001c080013d01329c803285010801060800905002d9c803c08001af09dc1480ce080619301ca48826e080055104197c803e0773600498080036d2c42f081181872c0008a89175c002c0835f5d0000448024080031316478c802a8b91d8003c080143b01aa4080460806647001e3c803c1b4b6c0012,
  0x8001510800239066b210166c818ac00140ecd7c007e08092410004f0809009e9421000010820408013f301a7b88210082bf3700032880c00801c330a9b9881fe2a36c40064083e67d000054801e0e8f6800080813c99003ba8801e2d3a4c00520804a4500253880120236ac00483b3bec0018146fac00020c58f0005805aa20002402f298000e0804aef016504804008004c700390c803008000251e2bd4804805a9fc0026080097700eb0086e40803b45028538804c0dce600012080386500042c801809a44eb00000c806e04c4300010bd2f1000540808939000588801e09e3ac000208001b101b9e8800a08069e5020a9c809004e2ac000c293fc40078180002b10ebf480540842bc5000114808a08005bf0d75b080080bbb200148b360d0002a08000710945848008080524b02a6bc80426dd038001e098e3c00126030f800062d02a4003c,
  0x2e0984013e91d368014e080350901560c82401bee8c006667c770003208c70401f2020198016c0802eeb0048f080600800377d4c5b08032752e3400480802fab00b864802408000a708002d704fe450034028f1400120800481966d6880921345f4003030a7cc00300804e8b0029a480220806343013f8080c8080d3970005b0801c0801115004f68802005cbb8001c0717c0007e115be400060800ab50c9b888024232cb0000e01ad2c007e080205f0211d8818608024bb006e1481bc05f804019808a8b403220806ccb014a60819462db380048080335b001c4880540854c49000080801001cf2000180800b5d0524d080181b330000140801a690084e88078084f28006607d6a400340802c69083fac8002033b50001c8bdc5800840806485000330804e080201d0008dc802608017d5014bb8805e85725c01140802c170061448122,
  0x81755d0000a880480896f61000078806e0800137081d94806c05e334004663b598000e1dcb0400a808866c001808755c000405a48c00a20e8800000e02f89c006c6e543c003c0800977d21ccc804208000e556d4f0801e019de40016080356f01696880140800b1b2e29808012056b3c0028067914003808027190034cc81f80ddc24047a05f3c80276264ab4005404537400344ccdf4003c6fefdc001e063858001808004692d793880900fac98002408004551489b0801a08001af08009eb008d2d000a080b50f00043880441db360001e72a1bc00e808011812261f480180377dc002608071ad00ef78800c08001cf33740080227d439c002a08004cd0268688030080072700490880380803379000bd8803a0377f40030080571f00c06c800eba4c28003a08457c001e08027c50054a880660a950c00bc,
  0x9622e8001c080004f0319808032080340f00d6b4800a08f65c9000018800208d963d00004c80100802c0901a5a4801814a8c4006c1d2b0c00080800e9515c304809a080008b08002411a2ba900440800e1d068410801e0802417000754808a0e8e4000be0846aad00012c803e08065c50015f880fc9976f0068e0801c99005d9c80260862ea50000288018058738003c080015101ccc080185cde90002e097029d0000248012081ebe1000510804e080587300099c803002d06c00fc0802f11001b6c80480805fb30077ac801a08015c12b9448800608059570003dc801208015c5006c0880a6080c48700018c802408365d700006c800e01f6880072080034700a624806408000d3080033706672d00240801fe10008f480480806e150006cc80020800dfd026330809c753b98013c080888500d1408090080018528f1a085c408747950000d881200800757ac420880140e0b3000120803cdd00265c800a08003cb080050900688900a80800e091223b8803201fabc0046,
  0x839bbf00009c80240669fc0068dbe27c00540804fd9000c34800a080a135000270800c08002f90a30088012080015d080064901341d00bc183a940018084c5290000a481980855b9100023c865e0b0fa00012080015b080032b00b61d0036080010dc8a810800e080903100023c80041606a4005c0802309002164801c7b7ac400660da730003c080151f000d68803008094c3003e88800285e9c400120fc6d0008a08025ab020d8c806cc1d74c0082097ec000020801fe700328c8052080652f0015a880621aa8740082812130007a03b11c00420800f670851c8804c04f44000260806e8900f58480f63630c8019e1ed774047208005fb005c58815206471400282315ac00421cee700096d10fdc001808026f5004f5c80360800083036e288042751dc40006033288001a141af4001e473c6800d6080708d003f3c80180d2dbc010a,
  0x81d03b0002cc80a8158edc0006115b68004c08475d5000060804208046d301bc9c8026c513d0006619e6dc004808006a3002b4c801e3fc998009c07858000a00678c003420800cfb0078e480b601d7d0000408008dd008e98802c3e1f50001e5168a40070080024b029fac804aa1b9c0005e08009235ada7c80fc080321d00ce6480180800f4300b6f480241cce3c000802c9bc0030c7af9c005a10b170000a12017400445f197c005208007b51563f0800208013f303ff94806c08000f102cbdc800a08021950030c0802008011e7008180806c0463e800cc08015bb000fb0827c080127900278884320358fc0172059eb00012080a90700ac5c800c080a28b000ad4802c0802f2901aee48036080051b002d1080a8c11d800052093060d00000c80120800443210f48801211fcdc003603706800c62411ac002608028750b35708046,
  0x41d81c001e080010104698080320802f57003364801e3ce320001c1ac9b800241b5fa0005c07e428003c0823657000d7080520cbeec001e02043000b410c84804e00801d9f05b51883b60713a4001208001cd053768803605108c0024080039708ec348046080fb2f000cd8801a38588c00120800ce3132b0080d2019cac00340800137a01f6480780ac4dc00322128a0004e080648d000fd4800c0f8ec4003a08010fd130ba8806608000df03a9d4804e20c850002a0a067f100000c801e08001eb08006a30103810024080086913daa8803c080011b02ea4082ee08cd5fd00003c8140082075300033482da9af29000c608003b35f7a5c80420840c790000608096081b1670000cc80380bae8c001c2ddecc000e0ee0d0008893a860000c080011901105880140807dad000fa0802802ed1000020ba5a09000004803c0801ca5004b74806c080116f004e5c8054,
  0x208ec00060e4cc00036080253d000774801802328c006608021dd0792a8801811161800920800371075e5c807608009e304264880020c7e1ad000004805e04e16800ea08013c300923481c809cdb7300000c81b0080243d01a7848192080062b0052b08038080006108000674a360100360804a57000484800c076f24004608009eb094710801e083efef00009c80e47e308400d45527f4015a080d96d0013b0802c0803bb900d53880ea184b440006081b9910003388046080647500336c8026524380005a234c1c0028097a8a70000248026080080f35c5f080660804ce700d88c807646e76800cc23f6a00008080074b0030b08010023310013208000890ec46c83740803d91013294803c0800d13003c7480fa01c7880048080022336bc58827e0800b2d1e87a4800608019cf015da0816610000a70930cc80240800e59012d14805032b12400660b07200078080006b073870803c3c8ea8005e,
  0x83523400d2229b38032e080099b0960848132080074f00f528801208a3fd500005480025d1970006c16e998003c077c60000c084b509000118800a2a52ec00140803cb50156448018080161500113c801e0800c8902de208018071e70005a085edbd000044801e5a37400040080246b0045c080d80800239007590805483fbc800140688c00046083d5370003b4802a080edd7000120807401b0080568080481d00c4f880060800d0f005fdc803e04fee0002e08001750258248074079d44003008014cb09178c81f208002b3015388806c0e78c00036045c1c00280801e2515bc34807a03d25000241f4de8001808087cb01116880040dfb30001e84977400560801945015058801c08002330111f0802a0801231021fe4809c2aa56c00120800577343740803808030230489d08004080c36500073880e00bc15800420828caf0001b48006d76de800d6,
  0x3015400527653d800680803d730022a88018080134f0079e8803c0808d9b000400804c02a858005c0b419000580c0600033008032a704c9e0835a08a902d00006c81860217200044080010d015ce880a008b93e1000078802a0726e4001216512000500800049080004f1a590100520850d3700009c800295493800120802905055cac803014972c00480198440024080050b00bbb4805a099ba800400ec958003803ce48000c9a6640001e32bb94001619b948000808000a764c41880b202fb74005c08032cf003bec801e08003e501dc9080a2272cec0012202718000a08013d90491c4800e08011c30024f8800608059d101a1bc80840fa0c4004806bac40018080013701bf14805a0808423012a10801e080081505de8c80dc08000ad0fad4c824e08007bb0055408034041988000e0801f67012404801e08000bf47b9008010080337305dde08032,
  0x810d89004c34806a0ea94800d202f5bc002c0800709009a94803c0802f110aa084809a08025cf05cd9080c22a716c00280e805c00a20feb98047c0225e000c007cd20006091b9a0006606b0d400060866f1d0001d8802e080006103855c807e0802b8d00a410801208000a7024834801a0af075900000881a81385b801580c6c68001c080004f410fa0800c1d7b28006e05017400100801f850160ec80480800fa109117c8014080e471005834801203ffd0004608004ff411624802a0801459000e10801408042e3005488800c7489900006080b867003bb480160810d8100034887023bd6b4006e080025f0510f8801826c188005e0f4f2c0020080025928eb6c805a088d83b000088802e0802fe70026ac800808238370000c481603917dc001e62bdd000fe080f499000124801217ae9000105b5150001a2d9af400240add04000c,
  0x94ebdc003e08000d32bb83080e813ec60013206ff8400fe0800f67078f8080820800115080042d030f9d006e0340600082093a1401ac082634d00008c801c0801a6900174c800209685ab000028800c019bb0001c080ac3900ade8803e3ceb84004e1800005d9f42080040802c57000fa88102080432700435c807e0801d09005da8802008007cd00d0e880a808ad6b100003882dc13b9b00048080d29d0004c0802808294dd000090804208005d51afc048056019f40001c07ef78007e5f26a4003c04a904002a080adc30030c0804e025974002c08005ad795b148010091ddc00368c25c000b638ecdc0060080036d2ab2648162186650013008540e5000150821208009fd3fbd4c80de080067f040c9080400800dc90bd9f08018080033d426a208042080a12f006ce4802402d12c000eb0f278005e9fb4b40066076c50006e6615d4000a08001c110c980804a,
  0x8001cd09b7a88020dbee18006608007794adfec80c4080012517136c802c05bf3c03ca0822aa7000a38804a8bee2c000607a07800060800dff02114c803c7cd3b4001208049e500074080044d0e98006c0583e000180800595359a9081344081d8002e22e84c01940857e87000034802a656db0006c080082703e3f88010080ac09002ad880420800ef9089ba480ba05a780002a06623400960800727006600822809fed0000e0806e77005644813027d08c00026650900018025100008208095cf00123c801e4ca1c0012e235ec4006643fa98006a02e524023608b8a0300005880540801ef70036d08060081985900077080a80800853b03a20816e1c796c00960802d4300ea088004087204d0000908026080f455001a5480040db4ec00260804f630076d080281bdf200012080017f6e8b2480363ce850004410b188002e,
  0x808db5000c3080020800f4d0011fc8070080188500f33c8056080006d08002930e1dc10052028fbc00209a050401360800355080046300507101fe080363100800480fe0808333003ce88072838b5c03760802821000a6880181411c8002601c69c001208043ed0003b8800c0808c1d000eb0803a080bf7b004494810e080011504356080c227bcd40012082bde90000c8801608054df001ddc802a37ba38004a1f571c001601b288003209176c00fa3d356000d4a826a8007e409594005e6bcdc0004808001af03e3d0802c080254f06a3a8803c08fa439000020827621fae40222107cb0001216cbec0010080215f00513c805408006fb60ee5c801208001330695a08044080ddbf00015881ea0800035cfd34481b008002413e7114804e39f588003808002ab08002ef0298b900ee1e85440014535ce4000c362b540022184b7800de08000c702565c804e0804a5d02e3e0800c,
  0x80279500212c811808b7c290000248114081ae990010a4802a0800b57160068802608020e30b113480340801f0d000b4c8002080c25d0021408054081719d0001888036082ff4d0004cc8006080afcf000da080060fbc2400a0080025f9eb65c8038080028d15f3748016120d08001e080015d13218c804e080002b36bfa0c00c0805261005d188014080006703f920804e080038b003e6c805e080020b0a000882302fcf480126080033743579481304aea4c0386080077301691080189cd00000480800cf104321080820251ac00182b97dc001208003fb08b06880d808083b1001e1881a00360280040080008902dfa88042080594500324c800e340678002a08184f9001edc800a080026b06702080180362100042080eab90050dc803208009070c40b88040084872d0000a88060082e44500007880080800d4f00e55880460800c77126f3c8006486ba00008062dd0010207cf4c011808001a500b3c4803208016330209688154,
  0x4527c00ae1860a800060800409021ad48048080553d00267c80a2b9b788003608001cd0826ec808608013c30025c0803a0800b0301cc8c801841c15400260800cc706dfd0808e080038b00b4cc8012080ecad0008d0800612c2dc0002020f8000220985b4500000c800e080141b0122e080340bd49800d2082c6830004ec8140124e7c009a189060001a08053810069648046080006b0800241087961007a0807c0700707c817e0806f9d001350810421d2b80094216780044c39ea58002a08e334002208019cf010ad0800c74b2d80030080017b132af88002bd79b40018293014003a6cd2900026080281b05341c80300804faf00776c80220805dc70090c0806608019b518759c80140800aa9001e04802e080153d02e1d0803008001252db0708020081b77b0004108058080010f3e75a080660800017241cec814ccb0504010008000e580c274835629bc300150b34a9001e6,
  0x83e88100003c8096dc048800720812947000e1c80264735480016431bd4000638bbc000540809b590001c880960628d400240805f5d0004ec802c0800335080033d004a8d0132080269b004fd8809a0800e177281b482f404dd3c002639c8000010080293f00426080380800035045d308066130f34001e083f3d9000058801003808800a4052100013608020c3000eac83b69a4078002408005fb05f3e08010313740000e1d53b4000408002c5005184804e08000838d720080cc08001750b69588014085c53300004080180800c250111b0800c080349700eb788030021158000a080caed0090848036080210d093108805a08009a900513c807a08043c702009080420fd73c003a0800aab00ad888048080064d80f3b88032020fbc048c5e166c005408000ad05f07480280803f0d00135c802c0851b33000074805208004cf004e18806e08006d9004c84816266da98022608079f300603c800c,
  0x2d09540066080035f57d41080bc0767180004084aebd0003f0807408001df01d638806002133800120813b2b00041c802808621a300002481560801f850169f8804a08004c1015d3c80ac0800a2100198c80300839dd30000e480181ccb840092080155f21ea8884c608024b500b5a481ec08015bb04173c806e0802db3004bf8802a080385f006074809c2becec00720848b330000688006080023b114f7c801608003ad08003f50099010008602c50001c0f676800140811ec90007908088071b80007e080226703bc0480261e8b28003c081d8430014c0802808011a70030908020080079d01d2908018123d00000a0c05dc001802154c0050094c94000c080c853001acc802a0800c0b2f095081ea0c2f7c003e08b788f000020845a080360508421c802c07ed6c006c059a4c003c080055703e224806c089ebe50000f4802e421110000808002a1a6dcc0801e39856c00240ba32ad0000048034,
  0x100004f7b0d008156080100f0eb7bc80180803703005b248012059200006a0804289039f84807e1fde500078080094d0321c0803608001df01d64c800c080658d0004ec801e11c880000c08000df015b288030297a9800265644cc004211fa980004296a90002c544a180076080654b00891c80121ff03800742a23200010cd4c400026083b9bf00005c800a0a626000360f377400120800fad379a10801808116950004208072098e14009008014d500195c804408006a300350c803a08e0185000060809008007eb00b580803c08040210070c8807a0800c5b02ac8c86de080baaf0017d882280801a2f0040e88022052b6c0036080266506a5d880082efec8003408000112098e0801a080017f01adac807c0803335008bd4800205f6b0002e084db6f000294807214c9700042080100305b91480180801fd304584c805603c7300016599d3c00060800259069588801e,
  0x8a722b00001c805441cbdc06c60802e33009938806008028df0a0e68802207e6cc00124b5cd00032309b0c00120adda87000008800c0800dc911b0708016080080503216c802408004e12604cc805c08095ad00193c8058048e340002be57d0004e019934007801bb2c0034080042d1c0fd4805c2e463c0012080006570508080460970a400546596dc00420870b47000078804a0800161080018d018af501d40e75b4053e7c3d70008c76aa88004c08037d505c76080321b169c005208038d704a6e8809613ad240032080560f00053880420cd2d4003604f648003a080023b5c897480b6081447f001178804e3e27cc00040806a7b003a14800608001750800301014e3900120824b9b00108c805c0801f4b05fdac80221da0180042080159100594c800c066da4001a080199904a88880a272c7ac00d20801fa50009b0807848d28004c8099e1a900001081f8,
  0x87274001e03722000240ad3f80046a639ec003008008db006e4c800c080201101f8fc80180802acd00cdd4804a368d70003a38f004004e02934000060b8df40032026630002e2fafe4001215b8b0002a08022b700dc1480bc08027e3000d64801608931e1000078800c08177b50000c08024826848003c08015c11e4f808006054a1400322c17f0004c02a468000c0800d6913266080c608795d700003c803ec4f85800520800ed110274480da08026dd00680085bc084274b000078800c08024670042f080020800139021a7c8040080023b504e4c803c0baf84000c054894006e0800f5b00b68080ac491e3800420805345002cdc8006080015d080074b00e59900360358140002080061702c0d8800a180002f1e111c802c0809faf00032c80ae080028d089860800a07bf24002c96ddb4004e080003529c188800c6abc4000340924d1100004881d6,
  0xa638400060802c39000d48800a08000591cc4c480140800be11441dc800a0800a99016a58801208017d5023bd4802058a69c00540d4bf400a8080fb7d0003a480466c0ea0007a0313240036080062302570081ec08eba3900002881242050e002f6080033d08003550107fd01840228cc005c15e924020a080030501f8e0803a08001d3471d8c802608032cf0005208064082477b0001f88048080069d1235b8802a080089f001a64801a028e80004603dbfc0002080064d01897080280800907142620802c08003290168688028cc29b800263f35bc006a026bf800500805945023888801003cd6800240bd510000e022ffc00c408043af02ab34832020982402460802d890223a08016904a04005a72d980007e082975f00099c80300804a8702e944805a08015d700b070800c08076f10028c8801241697c00360800209018a0880621600e401ce09c080500000881e6,
  0x801b91000a2c8060080a1110057e4801476e6d4005e08001a30093008068165bb00036033fdc036608002a500969882c208072f5001ca4801a6259c0001008322000200807c7300f6a080b20cf59400202419b4001c08000df02f6ac801eb52228013408038650778a0815a080dbc70008dc801a08306f70002a8808e08018a706d7dc802a0a35d80042088a03700003c80140812aff00085c80d208308710000c8800475a1d000067ae734000c08108730001ec801499d98400420b1a60002808005db690570802c0724d8001c080134502b200802c119848001c0521d0006608009d939282c87e01dd60c023a1f3fb00012083753d000084800e03d910001e08075a1001afc803008005b300edbc803c0800eef0f193c80120e57f8005a08011c30039c48060023d9400040369cc004a883fa80046c92c4c0048080089b085b3c8014,
  0x562ac004608001bb017ca08084087558002608000fb1be5048012080990d00047882760280ac03a608759b9000090800c2e30f80012080377501b99c80080800683009524807008008bf8185a4800208009a30fa400804c320b6800540824de50000c08008161e90002810000176ea8a0803e0804625000ea4800a0800359075e1080500937977000010806a080096bb6b50c805408002930f8c1c80ce0801ee30007a8808a08e8bc00600800c2f02845c801e080e903000368801c11919000480800185073d40810a200000bafe40c80ea087748016e2c66540232080007108001b104b2e9002a0806f8500063c8038080060d56084c8108105b540316080007f080009702f839000e02cfe40016080079fb5bf3080201c4f5000660800e5900160c802208006d30b4180800c080095fcf8f2880844ff0200012034a9400120845e510002e8803208034e1003b84801604ec7800087a19b8000c0801cc90307a0805e,
  0x8001cf0303fc80120800a7f28ba68800c0800083049e90800c0802beb001008801e080317f00414c8036080136701d8b0802a02630400023e1a880010020ec8002c04be00003a0802ec100344480501339cc003464f554003e0800185016088807e08016af10d5c48052080061f048d38804e08af2b300003c8066080143b003f0080560ad044002e0803a5b00319880b012b588001c25266000380800373495910810c084ac80060540888027608001f7009c8482d606c78000e611161c0010097374003001d994002c01f5ec001008006230177e482960801da5028c3081a8083187d0000c080140807f5b00ccb88004080083f0045f0806611fae40002071cc0001c08050d5024a68805c0804289002570800c0a24d80028080201d037e18802c030830000a0806c73000ccc801a0800097078878809c080002908000bf596c3100b408beaf30000288016080cb650002048008,
  0x6528c006e1fc7e00048080032904e07080ac0800295056da8801208523bd0000b4805a1ad420002a094db4d00000c805608001e701562080ca08075fb000294800808006d30071a48028080470500b2748024082a95f000a448050080d48d000224800a0800cb308ec5081260802fed00075c800c322bfc0002084ccdf0003088010080018d54fca88162030294059c0801343037ef480361e54400010080020b00b3a0803c260f28004a0804b0d003a0480780a736c002a080042d0bb550812a0800a61066ad4804e082832d0001e080c60a52640006082bce500094880080803983001688805a1398c4003c49fcc4003008004d5009a4c8082241788004e08054b30006e4801803dd640008138364001e0801fff001310853a08000b303863c82e808014b7168194800cb12dec00280dbe4c006208092ab00026080e206bd9c000c020db40084080c5d7000d1480600a18bc0018,
  0x1aa180012081f9a300033c803c0a4694002008025f9001e8c806408023090014dc80320352f00118080000d08000c117124100ae09a94400ec06aa2c0070084c7b9000264807e0801a17104310800608093d700023484be1093b8002802cd78002a08009f51d568c800c1a3dcc00a80803541006c84800e9bea800018080010101be30803608006df39a444800a0f44d0006c0800059080009711a37900500806c5f004e9880120801fb503a39c801608006d901a658803008005110266b88078026d48002c08076030006a08030080707900be008028666b10002c080628d000628804e08024dd00386c80580801af30142bc80a272919800200800449d63b08805a056ce401780493a4018802d95c037208038d50015b08366024c0400181410d400160801fbb035d188030080132709a368800c0804ee900069080180ea120002c08088210006f8800c0801d410477708012251bfc0028,
  0x2fdac026a0801d8901ada0801c08043c700b478804ac43174008a0800acf012e008088d96950005ad1ab34007e080071f19fec0808c08029ab0007e8805a44f4ec001c0801163485d84802ab461c80042081741d000924802a023970006c698958002c0916c590000208028b5fbf0006203c7ac003ca084c4002891bb64000208003b9080900807c06b1180048,
]

theorem S0 : RSFrame.seg 52065372000000 52065372998750 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514501145414004545504554410450514511555554155154510414414510554514144514514515514514410415555551515514545554550414455545555555555155544515514554555555055555555454555510551554515455555551554454555515555554555555555555555555555515555555555455555555555555555555555555555555555555555555551555555555555555555555555555455455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065371991808 0x0 D0 7618 = true := by decide +kernel

theorem F : RSFrame.finOK 52065372000000 52065373000000 52065372998750 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514501145414004545504554410450514511555554155154510414414510554514144514514515514514410415555551515514545554550414455545555555555155544515514554555555055555555454555510551554515455555551554454555515555554555555555555555555555515555555555455555555555555555555555555555555555555555555551555555555555555555555555555455455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065372 * 1000000 ≤ n → n < 52065373 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065372000000 52065371991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065372 <= b) (hhi : b < 52065373) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065372 52065373 RSData.cov b hb hlo hhi
