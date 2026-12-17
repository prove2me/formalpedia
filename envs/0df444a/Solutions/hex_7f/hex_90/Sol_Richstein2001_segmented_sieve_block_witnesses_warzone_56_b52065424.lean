-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065424
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:38.119382+00:00
-- url     : https://prove2.me/submissions/97db9c7c-4ebc-4cf0-b5a2-42672811bf3b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065424. Every even n in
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
  0x28818000c6978900056080010136568c8016080b7cb000828810e05001c000808a837d000064800a75d2a80032b7299c000a0800e870366008026080ee4f0018f4800a0400e00056081117100068c80603d5e8c001218863000369ae11c001e02d35800428f5924000a0358b00144be48c800fc3608700258080136d014a6082a67e70140032452710004e0800d4f0065a480348a147c00420801f0d005a18806608000710800095025ced002009797c000a08005a704eee880da357f8c005a1a8ba000d208009a300a3fc808a25f6d80042036e74001805d76c0016022a88002c6708d0001e7893f4000608001f726bb28801c5d24900002055924001c08086cf012f9c802c08000c522b824800608085cd001d308042c0967c00361e45e000222206a400300801b2f011b5c9622,
  0x800665005f6c80d8752a1c008e20e1580108080b65f001f98800e2df8cc002401f634001212a910008e6749dc00e434635c00de218070003808000fb04664080d220b37c003408d985300005481e8218a04009a080052f0800565002f710008080363b0008e0800604670c00ac90f98400080a4b8400224522c8007a03f68c0370084f4ef00017480fe085b77d00009880220801163069fe4805601e2d801300cd968003c01c8f0006266538c0084126ae4001e6cbfa800760804c0700a71c80080371e40034173ff40062a8286000960804eb302ff2c80460805227005fb8800c080025f019b908084019c3800260e53940030ba379401320eebf800be080003d257c6483ec8b9c94037608002d7008e9880060801faf02493c801422522c005408015c102e1ec80100ff474002a,
  0x806d93014c9c8012080013715c0208034031428001a082e3f900095c80364b6ae800b206fb1c0176748f18002401d9c0009a3ba774005a6d3cf8001e080046901793480e0427d240114080b75500013482ec04a274003e40e2600028080175d011b5080061a23a400a2b6dfc0008008003f100e24080220a7afc002608001a508002ef026171003c01e3b800fa6af8b4009e091e3800220800bfb004cec80440892ad7000034819c085997700008482c60845ef90000988004081104d001d708048080009502a4e0800207b614002e08037610786008020080041908004d500dac101a2b23e6c0290080b9a100516480d6080020b080037700ae91000283e244000a1468380020080059f0f2998802a080567502528c8012080908b00022080700800be1004e00800608061c9004fec802c08144c10016dc802e08112910012c082c407fc680068080a64b0005d88028040e180032,
  0x7958dc0020080037700c8b48046080d8fb0016f8802c030ef0001e08f134000a080041b04cc80806c592848003c080028100c39080380800d795d6d40842a0ed18c046408021c701a5848016080188501033880680800ce51c7ae8805491f100000c08008bf01d3a8800a09fa740002040fd0000a0803631023664802403419400ae0807e350128e880e4080ab0d0002d0808a6a4db4003608004a90cfe708008080109d0017c080228badfc00087914bc0028084a7cd00008480080198ac0118080ae6b00030c802c02a6740058080275300089480080802f810037b480540870be900007480540806caf00058480900f7a2c001608331e50004c8802608a8a9900007c800a0800f4f010ea88012084e7c0624081a2eb0003cc80843afc44006c08068c5001b5480200802b3f0040e4803601d1100006052e34008a46a4d000300db470001e0801f5113f4fc8048,
  0x763590001e01fdc4002c08050b7003fdc8006059290007608003350cf354801e01a6b8000c1000059034530801808000c539006080069211d4003608583f700022880b00819963000f2880160439bc001a0801d4b000ae8800a203d5400aa2a2fc000100825600006080065300729c803208b2f51000050808403e978000a049bcc001208001a5cf2d3080720846265000414802c080580f01ed6480a60801159001b188014daf6c0001c21e62800300801c4b156558802c6b38d0014eacfb3c01eece0fc8002e3c879c000681e73000069a4a8400540800ed507686c824c0759fc02c66f8878013202225c002425e4c4009a8173680006088829500008480089b5cc4013e08021c101b9e0802898a030000c2d94f8002a0800d01005d2480740822f9d00132480840af0e4002a0a5b2000d6,
  0x802683004d70809001c7d0001e08008f9001bfc80ba081cdc30000c080d89d6770003819b4a000b282320c003e080004312fac0801608041150033e4801e39c0a8001e257e740060080010f066e348006080067f0e1990804a05572c001e0800685006f8080040805789000e5880328b0874004e10614800c6080fb750014d48006a014e00040080049d0164a080f23d2b9c003411469c030c080185500243c801a080061100b638807e3fcaac02580820ee7000be4837e080020b01d4e0801608006b902baac8026064418003c8194700046025b9c00540804813000714800c080833300582c8018080121f00f594803e080ff4d0004d8801c080711500e40080061200cc009e080010f040148801008131dd003d38802c080014b0380c0806c037078003a0812521001344804a08008293038e080160806cfd007fa4812208004fd440a5086d20802b7b05632480e42a142400ca,
  0x7b60c003e080d565003310800a088cfbf0000548044144b24001c138c24000e067b80022e01fd44021a08224b90011d0803c0206e800202aa358004e0a981c00a808005ab0117448022041ec800240801471005ac0801808003fd04b390806637293c0024080712101217480442262c4049208095bd00557080362bf04c006c3b806c005203e3b800328424f402a608031ff014b18803a080601100036c800c48e70c002a4743a800320806db100935c80c69fd828001c0806b75000ed0803e08001b11f12c48064080004308004eb0bb8b5000c083ae8b000204800c08286d300006c801ea9758000a808012310177308012080326b000a8c80182bc314000e1b7dc0002a2005e40076080913d003a808024080033b00d9688014080178d0045d08046081199b002dfc814010baf4028ebc0fd800a0080109d02a588801a080aa8d0018a482f2,
  0x802fe7001994805a08020ff00f430802202a204003e080102107ea908022080164f0031bc800808044450011ec802e0802c35001500802a04608c000c0809f610002dc807e08001bb009e888054080074f02a810802a17ec8c002c026abc004c0800481118a04801409c8bc02d608699ad0001b8801c0802987000ea0801808024dd004110801408293b70000988094080242900e2e0803c0802a0103f04880188ccbf800121cfadc00120800455bf9eb080bc59ba6801620800e6b1c781c816e0802b99001508800408000a70cb3d08062125a5c00a80807aa10010ac82ee0804aef00446080d80800737001f308088054ba0001e08080a50128f4803008531e30000cc801808184eb000cb4804e08013ff0017e8806c080008307c620802ad15c2c000808b3a9d00001c80540803df300ccdc803a0d4ee0001202f9ac00182a38dc002444a14400fe0573f801b40808c7b00d9e0810806255000d2,
  0x80049d427148802234caf401640802e7f057754853e080050b410fa08050080016f14b040805808005b3004590804a08008273d258c818416b4bc015c0a6177b00000c8002050758002a04794400280804bd9012924802008193ff0000ec80362cc098001808291650000f88048051e080006080080f4e479c800c0f16fc00461ed4280002a1d49c0028b2cdf4001e080356f01a508801e36d5cc002408695510001a481bc0714fc018c08000df08002c503b93506ba08004e10095a08026084df6f00017c8046049638000808017a5000aa8801e7aaf7c000a27016800560f979c004e080061197f4e08046063b4c003801d71c004c08008bf001dac80261d45800012080281b00346c813005a9fc001408007eb00a79c801c080035f01fdf4806608bfe01000030804e0800ef90f618c814c0ff46400360910f4500001080ccbbe54801c80800d2b00168884f2,
  0x8007d303df0484aa09292f5000038805a081e46100007c81da082b111000100802a080892300fa64800a0804de10009d88080080069d3b6f088016081a4b30003fc80a40800cb3001534805809efa2500000c80560807781014f988028080178d003738800608002571ea4f48038080004908000710e24b50016080063d009750804e0803f0d00cabc801e08021410012488014080249b02bd908004cdfd5800120800a21003ef4802a080089f9da3d0801208058970088bc8066080e7cd0002a0805a2267ac0180081f90d000abc81a608007cd5f23a084001450e00012095a99f000024803e0c62c0003cae30c8000405ea400132080028303a28480a808003fb041f0480060802b4f005b80801803a1d001340800b5170d488802a0803af30003c4803008042b50006a48022080003505f0708068087af47000020800605672c002408022e50156bc80480ed1dc0028080078d001e548074080008906f7248046272058002c080026901ab6080160800b5d24f54c8086,
  0x803c29001cfc8004081195300168c806c0801fd3000f6c801e022ae8000208002e332446c801c08003cb1bbb14803eb24420013e0803f6500a35480be196818006e08019b50356bc80ba0804f6d0019a8800c2a1c000004528d080054085a4a900021080240789480008068438000a07185c001208002ab0963c080143d862800487bfbf800120800313114d4c8030080015b3f076c803c080008b080014b02260d002216abc8006008005e703ea78805a0812c8f00017480b6acdfc80570aa735801b60800649a69ce4804696285000cc07b168004a0802ec1077ce48022b44aa0001e0811a5f0008f4808008021f10229fc806408016db0beadc800c0beb3c0062080aa170008c08004080018501afe8802c05c7e000700800049080025704d58100440800269020cf8805a0807d63001b64804608026ad069ee880fe03e4ec001c01caac00fc08005f34f95b4810a4b51e800de,
  0x8045f5006aec80560800859005b4881840800b995fe41080201483f0004e04640c0042080042502dfd08082113cf400ea0782e804ac08043f900074080c4039108002c0432200040644fa0000c08b968000801a258002a2180d40006088f17f0000288022080599f005dcc80420be410002005ca500078b828e0003a08003d1038f048012118ae8002a08004d5042dec805c086fbc50001848006080b9630026b0800a082cab90004d480600d718400381272bc000a08005b3009df880ea04d06400560815145002698808a097b7c00dc1a9184003e0802d4d0122508034080025768af48806e0801837005774801028df94005426da74000208000ad08001c127430100121f92f40016080160f0808b0801a0cc1b4005408002ef97d99c804608011a704399880c60802ae30b6bec803008a582700003c81881df47405f2080013980ee48801a,
  0x8333c50006bc8046065190003808000b3080020b014d21000a08005650d70dc8008084b03b00005c80107ab1640024080bf4d002bd4803e0259d8016e08069650006748088080033704a73c80120a7388002a28ffbc0014085d5c000419b5c4002414f7fc005a080843b0011e880686974380054131b30006c049c7800b408008ad14b6d080ac0800e1d06cfa880267a7934001627084000fc0806b9300c408806008bd7a30000788036084f8af000054801a0803e230005c88598395ad800421f869c002a468a20004408035d50299088078080094d3a592880162db4b4002a080010d080028d018be900804a4278005e04da3c005008000ad08003cb015b5d006002dc94002803fbc4000215ae9800167cfc8c005458563c000e02ec78002408322f7000340811e0800b1baadc54801e08002ab08006bb006079000e08021490125748126080006d9dc8a0802e,
  0x801f67001578801a080060d00562c837c8561c4006c08023bf05e7f480a2470f10006c08031090019c8805429db700008080026b029740800657bd74000609d62800820a8296500000c800808005951372b4800609e49800100801a11009bb88056080096b007a44822808512bd00002c815411285401c2081c27f0000c08038098a7000340800fbb05101880020815b2300010c807e08001f3015208800a08004250c528c80061e8388005020dea802d61bfae4010e080031d04b0a08066b4302c000608003fb07430880e215a70400420576c000480800a75002d30803206a6c4000a0e4e28000c01eae0005a11c64c0132081b911000528801408156a9000e60807202972c0010080031315f9b480d40804d29002c8c8028390354000c7c203c015208003a1046f88876008000612895d8803208001a50b6ef4803401fb84001a080101f0023a88006,
  0xa8480015c5f4438003e09dd06d000014806c0800773046724802e0c8808000e080654d01e8e4800c0805471018fec80c004b3740048561bec0054080cbff00025c809a0864f5d0000d88002728894005a080263b00e84080220c300c008608013810105708082080052f03fd7480500801633049e4c82a002db0c00220801d7b01b498800c2011b0000c080019102fa4880ba314a6c00020800c3101f36080285037f000cc081a4dd0004f8804e08001bb08002d7009f550236080092f002770801e4ed5ec0066610148006c094870004808000838cec40801c083e29f0000a8802c0beb700238040740001202802c000c25ddfc000e080007f08000f156aaa9009c4673f002341340d801fe080570100173c81121de4b8000c2a657000360800745264d5c80360cb5c8002c0802911000620801210f84c000a080135d00589880aa096083b000014805e,
  0xa93dc01a20800bb90abcf080562666cc01000809bf900096c804208032ad07d46080360800277011b8c8056080cd6300552880b80802f11002fe8815208b43c00600e84e4004c12d8fc00620826c39000298806a0800943265dc4819208002330299a0800e5325c400d8080044323521c806413949400aa3fa9a802149baed000140804c15008668803a08013d9001f2c80aa087c6f70000a0807073a5800032082eb6d00010c802a080006b2786388004080444b0024c0803e080554f00f10481123043e0001408118cf0017088030968af80012028a8c00540808b090014d480580c276c00de049620034208008bd001dac803e0c4ae0000a0335f4005408845770000548044080016701e37c803a10000710b85d8803e0803ffd001c94802843f79400421927c8000e02424400c6080002b08003730ac2b1004808008cb0701e08048044950000608002f906124c8082,
  0x9297cc00360800e270070e08056667c0c00180803f790005e480100806b5700024c801408737b100002c80164998f00044081085f0001e8802a06dd6c00167b832801160800871007ef4801c08004cd1b00548048085972f00012c801410e85c004e0800e5764ea7080540810007000158807e080705700037c81f8638edc00c4080098500249c8194080e27500038c801c08000a708000c50212650036080038b03ead881b2080250100078480645aaa4c041c08005ad00862480180811d8300487c800a031680004a034a9c00040807f3d009324800c080402b009a148018080017508001f703c84d00600816abf000144805608001af15e23080128bf06c00061dae00016e211b6402be08001d30800223016929005808002f95e5a388014080335b09119080640801529021228800c76419000e608c4a2d00004c8070102ec400608d4104000e1e2858002e0800773010e3c80d402846c019008021e904020c8098,
  0x7838ec002e4b23d0001803b3a0000c050e080032021b14007808037a3011d94809c690d0c000433351c00260800277117788800a26d45c000208003b903ea5080b80800751024d2080720a56e400260803dbb00181080c00801a11004a90802a42bf9c0004080014b026544807416cc840046080002f11d2a082908e4680019e08402fd000094823a0a40ac900001080220800ae737416c800c0f62340200645394003a080002f08000650d9801000e08025f70fdeec800a033930003608011631b01448002595a60003a0c1e24001a082739700009880460284f4004e79d730008c09e6773000008801003a008000608064210066cc82d8213bd4001c08006077bd02c801408018df08fe1c816808009f704def480fa0801b65100068801808001e70b9d78828408164c3002840824a080217d0006fc800e08002d721a0308040155c10002a0802c410008648018,
  0x80062b002c748048040d1401000802e79000504813a188708002e02091c012e0845ac1000230814e52746c017c08005ad00659c80e409cc2c00be233808000c080c1370049e080a808033cb0025b0802a0800313084edc802c08000f1a40cb4800408075eb0002ac80f00801acf00108c803e0a5740006409092bb00001880da08003b327eeac80600807d4d003f44801e0809f77009758805a08053b901e98c80e20800b2d0432f08128091f00028008005bf092400822408002cf005f98803c08248d10011c080288592f000de1b44dc015c08000fb180f0c80064995900032079bc4003a11539800300801fd30051188012080f25700051c80382da874005ad2ce30006008003a908003ad0043d10180080bd61000650800a08003551670ac800e0802cef00ac0080160802d1d001194800208000ad015f10804c08006c51702688084080038b447e1083863740e4015a08683f9000090812e2b2adc0174,
  0x3d4d84003008000e50178bc803c08064f700024c80188c5d04000208011270387588012294f74000a049080026c049268000c080102b4261d080ae045c5c01b003ed8c00d00c62c4000e0802149005a88801008001c10281e880b0080041b00779880240800a7501eaf0800a9888fc001e08002ef17700080300800359168ea080242ae44800240804f6700ab908012023cc400960800f31012cc0802a0804627007b84803e2227f000520a2715500000c80c2080edf70010d880f40a6020048808004cd79f490801c0800d0f003f48802a08007bb0f5ebc802409e6d6700000c809c08008536a8ffc80440802da901cce4802e2d13e0005c080085f00c1e880a802f1f800060801d1b013f84800a08044fb04ea38802c034e200034019c08001801bf4800cc08031c700501080180288000042094cc1d00000c8018080820700504c8012080004f2005088014117b00005a,
  0x801693000e4c842e080068300f370800405b968002c0800f29096010803c0be778002e05b794000e04cc600006072304007c131a0c0002024b080016052a4c006678c2a00072479db4006608002b3016e9080c8080047f1144a080044aa6a8006e080588d00146c8342080668b002818819e01ff1c00b2100002bc18018803e01c1b400820b31a8002a080010703a89c80f62df34800c6080c2a700528c80d425ef0400160697c8006607baa40026a9106000280802bbd0015f0802408007d31684c8802410038000f61980fc006e08d0b89000028806c0808b570009a0802e08e6ec0050470bdc00061d51c800180802291001558806a080023b3b16cc819e08050d50043688006083aad500029480180800fa30a7244801a022588000c0803a31000b5080b4037318001208003d71a5f5483ea223cd00076,
  0xd6598000659cb940090048f7c006c08529cf00010c8034052c44004423258c002ed326a8000c080006b080010113803100ae0801d9f000e94800608018b30390a8803008030a9031758804801a388000e0801c27000afc8030080b005000f1c802478fc4c004692b278003e063a4c00900802f2900055c804208a5b99000028801e08002b308008ef00579500ca080425b007ed880300338880032080006b08001a31bb5ad01ce08033ad00173880340832a950003f0802c080008302a338863c025c00013e3922dc00460802267069e588002082c26f0000c480060805c470002f8800a0801369007a94802a081ce7f00048080660826ee10002dc802409603c0026b724e0008e08004b100a62c802c0800de77226ec800408005cb0e5644809c080079f00474c8032080005904c07880420802d0700aa8c800a08000fb028f5080960827f91000294812e080132703da9882263f3abc022e058d40003e0800ad900446c801c,
  0x800f430365dc803c0800fb500192c801402a35c004e087315d0000508022080aa150027e4804a08000d31b89a88004128a3000aa086f44002a0803d0d00078880301c56e80006080027760486480340808dd30001a4802cb1499c00b404e4ac002e4fbd98005408001bb080050901a0d1003603155400540ceb74000c08007510718d480c208000bf01ac0080b80844c0900015083201d7cd00382048594005008005d1009cf4801e08003010055f080484cf06000102d36c0011c080148d1040988034526860001a0802ba5001bbc801616f7400048138c90004401b8380066080aa590023d480047e3b94004a080035f08003d10055410012080f0cb00071c806c0823ff900058480420827827000940802402ca38000a48f51c001208082b5006e408048152070004e08334850000e4809008108950019448062080a9a3000f50809a08022e1035ab486185b0764019a,
  0x80010d03f2f8809671a2440034080b729000654805409887400540803fbf04bcfc800e0802ce9048308806a08110870032c4800e0800e6b01afd88082180000d9bf78480780808c53003c8480922452f0007e0815f670000d480e40801471010514801ebcc030010608130910013bc868a347bb00006083118d000804803c021c84002c2e468c005a08002e30364408004080011b17200880ba0800067089c648042080003508002a50a65c100380807fb5000230801c24c9d80138025008001e08006f13977f4802609a96b1000020800c0805aa900bd38801e0839a1500015480704cb1bc005663adc0002408170e10000f8801edb3c5c009608025cf010250800a5f19cc006e0800dfd00e1e0809608008dd1d2b5c82080801b2501a574801e080268f0ca75880140a4c80010e0803e0f002dd48042080b07d000be08070048600000604a5d4023c0800107109f3c81c604e6f001da0a0283b00000c8018,
  0xdad540014bf3344007c80e49400440808f450002748046360d5000c6080055d0428c48018080080f0072cc804e0526c8005014fe7800120ba784002209eb50000e08072ef00068c80340273e400c8021d54024694ce50009c08007cf0162e880ca0801fe102001c803c08011e7001dc48026042ce0000404ff68002a1dc67c00743b39cc00fa08004cda7ec98800808079af0014f880be0800511042dd4805c0800e270841ac803a082296f000090801a08012df002eb48088087ffe50000b48014080463d00035c810808a79c021608083b1002ba8801608001912928cc806601afd0004257414c0048080003b09f4d4800c02cbbc00fc0dee4c0018080013900b4fc80cc08000fb080015d0ade2d009c08656d70000248090101c1c00140811d4d00180480060801279001e888046233d6c00500800e5d26aeb48036080da29004540801c0e20680008,
  0x80011903c44080104502a000780313b0030208129b500064c80c0046dfc00b2080006d1990088074080052923ab6082c408038d70034b8808a080019104bc44801207eca0001608cd97f00003c808001c0040028093615100000c800208037c9002260805801d430003208023d500608c8082181968000612f36c005408004a30820ec802a5eec0000785d1470012c080042d02e338806854246801441b716000a6232854005490d944007e80d3f00006080823300279c8018081a8b70011648006b2e828000c24813000260802dc500215c802207cf800078900810003c8123b8006c080025f087840800c05ce98003c0800409092070804a080002f08002650b029500060800ceb0674f080249fa948005208176b3001b9c803008005bf00bf0480860805f63000db880880800755100f6881340a8c4001ea026c7c0230080cd09000de48034,
  0x8003d1011204800a0cc19800020298ac00282e99bc00a8081b5c50017dc80743a14bc0024080189b0025ac805808001eb02b7f480aa080e1bf00067081ea869b14007e0800bb900a980802c0817761000c8880b208001c105184c80900800f07003c548054080110b47970c8002114fb801ea08a6eb50000b480d20b658000da080015b01feac80605e032400b401cba400060800119019208800c0800209010d80805808060bf001ef081200dd2b0000e08001b7080025905bae500165cfa78000e0346f400a608178e70003608102096981d00000c84ac080f0350011b480e208000c108000df1dd841020408006fb223d28804a04cc4c001c0a4eb7f00000c8006080169f0020a0801a08042cb00361c805e0808b09000330804a45a87c002a0802135000b4880181a7358000a08029f3019524802027ba8c000a08000610cdf50800e03916c00240199c40058081a7e50002f4800608073210051308008,
  0x3f589400725d8f9803580801307000f4880cc080045d0350d0800203320c001608000fb5363a0802a080bef3000edc80360800985001da0805a09851400140847659000044808e311e38001408023bf000a0080220803e1d0093b4804208018d7004f38802c1a16e0036a20499c001a09d7e6f0000088010080037107bb8880200962c801140804b6d001870803c738158009c0399a0015008014b705d70083840662d800340328b0000c63ff18001e0e29ec001e080069d00e7008012080438d002d0c80320800377010c8880160801d3901b3e48006578dc00014128c9800340800c61002610803c08027b30db378801e01ad3c0008080016f0ff5b4801c08008c306d1f4803802045c00a008000df080020b16ab15013208144c1002b2080440db78802bc043ce0000e01aa940070080085d0e880c80440c3f04003a0801247001e78803608002e7044c348080,
  0x68abd4000a0800593003a80803808004930800679003231003c08010a5048448802208160f1000174803e3b20b8001c0801565017e2080c00808dcb002760801208a15210000248230080074f1a7dc48006027190001e3981440012080cbd70001d0801608054a9031a7c805008019930021c48184080036d080039700d4dd04e01c76f4019e08001c914c220800e820774007c4f23e400320801c3d0034e8804c0800b65002430801e2f0d84002c3d7a140034083e76b0000e480180516b400203998ec0018ad5d0c001c2378f40024020d540036019c68004408021590017c080761d1b34000e0218a8002456779000f60404bc00360802a2f0005f88048359c38005a0802a8300240480301be3a400640802ee700726c8032080ec21001328800408a04db0000c08008043df000d60804177001fd4800e080059505411880fa12e07c004a0804e670224e08192,
  0x80099b05ee54800208bc3000460800abd010494801a384370001c160998002a08a4fef00003c805a044430000808016db02cfc0804018804000d408df580024085ed15000230815c39beb8001608089b300047480ea080ce2f001038829c082065d00116083c6080045d27d02481aa08020b1000b00804c080139f0018d8800e0803a4b0071e480100a682400360801d630057c0806808010390687508016080229d0007bc80200a62940048081ca7b000af4800408002e32ac4a4803c0803ba70004d4803c08027d10154ec800c04356c008408006c509dfec802608029f30c0a30805a3bddb4002a43e9b8001c0879f030000f080900923d0029a08000c521b934821e0800709216f4080d00800133010fe080663045b4003c04c224007809b97c03540800e2f0035f480321cd020001808001af0816708016021804004a080095500b4b0801808013ff022640806601a02c0030,
  0x80085300e3ac80020800061215b8880cc08006d900268080d60803aeb026d8480a22f7ab0002a0804bf7003e6480da9469e8001c0802c0f0ae0308014080040f0095188024087ecdf000020800a08015290019bc805401dbec002c9b7d0c0042155d68007202176c0012a468c0004001d3400090026d60021c083517100010883ba0803541007a6483b40800fb517acb4802c0801565059c248024080ecc3000154800cc51ed4000c1f80dc00102355b40018080121f04fa1c801a41d2c8000c080019119fd608048080201b0008f080124b19cc003a18efe8000c080007f08000c1035e21003c12c3a8004e03a23c00c608058970045c080b40811d310005e8808c4437400154080ee7b004158816a080160f16f6ac81620803119078e808042080093538011c802808007370056f480d208024cb0093a8844403fa80000c08d5cf1000018801408007616029c08030080134f006da08046,
  0x802303014b9880323baeec004602923800187a560800e40800edb001a40807a0802fcf03942480e80800cf70058a4801408000a701a23c804c080332f0031748036080786d01443080120bdf3c000c080ce15003c24818207b250001228000074f3e94c0280800ed513a0f484e20800167077a988114101a70000680c4ec003a0806859007bf08018081324100228080780800773001f5081460802813052fb48048047194007208039bb0016f0801058fe30000c06f2b800420800a3d2d2b74800e0800313028d6880b2088b96700003c805a1bf4e000622e62440036082b375000070802e08017410c342c804866498c016208008ad0027c080bc673d780048080535d008ac880be2c18c405eab1e9480022a6319400383baae400c404a7fc001206f58800320dd03c002a0886fd100013080420801ec7116534800c2e3c640016080240b02eea88036,
  0x8ea1e4000208006834b94d0801808013eb014ba0801e0430b4005e08000df0800463038ef9015c15f27000084f27a004780800191314e508044034148000c08019ab00d45080340802273005aa880680af808006608014e30024f4801808003fb00d90c80640800761003e04804a054bc0001608028c105cf9480d408018a701552480d008004550caf44800259d568000a082338f00042c8032091b72900001080780800fad02e4208012a367a4002a0210f8006a086e4fd00006c816808017d500ea6c800c080116903ca8c801e08005ab006bd08012317d6c005a08007cd033fd88002100a2c009a0800239460fe08032c8551c007251fb18004203154400060ecc480018328dd8004c67a3400284d9fc28002208012b509480c804a7df9e000b40f617801d408002f900f55082b6080738d000414801a98db90010e5b0b4400727fab300004,
  0x842ab100009080480800295044d60800e064a0c0010080064106b4b480080cb5cc003a08689710001e0803c08002e30138a880680801f1b00888882bc0825b3700006081c80803a15018e708008080094d0fd180800c0802dc707f738804039bb9800421b2d6c002a08000c71371f0804e01c50c017008008a5136124805aa882a00078078f1000de080056500475480f4378ec400b42040e4001a080019908003d702b571000c16215800240809991004370800c66a73800640806fbb00087080e0027e90001c0828a090003a88024080c3830003f08528064b60020c0804df900ac18801c01f1d0007802c2e00014032528001e07cf2400160800655002bb0804e08018d914213480de0807b710023e881020801cb5002bd4806826bfb4000616b9f80004080177b177930801a080103926d07c804e0800e17015d008006080bbed000164804e10a3f8000608194c3000344807c,
  0x8002b339b72080c673af5c019c080485b04a06480060800cf74b5af0801ec7eb4c001e08000b30915788072080040f0106a480560bac9800ca0800e8f00260480140f988c0042080480100902880720372dc00ee0800065077448827e71a9a4010e085e23700007080c408002230800409022e790006196554008c0af424000415dfbc00120800869035b08801e24d9bc0132080a511000c78800c080121f00e6a080320476e4000c0800727003a0480d09f630c000e05bfa80040080a52b000d0880d4021980005a09114f1000014801e080010d01b670821008011e7088e7080ea100018d01fef4815c080c4330011bc800a08005a700de3080300b64f0002c3ce848000c12a000009408000a30a564883f80910b8000408000714a27a080500801079018d408070084b97d0002a0805410000170c18d8801a08008e900eddc806a9984f0001401f108007053d348003c,
  0x8007790047e480423318e801f00857c11000258814408032a700ef7080360800293021744801a08022e10013d0801e0801e2b0fd144818a082a68b0000c0800e028024000a08391d50005d080440807aa1012ef881360400ec02c0247f7c007e08001d30c8e6080040810dff000e588018238ff8008408002ab298920802a080c95f000da48008788c3c0070080828100426c80745f7adc002e080004379d05880260763640012080006d1f826880b4072b00018008002cf04340080720801091001d14800a08072110004c88002080040765a6bc808a08077c500059080400800047080010fbeb6f10002080074fdbd64c80120804043004658805249aba4003008000a708000d303cf0d003008001150dabec803009fdd40002083635b00028080820800a6321d6bc8026080098f00c59082200802c1703a050803810ee800006068d34003a08005ad70fb0080620810d89000104814a08053db00ae38805808005ab02c3e881260803857002c1c81a6,
  0x41d084003e08045d901293880be3320c4009e0800065357a008328606390016e0258cc00420800679004dd080180437a000ec7e35d8000c053690000a39c1bc002063a49c00422dc5f8003004c418004204135400043635dc001a0804739003f8882760800269a5dab4823a32dc08009a0801af30f05c48014511b1c00060802f75077b10804ea2ac7c00160800e5d003dc880e4080340106b9a08078080025916f59080240809c0100ad88800c0800ddb026bb080123635f40032080e0d5000268800a08076b70082a48048080006708006b902f8150002080119b00c320808839a110005008c8f001560ecdc4026e3136680048080800b0002b8802426043000660800b650015248014080017500e4dc80b23d0248004408008e9001f3080ca08043bd00d58480f00889bdf00003c81165f35d000222a5f640002021ed80036,
  0x1818e800e40800af30014c0801608009fd1091f4801e08590930000788084080024b099ab0806211e9dc00340802ccb03648c809ea80c2801360844e8d00003c82a008474400740bccfc019c0860ed50000b4815c0802f4b07c0d480142504b400160805e57007cb0807233a1c40036080add1008dc0803e080438d01598c804e080107300153880220809a7500248480320800989069e00802a0888c5500001c800608004271a6c60801205994400cc080cf550053548034080015d0800493013aad0152583cd800f012d4a8000c098de0000a0800191080024b08dec5001a1fddf8008208005fb76c8fc8224080f001000484825e06e33000d80220600052149c64000206cc380064080663b007f50803c1f414800ae080b25b00276c80ea08000b5080015103055900ba081520300258c816808012af3719ac80ce0825a0f000bc880a69d083c000e23d580007e08000891f52d4800a09cf90001e,
  0x163168000c0800a9f0870d08168080043f0294e0810e114cec031e08010850af9d880760800595122ed480f208017f300723880a80853bcd0000e880400826fd5000768805a34b9240012147b7000180a79a0001e1bb7240012080063d52a100801e080091d7470b480066445980018080af7f000c48804208035b70030b480f608015650275b88062020324004c0800925004c448056080501b0033b0805e08002091fb57c8014081a6d7000a5480a00ce12400060800469d7d1e080060800683636bf480480814b390005ac8030b5fdc4002a991d1000260800a8580bd6c801e080059f1648d8801c060690000e78dec4034608005db016c3882ba08029bf00d7e481aa08073610002608030080003d080040714d40100100803ba5004fe0800c08001bb00a938800e081d4d10016ac806a08008db021b8880300e368800180800af1004ea88006080025105e974806862f39c01182c43b40044080010d08001eb016f1d0096,
  0x203d00006080d0a30031d4802408002bd005ae4802c082d3230001c48028080018d011694801a170240003a081969700039c803008012730133bc801808000252148fc801e0800071069180803608007cf01c7f481dc25c8ac001e08015bb00fc20843808000ad0288b080220825ec5000114800c08030cb001cd4805a031920005408016ed083508808a0705cc007e080e4170026b88054b8c140001a03b05400a0ac56e4016e08037a3007a7080383cc0800012068f14001608008ad0618f0802c0e2fa8001205339c001212c5f00048080946700b800812408001fd23c20881da08000f10450e4812c9538440002024e7800180800d55158ac880421a85ec00be08003b90f18d8808c0f0320003c080017f00a0288004172f2000063f87fc001208007bbb98d70801808093dd000180800808007130145f0808a080607900743c817e0826b190001e0806e09dabc001e,
  0x80249b01c47c802a08001b707d82080301371c0001813d130003c08032b301fe48803008004279052688014080c25d0036108034136f0801380b1768010a0800de70ac364800a080004906a3b080b401b64800800206a8005402c68002dc97af48016cbbd01000aaaddee40004080175d02931c803e01a81800240801d3f02459080120801c810644a480040800dcd042654800208a6e0001c08021dd02deb8801a31759c00be080158f0167e8803c084c9b10000c080d4080089f139c28800a1b6f840048080082707050c806e0800c9502e408804808001bb00afe881f2080efe1000d94822201bfe000340846b1700016880120cdd4c004202e890002403e8c8000e0efcfc000a028a880014272b7005560800a75067674800808013d9007514807e080c941004b88808a080703900fb24805208005bf00f6c0804a0801faf03abf4800608222df0004a08058,
  0x800cb901fe4080f60976d3d000014803442e364006e080aa810004d080060805a13012b8c807e3cb8b8000474bc8000680851f000424f12ac011e0802eb1000ed080f808004cd0b600082fe08009057a082c80660223f8002c022be000121c8134004c034a7c006e4337d8008e02bb9c0008ca48b4002408008cb00a2dc800a2136c000427275cc007a11c81801200801885125b88800a0800cb548de9c805a11e2c0003c080dbf7002238801e2c4e1c006e60c43000280800d810682e0802a5ee21c003e02f4b000760800c25002acc80927cbe80013c08003f503f5b8802c16339001360844063000144825a08069c50007308058daeaa0001a081e83f0016c480f6080124735b4c081f20800c893350bc800409807d500000c80386d67cc01bc0daa7c004c0800bc3008934808408032f9001374804408f0ec0028,
  0x80085900ba5881960800ad969b3dc80840803e110412bc809808108ad0001348196080002908000671b1009001e0801df9007c1480c824521c00848f03cc02bc080015d00dee480aa08400800dc0801d9f00429080bc544988007ea7347c001806032c00723c3da8003a1c1de400a817ee3c007a0216b0008e03fec400020801a2d0019908036080059f0067cc803627a97800e80800f2500c1c8804a0800fd3003c5c800408002ab85c8b480b608000e5100a60802e021cb4006c05478c004a05f1c8004608514f900006c8140082dbc008e08232a500039081fe09a46401d63d8ea800300800683002bd8805808006170072d882780804aef01afa8806408018e50615c080020819b230000bc801863b2cc00400806b8700465c80200835d7900016c80100824bf50000b4800c080042d0db7ec806c5e2054001e356880003c64e3a8003c080a7230024908068,
  0x1e722c0274080089f74d11480149296a4005a08010690020f880040d86600012080247f001044804e0800bcf00a320806654c474000c08008230172748018080077301035c80560800a7b012760801e4b383c000a0ff810005a28397404e60311100066080031d15dc2c804812ae84002608009e3511918806403f2a000140627c8000c10b520000644c11c005a02ebe00018124910006a086694006e1865800018bc54f0000a0778140012080db91003138800e0801ec1006fac82ec1bc05400ec0800b7b01caec80888249940026082a187000650804e080a6730070e4801622546800445e4a20007608082d50077ac80380802717000734817808001390f7044805424dfd4001a315038003602b07c00045464bc006e193a6800480800511855908805408007c308c4d080220800fef00f09c804a,
  0x80041913ba3880482ce728006c08005d1028c5080020800bf5005e24802aacdfa8004608002515af93c80021a2d080028080a76f0029e881080805f57005b38802a0804bbf000ec4800ea05c9800040800bcb002eb080d86d7c4000f008004e12195a0801ea5e0f40044080f8ff001e5c80b40802ae302adf480820800049080040703cc91006c080003b0514c88054080aee90019b0804208001fd05d17480f2080095f00789880ba080157d009e44808208013f90ebc5080fc08007f70070f880e6048f4400ae4973900112080520900045c801815aa34006e0800a63004e8080602f84c00330080081500cb6080d21e4094004c0801c1902c40c800c46e8c400480a285ab00000c80060801369370230801e08004fd035e4480200250dc002e0800e17004cc88020080099b0034588040098984b00001880540ae690000208000131086148004080f80b0015e4804e0a3c9800785017c80110037d7800c6,
  0x9f5a0000c080127d0023e8801810201800061f34c4002c082774b000e8c807c02865c001e080003d33bdc0806208001bb07cdbc805e28f5c000d80810601002c1082c0135d1002741da40802240807bc7001d60801647bcd400ba96e3400014080582b023518800640fe1c000a08002dd0278e880380805beb007e68802205f724002c081531d00011c803608002a10a5400805208007cd46ae2c8060080020b1a034c803e340de00082094f32100000c801e02b4a0006e0dd164003c099980b00001c80060807897000680801848ce30006a0b490c00860810a71000970803408001f7913a8880960671f400182ae2a400a217fb38006e0dd7d40046080003b08000591f3b01061a080280d000a9480701b282c0032042d780036080fc7900072480220bdf78002416e4b0000608086a501290c801a0800d2100677080180801dd7012ce08004,
  0x1a068002208005bf6542f4803045a53c019208036e3001f8082100800dc9037da0853a0800191097af4805c01bac40028027c0c00060866cd9000198800c10eb40000e4d063c00120802195009e80804e08001d3011c74c01c204bf4000c080122300684c803011e76400200804b4302c9fc8046080ee73000258803c08004450791d08020027130000c04659800060800565166444800a08004ebd0b49880446dd830004801ee60008e0d833c00320803ee10078208006055e4400422db8f000b4081a1a900033880d262f86c01f208001c9037f60815608006bb03d8bc8010080dc4900021c820609798801c25b78dc000628a64800780801145030158802808097d30031c88006080016101b15c803e080021d3be4b0802e0800d21201204801e080045500d4e880320802ea50049e48016057468007214e94400b01333dc001c08061b50033848036,
  0x80a0b5003d08802a080385f040fd48014080149900df4c80120a0dc8003a0800fd30140dc80080812f49003b5c80460805dc1000b8880060801fff002964800808004cd0451948042080268f0a76c880104db5d800060807835000474805c590bfc00347c2dbc001e0800283c04200807e024b94001e0808d37001248805a412f44005a080166901bc60804e0829c15000084805c080d1ff000c4480a803880c010806937406ba08008230036c8800413abb0000e035b6c003479f68c002446ee3400260800a5757ecf88034080007103bf10806208008ad275ffc800c297994005e021018001e080179509adf480380807771002bac807c0800b6501bb648086080285b0016d8804c108870000608003f10c09cc8018080045501c25480440538fc0006080008b5b1600805e03138c012e01c6e8001c08004a90255f0806c081316f00070880aa37f4ec000a0800059080016f2e5f910014,
  0x7a1cb800400802e07025a288014080c91f007ff0806008000c101df3080100ba090002a026e2c0006083d6270001b0800618efdc001a023f500012080095504c0dc804608001c104d040800e08006ad0021dc804208038cf0237e080c00800623137c20805a11a74c016c220a1c00860800e713230d882ca05aa5402141437e4000e072130000608001af08ec0c8004022b0c007a08026cb00318880700801fd30113e8801ab017e40006086db3500006880400a03f800b4037920002a08075f5000f3c804410d02c00222c928000f01448a0001e7687bc0050048cd400ac080277f003ec48012080a27d0006d8809601d3f400c0080052902672480ce080083346190082dccb00d8042a0196ec0032080074b00691080700800a6302a7b0804a826904002e0800049080008b1bb341000808002e7007af0802a342a24001208070cf0017088130,
  0x800c5f6ff6a88026999c9400ba08179f5001958807e02cb6400ca01cde8002608135a900044c803c9aa5c4005e0340380024122640003608510c5000264802408322ab00021c83b413560c000e14a54800a60c6bdc001a08736ff0000888004080015b01a580802c07fd9801663cefc402460800107150b10803808003a905dfe0811e4ef54c0032080c8530019c08006082368d0002e4800c080f8cb0004dc804e16a300007008008718d7aa0800c08003cb0588a88008031ef800160800e3500195c806c080033d01356c80421569f00020043670000c027818000c0800c9d05de0080300839d4f0001a0801208d8faf000014804e02282000600907ccb000020804e080040f0213ec80160800b5d6564a881d09ede980136083a94b00009c80a4080023b2214f4801c0800653b8dbd483f6082451b0011a080540807e2b013ea8802a25632c022e0a2d080038,
  0x80158f099a2080de09048c0008604424005808626ed000054804208004192d67e08012081acdd00024c80560a9ed0008808000c70561c087da0802f450045b480e40800943b22eac80422487c0004a080574d000afc8010460a34000208567cb000118801c080036d75d2908002080738d001b94801e080377f0615d0801654069c001a0803b810094108004078768006e0863ecb00002c80480800dff2f14cc801203d328001008fc853000048800e4a327c008a08655c3000028814849c6080078080467b0065288056a9d8c400ae08006ad457b40804c094a8800080800a6f00270880e228902c00d489155c00b4080007105a33482da0802f57000a508002080204700dcf48064080032b07dcc480080802a89008a5c805e080122b00d1b8802c38ed60000c0803ec5006ce8804826f4e800f608005fb05633c81f801d384005803968400ae08001f300e730805608002950c97848046,
  0xced96c010e0807f33000e70807409d74800be0885b4f0000e4804e085481d000030809808116dd001e20809a07e81c01500802335000d2c842208009fd0433d8815416f860021006cc00002c0891d8700003880220eda8c0036442c980014072a300006080ba2900124c8036086bd610000388028150228001a47029c002e0800265080039702a88900189feda800140806113000560800cc31388002a08050a100040c8042533d7002260376ec000cc4631400b6080bf33000860802e080a9c1004fa481daa84d7002600801d750065908040080110516497080620302fc003008002a1813b5c803c34f27400ae2cfc98010c080651101440081403cbd80006a61556400380803d2d00eb9c803c071b3c00543e27fc002e0a9140000602664c008c0800277a7aea48004080002b100004919c6ed001401cf7c00820907080024,
  0x8022f7000e408008080008b098ef080820278ac005a0800a638c80c880080801c4f02910880480802717010058800608000c5020b048084192c74001c0e163c00548b5bf40008080c01100053c811a1283e000342593c8000808001a5080049302709900161d8aac0006310470001e08327d3000654807a08302e3000340806615a12c006a08003c700aaa0802608020e30022cc80420825f3d0000d0805a08036350061248696083c9b300005080ae064684001835eeec0060026f9c008a081cb9b000470800a132b04000208001d302667880460877bf1000054804211a0a800620810c9f000704804cda12c4003808002dd028424800a03b628000c02d9900048083df2d00012080300800af304fc80806208006d900fd0c8028080a43b0005648012379b180024080177700930080300db960002064ed6000060804801000974805208022030425d0801e9faf2c0024,
  0x80079d03cd98800ed73a44003016ee2400580800a67006d74800c080041928ea1480840816f13002d848012080010144ae28804808261cd00058880720801aff00246c800208000c101ae0080700c9660001a080195b0009f4800a08009ad012258808c080175d00164085200800071080011b12318103980800287c16ab08016080648d005bbc80200805c2f0081d48006080092f007fa88090080043f2c6a38809a080103f10209c800e01f6b8003408000e308004c703bd01000608005cf0120fc806e069a280018146828004e0800f6b001ebc802a080fbe3002798801c08002510aee40801e02e0ec00488a1dac003003c324003c08032ed01230c801a08737690000f8804c08030910041d08014022e28011e02808c008a080019903f0a88054083a1b1000150801409be82500000880a02f797800b60800d2d2cbb4485a608003a9004b5080820800ed110433480540801c3d00267c800e08008bd9a4f38802e0b217c00900800c5f224ba48006,
  0x2397a80014249650004008024af00c4b0805a080605300a94480060aad30001808069c10002a0801a080364d0027dc80100801f990e1e4c825a083f1310002d8819608006f7002afc80e00a736c01a208072250062e8802a497d9c00fc0295bc001e080062f027360801a0811da70000dc805839cffc002a08001cd080022d017779006c2899500054023cb8000808002230068d8800409f3f0009208046d301e76c801c0800c0b1ce8f4802a01da60013e3bea64001a080017f0141d08006a375dc0012080009512e3c080420ad0e4001c0800b29030a14801a0800a81095450801808027c50ce5a080340800529004d2880ec05e420021608068c062a080438d001060800c0807dcb0006c8802849fde800380801a35001bf8804608000a303bb8c80120259080056128d1c0036080cf5f003bc0800c0269f8000c12b230000c01f77800043af4700084,
  0x8002e700804c802a08000f105d1b0813803edc0019802e7700008080a38700070080427f490c003a080038f094218810e053a9c0056080023300a7c0803424aba8000e03d6f400461520d0001805d000013803c4b0017a0800301025b6c803e0826423000e6080b4058e0800fc081c6930019c0817208002cf080035b00600d018c14ebfc00149e04ec004c0c4434004a0804a0f000490802808000c708001cd024421003e08067ab012304801208001b7061b80801e08016bd0010e480bab1f73000cc0e75a80004080009d01e6f0800cd23c1800740833913000050804046a0d0017083557000640801e49000be88020104d68003056caf8005208197c9000a5c815e675cb8001808029d70d82f88174100003d3a7050828e080d34b002bc4806c082a5e70002a480160a5f3000140dad5800300800df30c6a78803a13f34400aa081e4f30002808004,
  0x57168001e03aa64006e090dc89000020800408032c9001938803e1627e4005a031e5800103a09f80260082e975000088811a07579c0022080025708002b301425100747bb99800402a3dc800440804eb300772080520802f0b03e67c801a08066b5002b48815c06c7100022080008bc9702c8044026ee4003a0804919002d908042080260b00a52480300804e95000d44805a080e54b000108808c08001df0bbea08154da4318016408000a30190d080b40816b7d0000b88016134a0c005c071d8c01e608174d3000458828e08078dd0048c48058145d34000c080788500bc04804208165f7000270803c080d28b0005e8801a03062c00600800083080038f03193501422c2bc000060803f370011dc802a08002f52707e0802a081068d000edc8002108ef8009c08003cb0087508028080002b50b6808030080269b019b60805c086eaad00002880303fc958000a080690b00036c80420811c3b0007b08036,
  0x5078c800640800ab50038408050080006755b9a0807808013911312d0803c080063d002be880cc0803aa50018a080a80802a550013f0804608012c109c084812cd057ec003208015111b79d8800606a3e4002208028d9009be8800257b9b400960801b4f00321880180800529012e4880ca0e53bc006e6f911800de5a4174012a08007c9362bf880d451361000060b7d3ff00000480d804e64400c6086f137000068806a080025f0148448020080046901474480460803cdf00bce8804808045af0006a880d817bb18003240cd6c0126080019908d2d880a6080477100086480f608004c108005b3006061008008057770003a08030114a4000408d06c0005656cc1400d008002bd062a3c809038bac40138080281302ac8481760800851001f5882aa08005d5014b2c8044080017f014164801e860020002a0807ea700107c801e080001d2264b0803408007cf003c18804e080871f000294803e08016eb00eef0804c,
  0x800371170df48048095eab300001c82bc06ec3402640844f1700048c8018248874003e080094310c408801c0812a010002108002c42e44001e08015b5012e3080ea7151cc00720db728018a5311d400560800be9010a98807008001e708e2d8808009884800340801ad71cc410806e0800185013dbc80224714b0003c080254b000c1880ce080050bbed8548082080c839000d98802008001b1a01858804213b3a4002408003d7577654800a0801ce10e7dc8802608053b90038d480f008cf34900004c806a08001eb177fa880c2080f8b700253482b8080038b1899ec8208081abcf000084804208005e7297ff0802c04ea780088019c9800629f3154003008493f700035c801c0861e4000c04f43400360801a69154128807208079930058ec81e60410b8006808047870195e88004080201d01bde0801a0308ec0022080021d00cf488042080163d014b8c80980800115080016f0cb26500720cddb00024,
  0x800d790016d480360801e0b001848800e1af344004c07fe24003e080215f00c2d880125b8224006a08004fd018ae0804a091ba6900001c80dc07550400b074f6cc00b208009fd02a150811a08007bb0301d4809e0806ebf006020828c0803023002808800e0801b4101e124800c09a6b4001208e993300001080281e522001507e9d8000620316e40028080741b00032480121f858800080f4598002232d6b400780f8f4c0050465784004608070f9000c1881560802dc700215481d0080ea850023fc80600845161000074802808002870d646480620802d65000e98806683b21401fe08021c70d351082f8080003504c80080080952dd30000108078cd25000030080006108b420802801d5b00048080db25004140803008237730001e0808008069d3000ca0807208015833113cc802e7d706000366d268400aa08000497014e0800ab4ab84000c08e86c0038,
  0x24bee400280813a590003b4802c059834007cdaed4c0236028d80025e152834002e02e42800200633e8005208033fd01bcfc804a0800fbb164870800c142738004844a41800780802d7100ab0880340804bdd0374d081a408016eb01edc88032080566b00890c8054080ece700032c800a08001fd0b3c88802c08013870172d0810e10000d3060d54800a04710000e6212b3c00640800fb500a4dc800608000490a45208036080016704235480927aa5f000460563f4001e081a9ed00022880240800095080014b0b01c1003848bed0002acfb0cc001e08ddc0002e080864d000cfc80427a66a002e2080100304215c81aa0dd958001e097e38b00000c80021e40880004083cb03000180807404b208008a080026b016edc800c048db400d20801bc502e838805e29027400e00806bdb0005d480f652bee00114080eed5003ef8801c059a000006,
  0x8003fd0041f0803a01b3e4005c13d77400280800083027f24800e0486280006080015103d004800a08029bf0053e8831408024df03ac7083c408000e93c6c78803808029a7000818800a08021af0013bc8018080300d038b2c800601ea08001a0807bc0004080092f046134802c68f974001cab732c004e0801b3b061ec080b00800449034a60803008010731ff100803003aa200034080483d027e58810a0826ee700005c81c8283d74002208b5d2300003080060800133016a4c805a080024120a8d0801424761802c40800e210017e080d22373a4003a214b4800120802a55006eac800e615478001601cadc000608059570004b0801e08005ad008d54802651c38800b8080008b080011503187900740802fed002770824a08006a30035f4809c080013901799480360800c73638868802408000bf6c7d7080540bf77800ae0802225001b548024080509f02184c800817a964002409490ad00001c8060,
  0x8003a1015860801208038d5056e0c804c0800b5d00e6c4800e7da038000468730000300805213008520800211c50c0048080021d02b34c804c2786ac044408001e7007944809c0561cc001a08000bf080059502de8100100801fe1000d208014080235900084880760801e07007f14800e0802c93007090800c1ff318003a087052900006c8002050020000a080fc59003dd480680800551047c9c80be0803a79002ac081a61733240004c5f0340044049e74001e08059db0011d8808a08002e700fc1c80125448d001060800c9d1a313c8062080031300e0e084625b45dc005e0856f4b000060802408000490fbb08800e080034708004ff00a1ed0076080926b000210800614c064000e0801a7d0443a880e80995e27000018813a08052eb007b64800c020ef400400804aed00ea54800608003cb01a7c08008080038f0353f080964f4614004c1a334c007208044d703118880ce8a537402a408002f900ac4480aa,
  0x1d89800301739280062081545d0003bc80ae080696b00105880dc080b7f5005fd08098090da0018c31373800a80801591006ea88064034b30003269a4cc00a22ab81802e208000b50b9f2c801608012b50eac1880960800f9500c06c803e080c49d000a908078166640007e0800b570a25b4805208002e708004e100a321002a08002ef104904800608001cf0f4bc080e6087c29700005c817808002c500525c80060805b4b02983880120eb28400020dc730000402c3e800429fa6140012038b2000420802ccf002cac806008c1e1900003c80b60800dfd026bd0802e220d4c0098087f7cf00010480641ba40400a41e07fc0022082895d00033081320800515217d9482e808030cb019af480ec0adfb4004208000e901bd00802276ff8c0090080089ba82994801a08027c10056488030042e68003cc32e7001c024c930032c0843efd0003b88052230ea4001a,
  0x80009d04d13480d015e5bc002058a00c00b40801727000c9483be0dd89800c00800175069ca880620803af300b8fc81368807b8028a08027e300313c8154080856f00140480c008008bd0023dc801808021410078e480061d2a40003e81ce0c000a1f76d0002601983400720800827086c808006080bef900067c800a0c7560002c0801a2f00cef8802e0369fc005a6b46a8003ecbe5a4004811c37400b20801fe710111881ac5604500046081c5400a20800067080046304bde1003e08088f30034f481bc6d43fc033a02a22800440800de708f5f080a278f2fc0100080030100f294803c080065331905c804a080298308f42080303d514000580810817001950800c0805209007758801a3f6d54000c0e923c00347a3bd4001e0352f803120800827091fec803611f74800080800239053278801860324800464321440012,
  0x8009ef00c7088018500358006c0c2a60000e0813aed00034c800a081c4ab00009080bc01d1f8005a286e940034080064900264c804203c8e80080132f0800720802c41000734802e08010fd004e7880680c6ba8002808001a577e2d8801408189bf000170805a088ea4000c0800d030020cc8012415ca0001e08016a902162c80880806f1100ffcc805c092aba70000148054084f5a300038c800408000bf029b8c8024080055d1d06c4801e0819ce50010f8806c36d590007a08396050000448102814cb803cc7f93400040083d4cf0000c084ac58fb6800c60800f0d0022dc80120800e6b041fc8800a0808483006c0c80321f87400004beb4f80006080047f00b52c800c080032b5d3ccc80620800359011e90800408012791fb1c880240812b110016808002518eb4000a08007bb0033a8803e080290501d05c80100806ff500021c801e0805aa10004b0802a080e6d500069c80060386100002,
  0x597ac004c0223440062026cb0001e14ebc400280800dbd042084801409cfec002a5a1ce80016147dec00020807859002e28811871c6580068080050b0307b8800c08000bf01b260801e080353b033ff4805807df7c001e0803bc305f14880f208008a5395c74808e04c39800f80876c2b00011884600800061080007f030319000c08455d50000908140080032b5fab30802e0326dc00e008017b3000f34800c08025d9003e2c801012735c00200801dd709fee4801e047b60005808b83000182f73c0004e080f8b3001b3c804408003df00ab7c802806b09400aa0804c57011828817a08005cf0c04e48028080107b0385d480320be3d00040031050011a0800985a106ac8014dbf1cc000408356d100081c801e080035f0077d081042dbb2803c009142ad00003880e20805e8b00036c80360688c8003c154680005008005812e822080a00808a6d006420803c,
  0x5b29c4042a0806b8700456080200800f1701e020801602b7040008080bae3002474800c0e9abc0010080008b08000c11da89500720fed480006080023b0704048020809a8c002e08006cd00ca20810e0405e40002082cab90005008036075034002208072cb0005d0801e0800a5717630480900800b8d03c4a48066080024b00754883b00800ec300222880280808fad00a3c88072051bf4008018a89400ee080260f0a2768800c58b420005c0802b3300224880780199b8001e080058f0555348094088099500012c802a091440002608001670aa5b4804e0311f800644e2790007a080041b1c7a148040080468d005c7c800808014990085c481000803dc10073bc816406f92c03dc0800e27002acc8060080832d010e2480b608063770012208004318f18006008068ef0008e8809608000e50c7a4c80b6b7a40000646f451801d6270ea4000abeb2b8008414b4d00032,
  0x163828018c0f6130007c200658001a34f01c001e08003b900f93880049fe280001202c0dc002008079cf0002848006360dd000340802225004c08802a8ef89c0042080021d0c5df0805c09e0fa3000008800c0800185054400805e08005bf080cf4802c080016108002690283550010080008b7a3a0c8042023268000609d1ac016808002bd0519b4829408007550c3b7c85d6736e48001207bbf4009208001c913c85080060801c9900304c803a08268ab000c908008080007fa279c0801e080084109accc8012082aa9d00052080c0080008908002830438a1002aa473a40048080442300089c80820479b800122073840006080079d0c6af880020802273026c1480ea0748300012465044003a0cd578003608007579c0bdc827c43650c0008331a9c02642aae040022080017b033df88014080733d002a10804e1d78a40028080026503ae2480e634b78800a2,
  0x804ce10069588082085abf3000054800c08030a300182480025702a80006033e8400341a8c2c000808421e500034480160800a97013038801e7b438c00680800c111dbeac802811115c0090c56cc405d60800827009a2082280842b750002708050080bf6b002a5080100800761061350800e08009e31775e480360802e19001168803c03f2b00070081248b0000f08086081523b000994801e08002830057e8802e0b2d0400180800c951b7fa4803808002e3011d8c801e0c9ef0003453f5f80092048f1400160800ddb019578802a080f2ef0002dc802a0e75d0002c026968001608511af00012c80e00809c970041e48030181b1400600800f7f0027ac8024094075b00003480360547d8007ebef48c007c08040670006e48156160008011c081e6970002208168025190004008011d10625b0804a0b756c002808021d7058bb4833e17f5f0002a080d4590003dc814a,
  0x80059f009568802213bfe400660226c800cc080003b08006d304314100060eef5c002057878c006408004cf010ca4806074bca4007401b2cc006a08004c110ce30800c01f8480020080dfc30003b880423033ec0034080068509ee2c8006086ac19000060800608002a591bf9c802c08026c30054d480242dbe04000a08270bb000120804208021350336e4800c58bffc003008005e708007ed002db500a4080188f1397cc804c08035c30042548048465dbc00920802e0d0239f080460aa22c000c28d28c0030aa0214000608001a308003fd0105010056080ab0d0011e4805e0800071080030104a329038c08001b101ee8084fe3c90ec001c0809b350004a4801a047df800060803a2b00a8ac801c0809a8b0055bc80605f22cc001409ace400100805ced000b04804808000b51529ac801e081ac47000c0080a8080100f05091080860288bc001804079c000c05bcfc00f40805111007ca4800e,
  0x809e3b00016c80a60c0af8009e0c6b88f000004801608023e305ea1080020801247001f948024081d839000fbc80ea260590000a067a94000c08002590065ac800e7248f800160facbc002a08001b108001fd011569001e080040f00b0c4803208000a30800269066cc900060800a75103c3481d2293b08018e080042500ef3c807e630940009601db34003c0803b7b006e6c8336080040f0077b08004085dc1d000108801e029184002c43516c005e04e97800c008081a700f91880080845c800069d6a5400821c8af8000c2e6620000c08006f12b2198801e0395c4001e08002a5020f70804808000952df480801408be2c7000068802e0470f4005002f74c003486210400987d57d400940818c9d00165c80c6080069d00fff0805a08001d300945c80b6082dd910000b082d609f98c03fc2b3984009c080033701d78c8024112894005208020e3016ea88020,
  0x80015d037ca88004084f28f000030803288e4f4002e0802c77002850806e0807e7d012b9c806c080195101f1848022080038f051fa8806208001d3023a8c804e080c5a10033288010080016701d9288006080144500ffb480ae0800a3102d030807e5fb284002c0b43740010080022d01abbc800c08002519bdcfc800208035ef0008e0806008001eb067a2080540800c0b0017d880180802527001238802e08008dd018a14800608016ed020ee0803e08014711712fc831208038c5000700809c0807b71000aa88130036618001a081816d0015d48012133510002e055d4c0018080045d01487480c60800a7bb31438809808004bd0e5ac8800a08098fb00b0ac8026086bbaf00002880221f491c00060835a4f000168800c08000e93b370080386090700144a6f228033a0202a401fa4a5160006a08002a5080044500a8fd000e1eabd0001e0800e8f06b9bc808828b5f40002080047f025220804c03d5480084876cc000fe,
  0x800463009f9c80120801aad003f008048080014b07f170802a08153e3001cbc804208004bd01c00880140accf000161f3e8400020801273000c40807608001cd0e36ac800e0801d87003878809a02700c005a3ca290004a26c57c00340584640044080920300c0a4801e08132af000dd0801e0805fe7001a2480460802285003a68808c7e88f001d8082c9f50003008704081546f0019288052080d2c7000684801455022c001693180000242a0cd8000c0800751018de0806e058e4c003c082a089000a548024080229d02014c800a080089b019950802c8b9e680066080bc83000c6480120803979000c38804c08005ad00855080540800761001f088008c807f8000408013ff04bab0801208000fb00fbac80f2081505f00053880a6080096b586074802ac405d8005619f3cc004037926c000808002b300efec80300da18c00e808000c503096c82a0051ec4043a0a4034300000880d8,
  0x1d07c007e08029a7070a888060197c88004e08001cd48540c80500803fbf00418480a6080063d00e160803808000c5080011501a3b1008206a6bc0008088c66f0000ac80240800f5311c83c801c08006f70529d48048188394004a088178008808001a310e468819a086a640012080432502b81080460831ff70000fc80aa0800823011750808a01999c007608959bd000030810841fee0002a08018550088bc800e1a8eb00040080125f036cf080300803aa9008d90804e0800ce3030504805c01e6f40058080661d00057c8002080005306d498801c341370000203997c0052180000b31f6988048080472304c548800e09b34b100001c80049d932c002a083286900042080600b72a0006e080026508c08c86fc080074b017d14804808006b906a8ec803c0805d4f003304801c0817b7f000324803c110f340084061f440008080986f00023c804608012bf002550800e15c2840016080f5db001ed88042,
  0x8000f10291c880040677700014198c38000a0688ec001403b7d4008208009a94e0f18807408047bf0092008040080009d080016f0217810044080ace10002a8802883236800260800edb200eb4803c08004c13f95d4804808006f700779c801e080146f006e788036083594b0002a4803a04ff08001aa1a39401f8080a72d0001e4801008012c100453c817c096725d00002c81240204cc015c0800ceb0039b4803c0803a1501cf2c80241189d40248109e1401bc3e1184013e0808c3900c7d880280804e9500b7488014795040001c0803835000918801e08016db03a1ac804808052eb008bec80360d0950004204329c00021a3c98008adbb9ec00520a3cb0004436cdd8004e0549040084080854b000b5480460800eb10053e8802008001a308002b30302a9019806f838015c265c9000280849ba90000608038ce81b0005807a0400510080009508006f1018121001e,
  0x8211c00122e50180012080050b2eb21c802c080fcc500052c803c08035bf0025fc80580800d1f0ae2f4808a080026901323081aa08000471eb28c840e1362c00014604288003408085a30018f0801a08016a90272cc803001fb14001087432c001a0800ce500fd48819c4876b0020a08001cd080023b015b7d00d82ac89400440c4dbc001e0801021003aa88006080132d088aec802e01f860002c036568001e0228d400304ba4fc00160805bb102d60080320800e3b19e9ec801e0800137066160803615580c0018440e64004e080201b00552880ca08161b3000864818c0801087233d2483a2036468005c36128000120801b730076b48172089178008c0aa9e0005e154d94000808016392bd324803c16bd54001e080014b4ffba0805a0810e650053d4804808012af0020ec80763ae5d00120165150000202b21400160800a8b0162c08074,
  0x9cd4f40054080277700c744801a0d7158020e080120d00c954801e05253000720e5224002c02a23c017e0dd838024ca5f24001380800935022bf0800808f743500004080b8080045d0101108038445e20005e080cbe90020ac800214c360001c080138b001bd880080956ee3000028814a11ab0c00220800f17026a00801208002ef060624803201e718005816fb48001408002770149608054083cd8d0000b8809a024ce400860ba0f8010c080003d080016103a021006c0801ec50b4318800c0800c9d02b890805c0c9e98009c6d87c00066095bfdb00001485820800cb500bf9080040802fa50463f88012025824000c08002a508003fb00627d002c6f7dbc002e022458005426c1f000140800b5700195881ce0815065000244817408018ad04b0f4800a0823b730003f08002080052f046aa48040080127d0035c4805613c5a0002e4cdcf400ea080d481006ff08012,
  0x80669b0004f48072080496d007498804805a2f8000a0801367001cd480360892ccb000048807e08133c7001734801e08017e1000f00800c080046900da5880480800ae545eda8801213f97400320268d0002a0c8dbc0184080c6dd001974807a08026ef02668081c802cdd000662d5d1c00580801d53000fb480a8080059f21ff24832c0800be900add482fa144668001cdb8760004e3bc2a4004208001f7087d8080060801d9f00218480260d24b8001808054490008a8802e08001d3007d1c80181b0204000208002bd103ce8801c080135d00387080020a205c005e3b6b5001b20813b7900093480a2291068005a4adf7400580802eeb000c9c808a5c4f900036039804003008013f900687c80840804b3b00204c80080565c400840801ae30b717c80100800e9b5303f480ae080c1190010388024701ca000300b8d40001806e2b000381d4820002e,
  0x45108007801d988000e08043e7005ccc802a19674800185d3f8800600829d800a053626800264c772c00e2080013300e2f8806208280e7000094800a08006651a5c50802408006b931249880680801c4f069838812c714c200634b55f18002613643c00060800a67020ce0803c0fcd180040080224b000d3880422b2bc4002408037a3018b64806e035c0000461bab0c00c6080031308004cd014e090060dbaf98001408000fb080016f0a270101900801b4f004f208006091a33b00003c80020b55d000d00800c250393f08026080044f0196fc808815d17c0146080cca70082288052b4eae4003c0801a2f0766a4801e0234f0005a0800d3d00a0d48014080090505dd6c800a08002391f9e00809e08009e31c960c830c3564d40370080247f00e93480020803b81055bf88016d8c05400080800035080021d047015005a25bda800c00806f0d002a98805e01c80c0038,
  0x801efd0009608032261d6c00549aa264016c0d4a3c03e00800f4d2141fc8018027734001208001eb2e32288006080034708007610076c5002a037988001e0801d8705ff3c80160800d4f0053a080980804f490047b080e24d22cc01c409553c017e080095502fb388018080202903aba8800615f81c003208dc68001e0815cd70004dc8058080a1750001bc806c08015670061448072036a20001a1d090c005a0807597009e4880220804e0b00426c801408023830757e4801c08005f3004c14806e080300d00558880b40b5f300066080a75700967c834c080038f01212c80a2033e280002028f940082080368b014e20803e08149e90004cc8024080133709d90480ee08007b5582d80853c0800b890c864880160801dc50db90c802ab9c928005608019db1bb5cc802e0806c9b000480801e32109c00142dfd1c002408001193346f48016080f92500349880140803ec5000f8080960801eef000d048106,
  0x817284002c0756bc00a80807d770017148114041a9403d802b66c002a08015d700196080101f4dc0001e0800c8302036480180710f4001a080069d288020804003966000a80326700008080042d0c10c0801cb4a698000c170d9000120801b5908b92c8096040620007208001d304f2e4800202b2680046c7269c001e0809ded000b7080305dce70001208015c5058b248090084dc7d00009c800608041110012c08020080297500770081b6080a65100033480fc083521300078481ba0bcad800540801b2503378080201b29c0000a481b9c004a08007ed01368880ea08020c300a1ec8004082e68d0001748008080e1770002e480ee0801369008df0800e070ebc00ac0803be102de0483f2411aa800040809221000630801a08013ff0026e4800a0201d8005408001eb080025704638101385dca5000300802f7d0056708024513f780014080017b05e8408010,
  0x80187100d3e0801801aa30022e3afbfc00aa0202400094091b180026080044500b9ec8034252eac004a0807efb0008b0800608021af0c68548036080221b051c08804e5ff284003001b314005a08005fb0846e8807c08013f90b87d08060080065b007350801e080017f332fac80488d97d4009857bc0c05a00802773021f8c81260836fe90001a8804018e20800060801c09099234800240d37800c00801f9903b008801008058b501a238800609a977300000c80260802881008ea0800a080132d01a2a4801407fcf4000c0801931210a4c806ca9c6f40034080080f02fba4801808003e5adbcbc806605d3900014042e780046080027708c85c80200800089080062301b1c500940828ad5000294807808118e500353480c26682c000beaaa09c0080bcceb401fc0800527049c8c80e008000b3037e4480ea6c08a8007c08ea40005005ba20003c083b28003a,
  0x80166f1d21dc8008081fedf000074804e2367e800547519100010080033b0121b08152080e2f30003bc829a120e98042c083e6000fc080026b0503f88060080008b02aff8803a081fd270002348066080015d0800511013a8900080800af1173c78800a080055100d71c8006446748004208032350398dc8012962250001e08c261d00006c8072227070006012657000420caadc001808059b102fab48014066674002808000df080027705202d000e08001bb4ff828807005ede8002622f00c0058198354001208b07830000488054080259f0d248080c618ca2c016a19dce0006a986094002008028bd0108c480120815ffb0001488024025ae000040b7fa8000c080ba79000780800803931000dc8ce608002008019791379c8816c02c1600504080024b00da28800608018fd004bfc800e01fb7000720ee2bc0012080028d00c2d880162e5864004e,
  0xe41dc035a0803a13010720809609545c001c080033d152bbc809ccb8404015e04f8e80126070834002808034f1027864802001c5ac0096080160901018080160423fc003e04a60800221d9d9c000c08002a50964ec800c080051b009c848044080346901b1fc804609885000361bf7440006a723f80026084d89700007c8022080013766dc98801408002090102e08034080325d00766880360805d17000c8480361879200204080109d00b1d883f2080068300486480462974c802f402b680004201ed5c0002024e6800060800fa72049d480240614840012162580008a080015d014c6c802808003c70301748036b9c9d0002c05a3f8002818d5d8000e08006a3006ee48102189cc800280800071080021d02e33900320808ca7007ea4800a2dd02000147eb9180046080028d06b9f4802c08008bf09332c800a084c00001e,
  0xa5a2c00c808a78405aa080463d004500806e83bc84002a0805a670077b0800c08004690eb6a88030081352b00048880a204f354000c1655fc0030707954000c080fb47002f9c803a08028130144f0801e0800a9f88c26c80240804d2f0002f4800c0800b1b00ad34800c0ac0d400140807e050064ac803a571d40000c1832280002288eec005e08150f700202880d408000c5045ec0801607edbc001e0807a4b000378803c071be0004e1df66400d402a10402f80800047080006b0bf8a500c6080af9f0010e083ea080061fa7217c80e608004e10ad50080d01f176000261169d4004c0805b4b023934800e080153d009fa080100805b9700e7c080240800407091cf88014080529d001450802a080e7e900248c802e0cb22000500801f7b00ae808006080b41700145c80280af2cc00b001d024001603bf58001a080a765001e1c803c080a3db0001dc8084080cb03001ff48228,
  0x8128050000c081c8080ec5d0003f0801ec4d3640002227f90004808469bd0002e0802401c1f8000a080007f0aaf3480562f97c800240807f3d00b63080120800851123fac80180329fc00d208004d500978880a67535c4003e164ef0000a080047f012a5c80841e80f4001208005ab007710800e06956c00180ac87400f48371a402f4186a2c0002046370059808000b5022bc080200800ac108ce00803008003f5004720801c08034d306fb58800808025b10016188048b76718000408005e7130a408050848260002808007eb0543f08038080594d006d60803006a70000660800139acbb248018080011b04216480220a0bc000021ab364003028d68c00460875f5b00003080240c68e8008a08001751abdf4802a08047990107a08008085057b0002f0802a02882c00042534dc00146bb7fc0034081eeff000744802c08018770104a480f4,
  0x8199ff000fd8801401a510003a089604009208025bd0177b880f64d7a040120080370704f52c802a3db5c800f41e32d0000e8e35f4001c080078d00c7ec80ccadb1c4001a0800bf50124d0800a0800089053fac80181b72fc000e080540d000fb0801e0800dd30035248100082169b00072c801a0800f672cede08148081bbd7001a1083cc080003521667883003a1388002c0800029080003b208de100f0107b40004608030b90010bc802a080003d06e160801408ddb80030051a780016094070100000c801493971c00c60809c4900aad8803c4418000042b7c40c0082080060700de18801a080743900e74c8004080036d01b9e480360a91700116080c0f1000bcc8052080004308000bf0777010020080e017000740805a081d771000afc801008265b50000b4809808085a3003ba4806603ef90003a409044001a080467f000508803c081ec5f000430807808080ab010b20821408117d1001c9884bc,
  0x132a44009c3843fc000e0801d5d01efb8803a180001d73b78c80240800c61033894801a082f77f0002c88022080059900404480860802e79035618805208007c906225c80141c0d0c0100d9a90403f6203430009e90d28c0060821584000a8929e0005c1484f800f408003f5005c40806c080164505182883b4115800000c080103900d7e8806e0815bd1000d9c800608000c54b7900801808959000100803eb900063080860384bc002401ab4c005a080018501ef68804602430c00c80800a3d02267c802e080002b1d3f70806808002ef14de60802208005b3003e34801208025cd00403880500801931001a68807009b23802ae2c82a4000c4619b40022082cea50006c0801878ce10002c08004810366f8807006ac08005608005811d818480364d17c0035205a80401f80800233080033500969d0018080745d010344801e080037300f9c08048080009d080010f017df1003c,
  0x8007b54b7f40804e080275302743480b838ecec0006080ac63000ca8805a08005290042cc80440807e9b00d04c80400807a9b00a5e4802ad87b1800321b221c0022080044307fd108038195f80001eb6e034001001f11c00122fd900000261a65c000a611b3800aa0292ac00222eeb1000860800827008ce48340ac4e14012c087e11300003c8026080042d00e020801e9e48ec004208005031d8220800a12d224003846d8f4005208026b3060a088032080464500f95c807817c2fc008808000c708001af01f08d014416be4c007ab36b28000a0d9e6c000608001b13f1a888044080294700b8308042082e9270000d48018090a3c00281bbfc40014438bfc023e0802f75003cd880f8082f8bd000a2880b407049001ce1da3a403a808602db00002c804208002cf0367c080040801733019038800c0806ff7000d20804a0c499c0028,
  0x800337005988805044bfd8003608141290000ec800a1497d80014080358d0004f080545e62280010664908000610ec6c003c080091d0209048002050c2000100818b57000fc080480800de50197d080121304dc00e608001012096c08052087703500003c801804827c004a08322810000b881260c2e24026e062190039e0800ce30511e48022080074f0abab0809e56f72c001c1a44ec008c08093ef0110e480220800097088e6080b0054380005e05f79c001e067488000842da48004620dffc0014042944001c08091d90097a48014081578700274c803a08001c10093f080cc0800095037a88807e87267c003e1e7c60000a080083315b454805c2f94d400240b8a5c003608003a131de6080664f91a4005a0808fad0003a0826a093e43d00001c81de080001323e470815e27b12c005e08014592964d88384133e300008,
  0x8005d11dfb0880b02a45f800e26ed12c00aa0805aef020750845603ad240414029a8c002e08006170115e0807e080015d076c8c800e080207d000728801c02c73000260800a8b0074548016080014b0865f88066080008b1f3b0c80320804e9b0047d8804214b3c400520815aeb000c0080080805227009dd08028081c0c90005a0800235b57c002e391740011406a4b8000e1a4f5c0004848cf4001208011814afb50800c0802ccb007098802a08091130033e4807808029bf0048548012025c50000821b740003a08335e3000084814c39f8b400b4081f1d700008c803a0800d87002a78803602e3440006a4cb2000060813caf0039b48062080017f050f3080e25aa7f405b4857a4c00700805527018bdc804801b57c0038b3f17400160803871003e58801e0801e0700918c800e0800047046880803608fdfb700001c8006196ac8004c08000a30179d0803c,
  0x4fdd002300796d00162080454903853481f2082711f0000f880c40802d9d00522082f00800071080010702170100289cdfb0004e08034c9000d44807402a07c001808010af00272c801008665e70000fc80180801d7d03b64c802c02b6e40016904848000808048ef002258807e0801c2d11916480a008007c951dc74800608098cf0005d0805a08297df0000e4800846808c0060080036d05ac1480240802467001ad4806a29f8b000780800125014640805408fb7b300001881f402a3b0001008039fb03f3908072125acc02660197e001440800eef361c2881f604811400680800b5100a7ec80062317d0008202055c00180395f4006e0800b9b003b80802a024554001208000c1040bb8804c08038dd000990807e0b697c005ac65340000c17eb78001205eac40002082b80002e10000293dc02cc0480448a400149f2cfc0046d03fe0000c,
  0x7a1d0803c6065e8c0168080098f011f94800e4781200024daeaa800360800a85025c64819e08202a5000110801646f6a400020800067080013d103a0100340410e8000808022870016e8803001e4d80004082e73f000660803608006fd04b87c805404df34005007d464002a085b9390000f8803004632801aea2e49c0182088318000a08015250187bc80c008046b1003bc4802c227d1400721841780028325d58000608008e100d65c80140c051b100000480b808005d11c1634830c859794031ac595d80012080062f1de4bc801e08012b50013d8801608014b11745dc8038080c119004dd48022085938000808087cb0016a88046072e340054cd4bec00080801e2f022bf48058080013300e6dc800e022d48000647dfec002a082db290006888006080095508959c805208000653bebd8801808013eb0442f8800e08658e100005c8084081a7e5000154800a,
  0x815607002610806c20b728004e0ac89c001407c4b4007024b1fc030c080015d00fbf480bc081c9f900068c809a0804ab10012f0803c02a858005c0945e77000020803a099cbcb00000c8032080610f000ec880303c6d88000c01b950003008002c503179080047830d800a80a2978006e08003cb0078c4800c81478400960ad6c8003c3494c0001e3cf79c004e08066970147c8801c51f9f0009e8b2dfc009a90c840018c08007bb171ca88024080015d985ce0805408005e7043638803e080008b08001a502bbed02c44f6abc01da35300000640857bef0000a880ba08021b5004a0480e608079070002c8800405bf5000020972040042066e680052156b1c003808055f30050a4803c0810e2b000214808ecc45c000a808031b10023108048081106b00186080680f775000dc0890aff00010880080800641ab60b8803a080043f0170ac819e,
  0x8000491045e0804408b208008e080010706780c800e19c820000a51f834001809b0c1900000c804208768bf000048805402faf00200080083f007750809a0643bc015808003e507af5c811e18cb7000380bc320000a14300400a80800a6f070854803091baa4000808006c500a4bc804c080b2c300033c802c08003df23636c8192080028100b7e8817e080015b5859fc81140819cc90018cc81bc0800f43004c14801208323870007088014acda50000c331208001c0800acf0b96408018080029502bdd08018080090501e4e080142ce3d8002a08048b90004c4804e025ad802ac0800c3100179081c20800f4d026b84803c72b7d4007ea50a18000a0a383c000c086258700003c800c08009fd9621cc801a08001cd196000800c0804bcb041c088040082017900037880061b411c00800800425024a2481b4357c9c039208f1d53000010802a01a20c000a080c29f0063d8800c,
  0x811d65000b04801e0800a630c0a80800c01fae800080829c0f000b188004061b9000540805a17009d38821e52266402bc080037100b4b4800c1f2f54007a0803e0f00f3388036080071f00662c805a432688013c01f65000920821ac700053c807208a2a5b00005881e408003f102c580819a0edbec001807ec8c002e0803a630006c08024080017508002f501162900ea08001c1051654801eb2c458002a72333c000e080079f503ab880cc080d42f0006a0802e7ca72400121d03a00026080041b720574800452a76c012c0806c05012b0480260806cb3011f7880d253386c003c2311fc03b83ee14c00140813bc1000e8480a6080006b08000832391790080050378020a08004430cf97c8034051bac00b6080812f00100081500800e8f00b720806408c4ded00007880300801885008988801ec2a15c007e01c500000608150a30017348080024314000420313c0066,
  0x80050908006a10059050060081d06b000cb480b0080062b13d14c805802f8ec00660805c8000610babc0072080529d0003d880120888c7300009c808a06c480005a08001bb84510c80b60808ab5006920800a034dac007a07a6a8001e080519703679c8004080be27005e44807e08003e508003f50151990032081178b00010c814e08082250002e88066080ca390064148072065aa8012805688801ccd94b80004a08d2289000034803608b0429000080809608000e505ad7c80280803c35008ff4803c0801db7006fb48036080089b12a6e08030080a1530003c0806c02ba28000e082f92d0004848010080380b0019748042062e38006e0800d8501ef348396080010d1c1d2080ee143bec012209bf0000b80342f00008062080000655ea0400220800b03001cb0804204125c000605c52000860804b0d00280c828e7e5f08019008002e3007ae8800893d438003a080189d020d24800c,
  0x1a6dc002a080010f01cf20805a020f9400b42eb9cc001402470c004e02bdc0002808065c50026d080860803a5b00043c800c85399c00180808cc50003648064061cbc00201f9d5c016615b718008404ca400008322c900028088ce0003608016d301a274808c245c8c001201b008001c0800e95052b00800c08030bf055cf8803e080134f00331c801c0801bef01622480a4081004000402e1dc000608002410800329031a590008b7ce9801fe08b898100009486960800779004b2080100b7d8000145748f8001e0800aab010b6480120800bcf002528800c08023a7000ee08046080001710000290b8c15003008011d7002334805c0800b0300262c801c080044f0127a4801e0800955003ac88002221b0c0010080035904c554800808007ed00ce9c802e407da80024134250002c08000470f9a28807e0800e1d60b7c480701b1644001e068b80001e,
  0x395bbc003604a940000e08036ad03f0748058c71dfc00120801ac9004b90802a0800a3900d32c80140802e79000c1c80280800047080010d0ef04d000c0a011a300000c80560804d9503f8c08010087f0f10000608008080009d210ef0800a08263a100009c80b0080f0bb0014e4809c0803ba50003f4827008064f700041c85ac09cd24000a08060f500061880123f61440074a5b71c01120678a8008c3f07d0003404e228002c08000b37e839080121022840028080076105bac4806c19ec540036aa33e80044080f90001666bf6400267e5ac8001208505e70001f4805e08b698001e08005570079d4802693aeb0003a33291c003008496ff0000e4803808560cb00004480a077cf6400bc08012312f509c80de5f72f8006a080aae90005dc8176814e980418cca1880062080526d02e70c808e08006fb1d8cf8804429d2e0000a08069490104dc806c,
  0x1b02400c008009590029dc804e0800397018c00805c4d6c08007216fdcc0064080027701a9f4804801ee4c000e0800ed1012e908036081645d000584803c441e44008806605400a4a6e75401b00800bc303578c806408003f503a4948158080677902055481a80800a9f54b43c805adb949803180800e57043c388078080c51d001338801e03800400080b2bd40036319900006a0800b5d2cea1c802074b864000a0801ab901c9088084082d54d0009f08032080303b01d504800628fba0001e4d4fbc0006084ea13000278808a83d34c001e04533800240ec7800028284df002fc0800edb0029a881f61973f400aa0806673004918800603631c00122da1c800041cc74001c8cb7e7002b40802d9d0011a88030129d1800367ffeec005a080cc0d002228801614efa4001e0802fab00066080083ddb700052,
  0x800a7b00a03880120800199c0ce9480f80384dc021c0a6414016c148ddc0012080cb630011a0802428dfb800380800161022198800a080275f00473480140801f8501a65480b2081a681001c08810a080049d37a374819e24e3080402081a25b0022ac803417fafc00120806dc30005e8800c057210008608017f305e0cc8076a4ca78004e47e9ec00140d4404002808015b5001824802a0e53b000560272840006080288103f8788042080005309905c800a01f4a0004e12a524007e08006d90054488018080028d00e7a8802016fb9800960800665a30c3c831e0800821d3187080220991017000024800c0454ec00429c8d30003c08b5d3f000078804e0886bed000024801a0801127002c18811872c288016e953e2c02520b3b680008021ad8003c8f4290002808018a7029ac080264bb6440048031a6c004619d9e8001e,
  0x801ad7007b3c801e0802ff9001e60803603549c00420800287073a7081d6b3a5fc028cc533ac003006dcbc00060800191024b4080aa0830e65000134805408001af08003fb02d545002a0818b3f0002308090071e70005a01f67c003a080042543e9d88048114138006e43f6e40028080181d007ac48006147120000e0822ccf00023c8012167f20002e0800a49076134802c0807b9b000afc80c60800d1f5fe4208144a0775801bc087911500002080400800ad90cc4e082540f1678009c8ba90000942fb6980002080240b004abc801008006110e9afc801e0802ab9000ca880a818000250bfc888024254820003808007c31f09f0800a080067f0099fc80c8080b8a500139c81c608021b50027c080720b399400a401def400a00c02940006080955d00031880203419a8004e08112a9001f1c805e080096b004230800c080358f0014888054081736f0007b08018206c40000c,
  0x807033016abc800a080f821000d208048080090501a37080420801e6d00177c801e7fb7b000600800b1b03cdb0803c01d41800260c25ac011ea8663000ec2b2ff8010093154800bc1ca900035e08006ad00378c8044080006b0351ac802aa4882800940801387007a40807801b63000ba08006fd0231b4800e08004e109cac080100807cf700426080065ca774003208046790045b08076081d15b000edc80020801231001040800c6b6ab8004e036e0c00123f4ca800b80800ab5005ad8802a0803f3d0008f48014b5b3ec002e080040f05b0e08062896fa4024a0800c110659e8819a08008697dbec48060baf194002201f530001a080b9470020bc82aa0802bcd01dfb880aa08017e106bdc4800a6f5520000203943c003a080454100b3e882ea080f1930002ec8054080cb29001124802e46b8d000062a9f9c001a0979f0002a106c0c0010,
  0x4cb30002a080002f080007f1946f501fe0800cb50015608576080227f07a274800204b49000240864580054097b4000120800f31002f44803a0810a03001728801a18a064001e9cf7880100080425304c8d880184772b80018039f1800420800a99130824800e55cc58001e036f7c000408006d333798c803821225400100801fa500aa04809608053230026588038083522b00084880de0894be500001c805a080028d08da5882a42f25f000d4097e2800d6081cc33000804815e280c0001c808005ab0627508076c7e5f4008608000d312cda8800a08019a3001d04800c0804fdb01cd1c803808001f301133c8016a34a90002a0801a93001e24808a1a28780230080c9170002188024075fe000781210f0019e08003a90211ac800a08005092311e0801e13babc017c080401b00394c80b208002330431e8802c0805675000ad0805409efa800100e9838001a,
  0x80022d01303883f015a63800840c0030002c080033d10f948804c0804087000f008174451db80038080d5df000238800c08070ed0014f0801e08005db0539e4801608001af008898800c1000017710850803008359ed00009080020822b8300007c8028a62ef40044b0d89c0064433b6c00ce08094450022d08024487aa8000a080b45b0010ec800808007edb92c8480060326c8000a080addb001614803c044e74003608037a90054008218080002908000711294d10606098b1650000148040080067f004494806e020e48001c05a630001a08020ef00102480e20801db303b148806208203090000bc802a0800fbb02902080041bbcb800202dcb480004080009d0800133530971001e081d9b700117c8036063fa8002a08266f90000b4805a8d4320003620322c000e0804ec102e868804616fee400140810cb7001ad4802a06a630002208006110afcec8038086bf27000064811a11c018001c,
  0x800a3d00b598803205a304002406cb8400640800e210012cc80b43ed69c002c080460300038c808808405fd00009c80fe5d11680006080138b0136fc801e16c7f00036b4fb44004c32d42c0002060338001624f8ac000203150800e20805cc900783c8062080e5a30003b08046036354016a08001f30480d0812c1cd5180070081978700010881b8080046902ea4880240800f59005060804c08a8b8700004880862f3cb4001608000b301419080440fb4f800821116540104080e791004804808e03cd20002c08003550060e88028080228500be388056080064d002b3480540b3a4400d802fc2400400909bbf000054801e06ef58004208020470fddf4803e08000c51bba6880489c1c48000a03363c00600800c11007e5480260805cc3000308806408001d3008b80806608c178d00003c809e63bbe8010003898800bc8438000094,
  0x82a66500039c801a0800355096d00800c0800425004358800a08404e90000b4806c08017e9008b5c800c87db9c004808024bb008b2c813e08023ef00dea881260ad8740008175bd40264089bd3700003480100801acf0012fc800c023db400480d0fbc007802415c009c08000c512d284804474dc34002808e1ac700002480140800fe9000fd480180802543000c14803008000c70800199017e9505700808aa30001ac801c0b9eec005a080025f436db8800e147fc4000a080420502be78800e08062dd0078bc8006081f62700011080240815f67000fc8802a1a768c004608020ab0afc9880200a11e0100000880360806e9500613c824a082d1210003188072080ee2100174c806e08021a100bf98807e1fc01c002208003d7ae3c7880ea080010f0517a4803e3a8938001c080035b00d32082d2081246d0022e482ce08da7e300006080300b568000140800305005c08801e08000fb032cbc803008001a501c2a4800a08447e50000d88018,
  0x95be4023e080069d003e70800c97c368002a080dfd500014480f208013eb1449e0819608003b305508c80081229a4007c09b2a400de080b0150094b0804e0800059106e84825801fdf40044080832d004f4c802a01f6e800100800f4d4ecfd8800c01c4d0001425ed880018a65b380024081bc71001a90803c02e478008a02a4840006d87628002208001cf00e97c822853c3ac003202a3a0000401cc08005408069c50003f080b6080023b020c748066a1532800061cc07c00420475e8004282b87400be0862f5f000168801405f14000725f1154007618c1b0017c0803f3b022408836c08027d100c0a080960801a2f03301c800408092ad00a7f480620807ce5014438800a086160900003c801208a090007a080004708006fd03c85d00a80268ac0028057234002a0800c2500313880125ed82c000c18db84000c,
  0x81df81000410823e08009f70186fc813a080042500e5a082e802249000be022a3400420960f27000030804205c7b4001a08c758001c08023f9001da0801a175ccc00a63d0fe0000c080356f0252188080030e0800121b7bec0136084f877000048801a083504b0002b4801e0a21f65000008804008079390013088084155b80002a0de57c01e6080007f08002650fa9e100cc6cb478007408005d1010ca0803408004fd0055c8826c5712a001b00809883004640813203e87c008e08052e50099c0817c35bc180004633fc00062021c4c00a00800fa301b0fc8012080002f080013d067f99003e08032170061dc8030082d73100006480040800d4f0359c4801208001f3074a30803e08296d10001648028080025f04dcf4801408058c700136c804208007510559d8809443ab5000382d2780004c3897a80002080300101b8748012088f4000a0080d03d006180807805f19001b2,
  0x8008a506457880204d8ee804b608035ef003efc800c4ddf8c001669f28800065e58dc00740801a0302e1cc80908189e400820802b7b04e960820a0e982c003e031270000608019fd024f4c80a663493800120800dd5001a1c80320803d21021290803a0801a510160bc8084280e0c0030080249b000fb48014080010d1314c4800c080156b001de480606e43640004080647500171c804e0811cc50002d081b80807ef10002808094093247f00001880d8086afc300010882d811c5b801eca3f0a0007611424c0002080451300ecb08018024700001e28fae4007805e5bc01a8080176300260480500800577057b548006c374980054030a10002401f1c8000c080022306c7f0801c0804f9100be6880b402c670001e2be0cc007a19b400000a10dde400120619380018c6c31800a2024f3c001a080013d17dd608168,
  0x80040f00c66c85a82b8ddc005a6174b00042080005908001074f94850006d027600060086060001c08001f3119fe8801a0804ccd000b9c80820803ae500063080c225d2b40006065d2000544dc468000478729000060a9fd5500000c80060802c93054b8880a801b7980014a342a000d8080015b24ccd0801608008ad0161348054080017f0ad66480c6aaccd000d806a1a000060804efb005b74801405ca4c001c08351e500006c80380822fe5000254801e1d91b800061013cc00b831140c009635f9a0018608002dd034c4482eab1c080004e080008905df4480120800da33e15c080e8080197900f15080d80800bcf0ed84081fa07d53400241a908c009a08006c504b5d0803001bb10001a08012af38c6cc8036080036d095a708030136910004062f1f0001403dee800d008028ed019f3880d4080f155000f80802808034d3001d708024,
  0x8011150014d080180800db700e82080080800373c1f7f08004198258001405c72000544f73a800228a03fc00060319f800540800ed50087c08042a8c3e40066cdeab00018080175d093fc0804a04a8dc002807d9dc0246080023b010590888804e3c000144933b8000408009351a49f08018080c91f0022e0801e155f64005c0806965008d5c80300806f79004d9c800608010af003a00804080d7800008d2aa500022094246500000c8054081090300204c803808004433d4704801806470c000a0801093280e30801802f5e00008082971900023080041829b800080224a8001208020c3007864804ebc565800220425dc001e01b97800b032db4800043b72d0000201fe340024084a2850000dc801208002a50bee2080340805d0500dae881ee088549b000044805808081af004a64807820dad400120803509080b388072,
  0x124d24003608046df03bc308066b197fc00041b888c00260801e950aa3308030080024108002e702d5f1008a5c1e8c007208028f700533880be08006a101b2048104080021d08f5b480b203039000300f8010004a2b810400941000013d887cc82ba9dda40021c48ef0801ae08020b90145bc801a08a06850000388022083141d000084800622fea8001a080cd1f000154802228f3b00024080148d05c4188012027f8400660801da505368880022650f4001208008150c57108034080044502adf8815e0e7e84006a081ae27001308806008b788003c080005908000fb0ae4e1005608002dd03e42c8054783eb40036080127d0016608018031df000f0184db00276080044900d9c483de0805ba30003c88048080af9f00203880101d2f680054100003508000610d87b1006c5f542800080e5ad80046cce5d4002608006fd0ca6d08004073a88000c08087a10001b08090,
  0x5e4cf4003c08199cf001434800602e6f8003e08024f50d513480420800be95bece8807210eca400600805a4d00032c805208005a7671880802008040b70101c080640800fd124b4a8841c08005f300c4c08234164188002a0932467000014803401e3cc00260437b000960800d3d15a504818a0801c451836f0802c0371f8006a085bb5f0002ac800e023e18001e080269f0f5c0c803cb2cc24001808218570005e48012080004317fd40801ca30fc8007805e1e8002a08157b700030c80841ebdcc003c08003d14a8b24800c0801639008064802414a5640012080399505a6c080380800df346a35081cc0812fe90004988102079bcc04f42e23f4002a0f2fd8002e0801025019284800e08000d30800233080b01002804d01000026c2074000a081f42f0001f8807e08008415ef524817a0801b59036828803c086a3000980800095039d00804607be94001e0808eab008ef8800e,
  0x80050b00928c806a09391bd000018801e16737c000e030050005808028d90030c080127f6be40018080a2c5005904800638a7e0001e0800a7f0155dc802a2b4a3000080524c0005208009c70175d4813e0800139016fe080988649d0001e0800ae532797c80660836f3500032880787a8048003a028e2400323918e000180d79f000820eced4003c5318dc00240800fd924c00c809847c38c013c2701bc052e0cf94801da09973f900000c800cb6d7bc000e0389c00006020b340054090d17900004c800a050e680014547cf000220807967014b44804a1d0e28001c08000d30362408002080061705d67c801201e20800ee09d2b4300000c800c08001f31dd774804408023450052348036712bb0008a080387d00404c807208001c112b2e8801808004c10179d880222601fc00120fee2000a44446880046,
  0x6f85880004080240b001230802608006bb0f2b4c80f023b5ac00960801eef0021888030081732d001b088004059e50014a082629f00063c803008009430020c4803e065f80004609e856300000c8036061f38002408004bd006240801a0804a03003afc8036080007f05bee0809c045bc800400803b8101f0f8803c058830002c3457a800040801837259110803c01b0180002083460d0000d4803a1e9660000c0806bbd01fa288024080017f03e1c08032080015d080067900a6cd00ae080ada5000400818608012790c36c4813e0800dd500d85880ca1d303400b40802ba9001044801808040b1006bf4801a0acbc7500000880ee0a94f40002b77fe8000a0e00ac041608001af0210988190080006d080007f142969003008bac4f000048805c0801c4b01324080480801597036a7080160802b6900a3ec80060805135037848802c08025ab0007a0802208825ef000024807e9aeba0002401eac800321d5394000c,
  0x452b2c032408587290002ac80320d8e1800060804e2b00031c8010080017b00f12c8050410d34004e08005171e59f0809636b47c000408003a103237c806c08001a304329c80141d7dc4000c0806c5f007d2c824408bc3a50000848048b48d6c0036080095f29b740801408001919664488052025d64010e080119b000ca88036082f4d700072c8140080878500406c801807540c0078445064002a08078070004d8801e08bcfe70000648078080007f0800089029aa5009a08032f3004cc8801a08000e51a0b9480be0800ce506f01881620800b1b143cac81a00a25887000014807c081611d00048c81140823d710004ec81260800d87529128801408060d90003d08040021b7000740507b800600aac080048030b4800a208478cf000034804c3dbef4000c0a1480b00000c804ed25c58005c3a47d0000608011fb33aed4802e0405a800264ed75404360800623169ef0817008003b9080051500d271000c,
  0x8052b10087a08064024a6800f805d3580066080a0f10045c4801e08000b3082460802208024290021e480140249c4001c72528c00480263340026080062301316080c00800a9707f1e081bc0fab5800160805a1700396c802c2bd5ac017a08003710386b081681ec2e000700411c000060803d7300dfd4804808002a5007614800807858c00182b2f9400be0800c91008028816401b260004e080032b00796c8042080017f04d38080aebb064c00520800eef0ab18080d20801c990340bc805a080748d00025880aa08019310021d48022045750001808031670007e0803c7f7b9800ea0800827078f9c813e0a98a802be080031312764481a4a0c674008c46f1140016b61e10004409e771d000008800c1c037000180b564000540801fb5062588802a080e55700014c8006086e153000028805e0be7f400060801f1b008f70809e02d55c0088,
  0x80118d4e5c5081080802ac500400081f2080163300677c809402ad14006e0802ccb0a796880d2b7113c001608bc8c9000018805c0315d00064080044f0d49588384080d433001740804e0804a1d003fe480120b8b0000620701ec0054807df4002e08001c101a0288066080003b1ed32c812c0847ef100003c80260807b3700ed38802a08001152eeeec803a0801db30111008188132a9000647e6dc8017a09ad2d700000c80667f6098006e09bc7d9000014801e5e5bf0009008001c10197f0812c047468002e088dceb00003c803e085400002408047230065a8800c0e61e0000a080138b0049d4801e450510005408000df0800107067c69004408002950b07a080a8165850007607dd54022202b0e00026154c54000a08003d104cec08006080e52500062480560800fe90040b8804ed2d3dc008208003c7009a9881c20a2975100000c83de08002cf00b808803c080c700008,
  0xa3c7c00280805cbd001f1480265dc2980010080083f0383b880065bfc4400b43180cc000e0809d5b00215880100817b5d000558807808259d3000888806e03ff1c0010287544005a0d3158002a352f7400b6a8f5680006118dd4001608013491b33f08008080a82b00230080280816d750004b0804e0ebefc001808001d30e2344818c08000d30984e484a6085bfc100008080840800fef002be8802a0801ca505810c80640801f9701914c800c51c594000e0800097080026b03bca90016080184313ba8c80200804121004ebc80480800b2d02473c80e2080017508002390416b900440a95a0005408009430019d8801208de57500001480c62ed33801cc274cb0003c080021d00763880320806b5f00277c802e080032b00a24880240801f4b018150803c01f248007a063afc00660800eb904a2a8801010000477103b8800e080060d0071bc800608005cf9371f0808408024fb003ab88034080422f0004808038,
  0x80b27b0001ec803008194a700027c802a11421000240800a6313cc9880200800ac12d2848800c12a3f0000607cb64017a0800e9509cc508600080058f00bad08028080b4350006c081fa08003df08006c500592500180243f400400fbc7c005439ec04003e0800ad90122d8802e0801517001554806c79641c0002080773500d840801c082b939000198800e0d024400580800dff0023dc809008024670124ec80183891e400ba08019c7007608801a089323f0000dc8028b53c2c00480800e170017dc809868efe4003a2d02400030082763d0001e0802a080137b057564803c080006108001e706b70d001a0802a6d00dea080844f52180076080091d2ac86480ea0804cfd0041e88078080bb4300202880bc13ff10024c080116f0017a883a8080cc43000158801c08054c5000cf0802a084415f0000cc80240803923000474800c32f9940050080150b049b348150b9ea8c019c080144500972c803e08af88002a,
  0x18feb8000293d9cc00360800b2d492e4880640805aa300b580806e041374031019938c014608ff661000038832e605124007e08003b9006960800e021ab4001601e318002c0804e35030400804c080c203000198800e02389400160b2b6000360c5c040050c0143c0024057cec000446e14400183235a400548245a400301352040014d6bd0c000c16e1040006233bc000b8080254300cc308042080298f002eec80020803c4f000fc880b4080002f2fc42080540b6ab8029408011d70041908402080692901b88c809408002bd01115481e210000c55c6b608028080729b001d1080360808465007af4801802046c007e1e5688001408030a90122b080280808c99001d40801208006bb0848c48026080079f24d010804808066610002c0807608898c0086815d680024080013d03ae80804e01ef0400ca0800f2520c1f08036,
  0x801fd3150390803004cd100104080a12f007c88802a1379740006079a98009a04f1f4000201efb000a8073c60016808024dd014ab0828c04579801fe024bc400ae08003fd00af20802c1b96680048030308000477073000b001a4b000a608018d101631480c6080014b2986688024082d17f000090803608005b30796748020080029500a7e4808e08019151cc6f8802038f278001c08008330026d080bc85bf38005a01e71c00300a18ac000a08000a712f7b080180bf2e0001a080f42b0057d481500bf54c02d608020e70753a082a00802dc50969a081900801fe10018c08006124e6c003608010f1002ec8806608001a300bc04807e0800805c92e80801808546cb00033080180845563000060800e8056940028080f3d1005e8c80060800095715e78800e9322fc001c0800a930039e4801816e72c00300804e3d003e7c80bc080790700c81480ca,
  0x80022dba36f48004068ebc00240802c69000d2c801e08004c1005c70803608009770d506c80240d7ff4009e080049d00bf00801c0800527004f38804a0404cc00d608023d500694880560af22c007e0801949000be0817a129adc0010134604003c08079ab0020dc812c08018770366fc81ac0805cf90052f4806a080032b01eb10810408001b70800655012e99038414e34000060800ac1001ad4800a79e4e0002408006b9007878802a050b44000620bab8000608086c5005b5c8018080027762f43c80200601e4008a085e7470000588004080a21300192080b404897800607fa5680066080043f0267b4800e08009c701c51080040801337014e988056080004fcf5ad480242da8d40186112da8037e21031c001008008bf00279c802a0903a89000018800c01fbc0001201ee1c002608605ed0000508028080028306900081380858b0500009080b40800cc7008508800202ce54003a,
  0x8001994b9b28804420cb300006082fa3700020c80900801709014f2480960a4549d00000880880800e4b00856881c808000710225d8806c0802135005580803e0828093000154803a08001a5080048b008f11003c441dc800782842c80014086758300010080062ad894002e23d9a8000208036cd000f5c800a0b028000320800fad1fbe6c803c080199304e81480240814ad900031c811408000ad06e72c824408064270039848338080af4f0004dc807801e9d4004008002330dbedc805c1f2d34007c7db7940078a832c400780800d030069fc80fe054f40004805a250009c08009a30111e8800a0800455032334805008000d308000df04ea85002208041f30004808036ce55fc001e09b71e70000188158c6c688001c07f5300008b27da0002a080753d0123a480be12543000c6100003d36a044819a02e2b0019c165af8035c080014b07a26080480a1e93300001080060330940024,
  0x80006111b510806408368c5000648809208b27b10000a480225140e0005c022fd8006408000c501ffe08048080166d0277b08012243aec000c080392902b1f4804e08023f90090d88008084e2390000f88424177120021e01d984000408010c1292164801208015d701156880320804d0f00036480580800fef06705c80540801807002b7480060801999003ed0803e080c4bb000634804851878c00060800059033478808e915b34000c02ab64006c03e39400bc080020902eb1c8016080006b1cee58800c080163d2507d080180801a0501b660800e0862b4000c1517cc00b808002511093a4801e080064701788080721792a4000c01ac94001a0803e0f00ea10800c266bd8007002e128001a198c64005ec2416800080802195069268807e0364c4000422f08c002a08022a3024300810a080013303b59c813008025d9003abc822ed2e4f002d209fb44015a,
  0x8003cb9e5cf08462080351d00316c80820800e570019f88012086267500012c80020804a57000fe08060080d085003920805e080006d0800191056cc5003c085a0d90000cc803e08004552d7ff0803c0824c8300006880120805a1300412480248171ec009c8de414028062add4009e07ccd80052081c70b000774800e0e6b5800400800f17042df88008594778001c08014b10062d0803cc4f3c8001e080149f01cc748054036f5400020f47b00018040cc0004608051cb00654c802a62a6600048149c7000480800ceb029ac0806208000fb08001330176d5008834554c00660801d1b005be080b42984e8002a0800851067074801a08212e900013080c00ea01000e80a146001aa53817c00c2043a48003008e7691000028804008007730090a8801a085fd370001f4801c09f60c00ec01e07c005a080135d008770814a03e2fc00c60879f330000b0822e0800335a9c7fc8012,
  0x80096b0c40e080480800ab50060f080620800f07005dd48142144918016808be44d000018842e08012bf001a9c8088ba79ec000214d728001e4aa86c00180800fa7002ac4800608005290426d080048009e80024080307d035e8080625246cc002803ad34006e08001b76f7010803c080079d03e2e8800a080095f00b034800607db98003008003f1004c3880da0816a0900053c80580800b4700a77c804a084c6ab0000e080c6080085f02065c8004080026b0434ac827c0652d400860805fb3000ef880fa08000bf01289482f4080ac3700173481440838bd900006c80600bc034000e04cf78006c28add0000a09478ab00000c80020806f3d00a798807e1b7aec000c1001cc003a108510000214cc440006080e611000f4080240dab5800602915a8014e080305900126c803207df9800182501680004080055d05b500801a01b1dc009a080048b0b42b88044,
  0x80116320dfbc800a1b98280036080046300411c80ce08007bb003aa080a8335290007008000c139c93081b6a8ee7400f60ff2e80038080031d2a95488060080e143000758806602618c00d80b2cfc000622cd20013c87d188018607ecfc02ac080017f00f4a480b408118a900044480306b7abc001a080c3cb009188800a3febec008c0d16ec0010036a44002601a030002e17757c00b04d884c005a08008e957e000800408000b301fcf8800e0815bdb00010c803c039aac00460800745b80c0882c6080d17700271482fa087418900006880104bf7f800140800fd30518b08018019e20000a097ea6b00000c80080385ac01564dd5b000a8136c40010c0802b3f0009d880120824dcd00072c801e3851880032037bbc002a0800b6f0108b080280800071080014b034bc100148fd6f800be075ef4000c0816e2b0017948012,
  0x49b8100090170910004803a560001e0711fc002402e464002c0800df317213c81c60801511000cd8811c09a5800574080a2d1004f9880ea08051490005c480080b8b8c0058080033b03bf1c802c08001d3018034802a5204c80028021c18006c0441f00014080159b2947e88034083018b000060802408301250005288054080630d000cf08032080a2a9003464805408002410b288c802e8fcc88000834ac18003a080246b0a38cc80140804627000adc809a08019b5029f8880440db0e000168d4eb40032093d7000300b903000e80e322003080f5870012008022f70015d084060800b8901c5cc805447eb6c005003353c00300800aed50ef24803a113c88008c7120700018080005321c260800a0802f6f0060848024106efc005a080060700d5908054080bb5b000228803253c324003a0800cc791eab08018d031a00032,
  0x800e5d017c88800e15fc0400ca1f507800ea3148bc00e0088778d00001c80de08119390004b88058080092300b4a880a80810a8f00016880fe74d6bc0286080018d01f1d0809e534a340034022344005c02e654003c1dd0ec008eda424001c8080002b08000bf296671003e0887cc0006b293a80024acfd20005e081a609000d2c8036031ea800387754a80028080067f645a0880fc080ae4d002580805c0800283007b888120076e08017e0800955016f748008cd3bc400280825831000294817c0417bc005a4bfc800018080050b018a3081a218b30401be0827e170001d080180800409006320802e8be7a401a00800259080051100c07d000408008c33106d480d4029e3c003040226c000c0804c2d00242c8040088a4a9000024805008021590019fc8006436f700004080f4630007988024080b989003de08050080002f11a08080460801ecb0124448012,
  0x52c0400824bee5000060c800400380805ca700da0c80123d6eb000240804c2101fad880125de66c00100c9444007402192c00cc02a64c0036080a129001b38802a0c79fb30000048012080738d003a60803c027d28000aa1d0b400320802b13001570805805e38001ce0d8684014c22e17c002208006df2c704880060801fe7008ed48032d4d38800460809cbb0001d48008080151100406c80ca080018544afd880067c89cc002c080a5a700016c80121957a0004e080061f6b2ccc807885aa5c001c08001bb00e70c814c080049d0042a48082080025108002590142810086080307d022db48144081ee9500025481ba0994f801040230f000300e8d3000542d83c800240800c910625608060cdac6000b2c7992c000c0805da9000c0c808603d05800281fc7b800ce0800283254024807e04e4d0000408033d3012c488018,
  0x806efb000fd481da057fe0007e100005903eaa4801e080142f06bb78802e0d1c04002a083067300022880144347b000522721b400ae08004270d75b0807e082c77d0001bc809c08000d308002bd01c3a5009806c604002808647c50000fc807e0800ac10017a08164081d479000bd88298086bd6700010880ae0278dc0038107b0c00287a676c002c08024a10375c48076080bc77000618812e01970c00280801d710382ec800c08030df00de2480269a1f0800420892340078080d4ab00778c802e0656280024080c0190001e080320804fcf0011bc80280800d55016b0c812e083fa8b0001f080820804b6500471c8192080f8270006d880121c6fd4001a079610000c08013ff08c438802a04f84c001e08000470800151034bb9000c655f10012608005991bfebc800c090c37f000014801c2b5024000604ad780042080193300e31c85ee167e68007e031d4c000e09663c9000010801e,
  0x5e95b4051c57264c016e4379b801140800095080017b4976d100560a0654000a246b70002c0809809000b9880180802be70573988024080024b008bc0804e0379e4004c080099b048cfc80381bcc4c00220801afb00dc088014093eaa50000108090080b91b006cb0802e0800e6b012a8c809208003d101c370803652892c000c0ec824003a0802f0b003d08801e08001150212c480320802c23005c48803c0e3f000034068178000219f8bc016e4ee10802680807e470126a88150080002b0800047057fa9006e08007c9040b8c8046b081a002ee08005bf31bf3c802a123b10010a07ef94002a08027a70005c8802808028030208c880181648c80050465e68010c1ef510000808025430361008016086859d000054808c08003ad03e0cc800a08000a31e1f08807a0809257000434807c28c32c003e0376400030080116301a020806a080e6c5000d4481dc1209940180,
  0x80040f014da48006aa9a40000c0804b4300192880040803e2f0004e0806008047e100ee208090068640000637b84c01340800c25520bec802e0800167038790806c110358001e0804c7902c70c80260815c2300019080640808341000708800272f4c4000c025ffc007e080060d326db080cc487618006a08000d3013fec812608005bf0c0bb8856a080142f029f04807a080136703af1080240323c800183248c800c408001af00abf0801808007d39210008024080059976b3d8805c08007550041008030083b45b0002e08096080222b00c06480280804a5d0004a4801a0a621cf00001080067e746c003c08001390ff8d48070080010d29be9c813e08000adaa1450801808000170800097b8ffe1000802e19000240841aef0000388004080094f169f8080080802a730117b08012069bd400ba0b834800180f786800180838143000068801296404c001880935c00c60800683068bd8800c171b8000fa,
  0x80007f076954804c08000a301aff48032080cf3b00023081de080c06d000774839208bb9610000b081b606d6b4014801fd040050081a11d000b8c806a7dc5e00078751ad000260c9645300000480060806703007e988036138ff40006124660004008002772d0ba0803803ea5000ba114484007615fa500048081ee17001080807808010910e89b0804e0910d4002008966af00004c8024080220f0ff85c80489e46bc03520800511006e58801e0800529007bcc800c08003590ed1a4807e08119a700070880cc208cb0015024b4900048080024b0f25e080660800da3004df4803c08002e3088c448006921210006c08007573e88188002072a2400300800a6106a6f4801005403c0006040a88001e08020e70254f4800806c34c0006080698900097080d80802ab90326e080a204037c02040829b0f000be480600800151d35cdc823e08031a9002d18800208044bf029cfc8084,
  0x80d8670005bc87da08005db9d5650824a0cb0640036080260b004a708074118d380004080060d010c80806608000ad799adc800e0801cb711b6788006080013308001df02411d0070081fb0b0000848006082de030008a080140803109028688800a08004810890dc800c01b33c00140a823c002808205570008ac801208004eb0048f08038080329f000940803001c0600016026904001208eed5d000030803046ce90002c8131b8002809c622f000018801827844800cc084c7270000c080380801c7300d2d0808808000e302dfc08018048f90001e4084d400363d6998006206e01402500803b7b0629c482965195480042080007f942014817a08010513be06081d208000bf08002e7015025008c02d754001208003b301948080100801c2b019020805408006b90046988030118b18001408004fd036fb080ae368014007211ee700010080099b2606708006080154306eb2c801e05ad98000e,
  0x828d630005148030020e3c00720a4f80005a08004cd70877c800a0816c450001f8801a080836900b4c4805209a560004808004a302f1308014243fb8005a080c5a700101c801604bc48000608006d90029f4800e08039bf0099e08054080298f000c288016868f44002c0800b57003374807e0ad81800e8087455b0000a8807408003cb00c7c0822008007b5003300845e080efb30030ac814e0800ce3014ef881be080226700b19480642cb3d400b652b838002a080e3690003bc803a0800089053eb080123b310c000203d4d800060800eef00185c8024080052f0267a48024108844000a02d438002008461a500003880340817500018081ffc100048080060800cb502affc805610000293fae5880460800d13003ffc80180535bc00620a9906b000008806608b989700001c80280b44d40006080363b0005a080c6080063d36b19c80d2080011916cef080365d92ac001a386c300096,
  0x80014b06993080260d4cd400160801b59008208803008001d3080028101c519001e0800a9920d4a4804e4ea3e002f012c44000100802669002a60802a227784004e731490000e080a543001e4480060803edb00e82880b42515a002260800517783f3c803c05a444002a08004273f4ff881ac08035d502519080a0338670027854fb00001e14201c00480800a1307ca44800a080154900a620803050514000020805a5b0034cc801c080b8550092f480300a395db00000c80021063a0002a080003b376184805808040db00038480cc0ac284001e08000b5026058804408003d700ac40800c080591b008de88040103548003e574a2c004ec399b00042111134004204fee8026e108ad401f20a8f4800c00801bf717ce6882b811cf2800f0aa0f8800c00807d8f005f28804a1d125c008a062c30000c18d0b800b47f54700006,
  0x2f4900048080003d08000ad3cc90100800e9c00012050d4c0019e027a5402e2079f4000462f3d0c005a0800f4f152e80801407f198001c32c820006008003d1077be080260801bd10111748016151ed8002c08001af2f18b0816e0801f7505d7c4825609df38001a11d31c0004080a1c30009fc801201fe780066097484d00000c80060800fa101b87080721364ac01a019f27400ae0800107d043308006082f65d0002b48040080253100153c80500801615017d4c80340f672c00060819111002670804843752000320800fd301276c80102f2794007a080351d00e76880160838ef100009c80841581cc00440802e93018e6c806a5874180344081be65000770827402800800b60c8c93d000004802e081bf290014a0801e0800e7d05d1ec802a335af0001a08ad0c000a442db800320804d830027ac8006080046300668880400804d6500bd488024,
  0x156254000a5944b0005005fe7000aecb896c00e808005ad08febc80200e77040010080222500086480560809f73000ff88082080114708c664806e6f5cd8025e080795d00274c800a080472302122880980803cf102d598802803da8800202fad580046080d4f5003564803c27d62c005a08007c34bacb081040800c110039c884240807b1d0022e080080800cf16ffa30801e0407b4006005983c0004081202b0015fc800208275c50001288046080e44700105c802c080092302053480420800133080015b0fa6a1003008017f3085dc0801610497c001e0564d800780457c8001e0801223003ef4807208000e308006470248b9003608002690249248236080005903ac1081721f482c002a08001995def5880020bc734008203e3d000260b4514003a0814ddd0003f080840800859029dd8803c080059f32cc10802c080d2830009f8802edaff34000c20d24c0038286f940052,
  0x2fbe4c00840802b13000f64802a6c7240004844fdd00060046870003c080f1750001b8801615ab9c001408017bf00160480060802063007ac8804c080010135190080262b2494005a0801a05004c008052080011501b57c802408005db27beec805a080008908001333548a1005c064198003a08004451fc14c8084027b1c016a45888801f0080310303d3388018103bd800180395b803ba0802b4f001df4809208000ef00f6808118351810000e08036af0032248010081e2e30005ac8002751bb000480bae8000780800c07365f5080ee6bbb2400e0081314d000ca4803a01ea80009e0804043003e44803a08093c700a830801e03a9a4000cb8527c004403a1d400961a5f7801b40857ad90002a080e6085aec002e08023f3002328808c44dfe0052c08020110087188044080189d01c940802e050cdc003c08004cd38742c80060800527008fa0806e,
  0x80173305022080602d86a0001207ed2c0006b96070002c064aa800283ba40800320807591000f5c800c0801feb02698c805a083f2db0001588058080040f08005f3007429004401ca20040e08d4a4700001c82b8092e0c003a273ea000060c1b54002a080041b33cfc0800e08038d504ff7c804c080cbff009024803ed0c13000240742d8006a080727f0011c4807e0807bc700250880265581540118262fd4005408161f90030e48042277350000608021410790bc807e1c4f580018020fe8003c0964e000420803fe90007bc808601e2b00030033f50013203263c00f08724ac00220802777002b388116080b08d00017c8090080019903c644801208007cf4411e880101cd1d8000e1b8ef400103c1044008c08002dd349c1c82d4080112d4f7904819a0800251005f98804c083daad000390805c08000a703d978810c0813931002e808032,
  0x800eb7003a34808e813720003008012b9000f0080141ab058000c0801813001b4080420802f6f03de3480ae0e12e0006a08005cb002a8481b201fe9803ca01b7a4001208394e70000f0805c1992f8000a0804c5701013481707a469400360820d2b000da8801e08357a100032c800408093dd000edc800e589358001c0800115039e4080a80800e1700fdb0815e08297830008e4807002969400500802acd00e2f48034080299b0d026c802468e704000c0868f5700012c800e080018d285970804268a59c005a0800445019a78805e08005ad0409ec804208006791605a880720800aa900711c806e0805fa100032880420837dbf0001048070082a6770002048272080163904d9f080fa08005cf81d17c81a6989bd00186081b347000a6482bc080a295003624801e2ba250000e080317f0053b480424145b0002a11214400460803db50005d08002083e1c70001dc80a61f1580001e08005510043448012,
  0x802b6d00091080e808001e70539a08042a09bfc003e95902000280801f9d002850801802c52000120825877000084808c07236402920804ded000b4081f40800ae702244880040800805005f1080240800233080045d01d719000808048cd00f32880360d586c0010083a0c70002348006080094d011be0c07e080293f005ba480080800dd50a43fc801e0803e2f01278880340800a8b005910803e074b0400b408002650068e480340801fe10009fc8254438fdc011810e5dc00082a154c0004afbd44000c8c48f401527ad80800ac48cea001a0080a9c1000aa0802a080332f002374801c0801835006edc833808000c708317c803608003fb0079e88064656550001e081e5b700015c804a0fd760000c70a7b8001e2db7c40040080127301ad848002080119b026a988034021720006e080864d00088c806a43c8f00050019c90002208431090000e480d80803fcd014dcc8110,
  0x8429f7000480800e87cc44000a0803ca70141f08074080015bad3e48804608007c364cd04801a076af8003c0b869006b218fd5c002c08016ed001684808e08205c30001f880542f5650001808004e10800905003a81004808036af006150803808085d3003980801208008e1004e8c801e0801b5500a22080546935f8000a080028707c76480c008010f300d5b48078080260b02154c806008000bf08006fd01b24d0080034a5c00060803c970089c8800408c9a00074481cb8005a5e51cc001e080110b1e1ad8804c0800653004470806806f3a000820800a4925b324804220a918012c080023900b40081a4037c08022e18c7a40054080007fb1ea0c815e04f4f800341b801000081a6380001e08204110000ac801219cee00054b1cf98001808060bb00087880520800bdd001fa4808c07cc54001e082cd00436999dbc000608008e115769880384af858003c,
  0x801b230032e4802e04e4f8001e08056e700998480da080143b0802b880400a22e80006083724000e08420470000d0801c08013190cb1d8800e0fa3240028080015d19df94801810302c0084100006103ca8c800c5895840024061284001a083132d0001a08040088758f000060803c11d6d8003e32c22400340fcf9c0050077b04007e06fe480060047d980006080017f2894d4801eb86be000a0080118d034260801e0928f1500003c80120803f5f034ec0846208014bd0074f4804408492b500034484f80993a40064050dfc00120809d3d000e288014080c95f0003d0805403c15800166c711c00740809917001c0c809a0800b4701e4808006536ed400200808015010e74801208098dd00073080041e5aa8002cd08110002e01b5c4002466d71c0012021c48002a0800e9b0f2904800808046d500034c8078081412b000374800a,
  0xd828bc010a080033d07cbc885340800a97001a30802a08130c10003a4801c080089b3ecf64802a03657000680800bcf0f5ce080044e730800020805083001214807c0386dc001ecb4660001e2bbf8400360825f3d0000d8807e0804fff004af480a4080009d164c9c800a08006fb8171a0803e0801b47049654800408038e1027b04801a0801871001448801c080146b01da90800c63a878003608009f500d794807e915570001a64f9c400f4440b1401941772a402ac080298700587c803a144ba000180695d00032046724001c080082301d09480960813685000588825431a140001623fe74000208099950099508012080277f006a54801c08009c70264cc801e162438001408103db0002908022080289f000b348014033fc403e40490540034384ce4003c42ea3c003e2635c00208292b30001208005bf03d5cc8078083d0ab0000b4802c,
  0x800fa30bd1388254960820017a1145b4008206f73800d80396a8000813221800060800883002da4801620841000620bec3c00460db2a00042b62c1400560832a31000190804808002e3022ae0810c03199800140809f7d0055a0805208007edc79e24801e0800b0300600080980805a2902d31081c608000ef04736480a2080531d018600800208005d1002c3c8052080041b022ff88006080169f00704483fe08008330f17f0815a0815c3100015c802005c0e400460d9170006e082bf810003d48012096a3bf000010800a1f2bac007a11154801fe080015100dffc8012035ee800520776dc0048437c4c0012080618b01fb3080025b4af4006608036e9000980803ca591d80012080051b0bff3c807008005e700264c80121eb0a0003c0879ae9000048801e08004bd027174807e080ad5f0035108090105a50007802622000080805261000b908022,
  0x8017f30015e48032080033b7daa48808208000670bff94800608005111652e88042030894000e7f9918000c08002514f7590801e080150b270524807861225400701f19dc000808000830792d48048088e55f00002c80ee82e85801a4503ac005529bb8cc00200800bcb00223c80121070d800240b5390002a12596c00120806e8900f8f8806a026394001e180f480032176834007e41bf18003001c2f800b8080b69f0008888038080368f03d58880460d3e8400380801e4f004b5c807e01d65000664f3b040016148518001208002390ad5ec807e08382310002288032084b58d0001b4806aa7bf8001640800191342268807008044fb004f0880200802d1d001a0880060806cf5009a9c80220805a9d001bd8806802c7f8005a25ed34003408024c5030cb48044080010f080026905143500100800cb30172bc80867efe68002a0801b4102176481c6,
  0x64521c003208001a32ae270802201a4e4003608073df004140800c080006b0ddb08805008000ef07b5488004080016f0800493011101003008002950127e08006082d57b00011480720800dfd01d730800c0873bdd00019880d201cadc004e08003b3016c6884bc0800dc90bcd608242244f5401a2080013308006410123190050080004f08002410adcc900460806697000a14804455e3740004080019904035c804203f4c800060802e79005bbc80420d8a68002c2c43b0001006a1d0000e08903c001c05d48c003c08015400ba0ee3b0002070643000360b7fc1f0000048006081bd9d001c488028080096b0053e8804a0be2dfb00000480180d426c00460810f19002688806e08010a502f2cc807e080017b011aa0824a60f48c05a20faf48001608060ad00768c8012043848002693bffc000c0800fa705d454800608005d1002938805408012bf006460814808000e9013830801865e2600012,
  0x2468400181da24c003608091c1000ab08012080e4a900362480ea15c3480126026a3c00560803e4100182080100802d65004ec0805007f4e0001e0806b57001414804e080023908004630086c9000a01cecc0036080148d0011b880560800935001cb4800a07a3e8001a0329bc002208f71e90000308098080021d08002a501a86100480a0f3ad000010803413eac80206043cdc0526080001d08ff7080260805243001a148004080f35b0019ec803c080187f0037ec8008080e50700042480780243c4003c08000c502dbcc80be0803a6300c3f0806284b144000c0805d0b00e8e481866812a80072080b3e10054ac800a08033a303231080381a9f00000402986800180800edb00d8d8801a4dc74400b811a90c001a06083000100800a750aaaf080b4177bb8000819ae280064020cd0003208045e300c1b4800a08404c90003d880429163a4003c08019c7003a748024,
  0x80012508003010154d100d808005d1004ba0803003a90000780802b69000670800c0803cdf03d8888028c52038001818f258003c080051502190080a447a0c8002a080cc610001f480400e5f14003c083babb00027c80306f972c001e0800655004d10807a080007f075304802e080028d6aab80804808cfd002ae0e965c0016435af800d2080029303503481b01f074c017c27632c001015905401265d5400008c0460e8005208350830002f4801a2285300004080015b080018d00eb3900080fe5b80016389a0c00301042a400f20828e1300026880b80800cb3013cc8802c04e1c0001e081a5510001ac803405201400240802ab9011a6c800e2f3d38002e08015b5013614807209dfe4b000018804a081c4b3000764802ab8ef70002202142c007e08104290004b081ac0800fa10838e881ce08003b9035d2c836a080f42100292880e6080143b0021748028,
  0x337b8c00a208091510006a0802e08009350843b4802c031db400b808033cb00231c8072028cc802ea0800bdd049ed480ae0cd148004cab28b0001808002a102736080d408022a30d1c0880b4,
]

theorem S0 : RSFrame.seg 52065424000000 52065424997942 0x410400000110500114000114100000414410014410514104004455154504015554515410515514514445555101441414410514414115145455510511554555414515510555455551555555511450514554511455555054551551554514405515555555154454551415554514551115545551555554155550450455551555541514555555550554514555555551551555455455555454455555454111511445545551515515515555555555510555555455454515555455554555555554555455511555555555555555551554555554555455555551554555554555455555555550555555555415555515555555555551555555555555555455555455555555555555555551555554555455555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555515555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065423991808 0x0 D0 7558 = true := by decide +kernel

theorem F : RSFrame.finOK 52065424000000 52065425000000 52065424997942 0x410400000110500114000114100000414410014410514104004455154504015554515410515514514445555101441414410514414115145455510511554555414515510555455551555555511450514554511455555054551551554514405515555555154454551415554514551115545551555554155550450455551555541514555555550554514555555551551555455455555454455555454111511445545551515515515555555555510555555455454515555455554555555554555455511555555555555555551554555554555455555551554555554555455555555550555555555415555515555555555551555555555555555455555455555555555555555551555554555455555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555515555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065424 * 1000000 ≤ n → n < 52065425 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065424000000 52065423991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065424 <= b) (hhi : b < 52065425) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065424 52065425 RSData.cov b hb hlo hhi
