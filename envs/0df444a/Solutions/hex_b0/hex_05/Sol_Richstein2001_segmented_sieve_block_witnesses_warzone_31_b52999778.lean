-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999778
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:54:06.651732+00:00
-- url     : https://prove2.me/submissions/573fdb61-e5bb-4da2-906a-6561cdd901e8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999778. Every even n in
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
  0x800277048064801e2478e80010d91d7800201245580012080019903422c8474359dc4005236e5980026249b3c000408039230774b4800c08065a5000234804e08943bb000090805005b8d0000c1dd3e8001e080cfb30026e4803c08407110001e4803008050e300041c802850d7a4002a080006d07e78080060801231497154802a620be0006e0803ebf0621348046080001708000a318b1a9401ed535ac00a20800427018af880da080069d4bd0f480160800edb266a78830808002ab1d44a8848c08001d300df108094d6d118006c080b76d000870803c69ade8002608001a50186f4807e080350002e08000170d52dc802c0950e1b00002c8078080040f492a04800a08047dd01a688804e08003b905439c801e0808609001aa080380806485005b10802a08029ed000adc801208062830003f8804603d71c000e081174f000a908034080033700eb388024dc60e0000203581c00523b0a781600,
  0x38a448003c081374d001d908030081dc4b001330801608009ef00f45c801408002a1010b64801e273be0002804557000720803b81000c54800c0809a13000ce4801e080006708c028801e081ee530001a48026080016f0a8dd08054036fc80024542da00052080876b000a8c80080801a51001ec4802e080015d0800551025a710042452a54002608003a908006a1006d0100240d25080004520a10001a42fae400d0071244012289501801d418e4d0053e090ce4007a08c560b000080804e7f1d4c004220dee0000c08002d7748f88805a08245890008fc800a080001f18678080180296100018080017f36f72081040805323010a38808261143c005407dc0400840803a13001c448042080970f00456080080802ddf005b7080b40e58b800221349c4009204d900002264d85c006c6313d403d408029e900193c80cc13a26c0022037620000e,
  0x8092f3000a34800a0800a85013368802a08077b30002c4800608011e7008c288014cc7e5000300c5c90001e0801ad700a4e48024080760300070c804c062dcc0014080044fbee93480a0067c8c00a8081ead30000e4805c04540c00460d0ae80036022974001a080186700d318800406b5b000541039c8000c080041b02fdf0805408d67800080ddb2802620b4aa400240800b99069894806608000250db24080b40828a8d00034880b608017e101b2fc82dc59102c00a0080143b2e9b0c80ae5604d8001808000836ca1b8801a21cd9c005a5adf00000a080064d42942c8002d4b6880022080017b0800233011f050018c6d614007a0800823001b80808e0801faf0008dc80060800329176e08801a0803af30005a48030090b8400120800b1b0015e080ee29792400b402a38407b6080033d14a8d0800208055c9003f1c807201d9d8003620b684002a,
  0x800b1b044e6880200819507000118800a08004b108005e700308500320801b6500104080360807187005fcc8094080089b01f86c803e06bf5000043b87b8007e85493400260688a0006a4862ac01a608052ff002440804e01d4bc0022080169f273060821c080004f042588800c01f530000e0865ac000c39f56c0052080002b08001eb0e8309009803c068018c0505f000700800dd30094b081740ed16800da0a52fc015a080002908000e50d1041001e1fb5640032957b6000460800611003f24803c080002b06294c806608009076d8b70806e47bcc400d60801ee302ff888104c3f740000408004690536b8800c080033501a9a0815204c8bc001e0226c00004654b88001410fa5000480801951000b00800610537400760800257032a48806008165b3000738800e229c2400a002a48c0132046d280104080cf9d008d8087080871100012,
  0xc63bc00c408000ef22f4ac808679e458005e3ee07400500815d250003f480420800503012538801c03669000660803191005cf4803c08595fd0000cc80320803235000ab880040801231002c4080180823e9100015080b616f34c004c08006650e1d5c80cc1157dc00aa0800bb70c1e208072080b6290007048034080045504c98c80c608001613ca8188504118a40008a0803c970080ac8072bf3898004405714000581c60b0007a0802345001114805a38f2180060085a5e3000038806008145490001a8803c081ba01001210800a0800409003f9c8068080285b003244801e08015910af030800614c98c004008006df9e58848054080312701a22c81ce0800d1f00c60081040a09a80006080041b003afc8030084f15700013c800c0803d75009ed4805e08e568100001880c8083318008808002dd00e53880620800463072794811e030d3801dc08002c5018ce080460800dab1cc44c81040800fa70241e4812a,
  0x841dc100004c80464e5028000e080933d000aac801e9c695000280800a61127f208036088cd1700006c81140a0f2ff00000c810423679400ca080042da8b1f0804e080023b00a31480b408066cd0018fc819a0826369000148817408ab7e100005080d2080468b005d5c807608054e9003600800c08a0480018080401b001128809c080087104c680803e0e55d4004608000a708001d30478f9010a4ada2400fc06656c001801d3cc00042e79ac000c0654b400960802b130be23081b8087c80001e080aa1700035c806c2d5cb4006078a10c0022d8a5d8000c07dcd000b408000977ff1e8801252572c0006080181d001de88012650cdc002a170940002408004cf01c36880cc0800b232be660815847299005b80ae7c0009606df6c001011915400240df9ec004a14d2a8002e08011ef006264803ca555bc000e11dc280006,
  0x817d9700049c80120998a8006a54dbe400a405fb24054064fcdc0102080157d04a3a8801c0cd95000424ebe8c0060080003d2261f4800c04d784000608017230025388084048120007809795000140815f6b00048880467c9b24002c0800593165884801e080230b002338801008ab8800720801445000da48036080bd8f006df880c80614c800280800bb7007908801a5d47a4004e074ff800ac08026cb0035d0804208306e900012c8012080001d09ac08804a0b8c6950000048010080e8e500011480b608c8da3000028805204f20c00300495fc00721f96800038080018530ff7080b409a1c801300280680122083bc7d000254830608008f93ddc0880a2363a6c00d6314e380006086c4c700003c80660800cc70b2e90800c122478006226c9b4004c08004b160ddc4800208009ad001bf880cc0cbd200178080072703fb10800e,
  0x805e2b0009d880480806efb005f58801a0800bf523abd4867802ac04011e0800359011c8880680eb2880012230dbc00062dfbf8000c080044f02adf080040800883021ac8806008016e1001e78803e0a7a5c0034080013d08006bb01245d0050ce4d6c000a5de79000421b6ad40032080123116a0a88040580968003608001eb1bbd6c804814a2940036033f60000e13551401ae080c1150002b882760b65140158079184000a01a178006c688da0006e5f68c4016c08006a1a31ea4826c2b5fa40054080181d002434802a08043af001928806c0800d8b01460080be08035bf0686ac8018080017f0345b4803c08005cb02331c80020a82d9300000880180a29b4f00000880720823da100019c803408013df014db480902a21840036d92bd0002a080dc9f000b94801e0876c0000e028f9400100802cb3081d8c800e13be6800ea05941400e4,
  0x1c8240032081603d000b60805408006230bd508802a363a34007208042190013c080c408029a1027738808c021ee000d6080b6ed0016748024080248510d73c800e080041905f2f0800c08021e5000ed880720800c4183902c8046029f5800060811617004bb4805404b93c00120800a490b2b3080b614ab9c000a031e90000601d934008403d1ac006208013df00971881b0080299b0570888016172f5c074a0801ec1003e58801e08045d903ef1c800217f578006465d9900006082626d00009c801a080031d2143d0803c5bef88004208008f5072c7c801c09e5bc001e8ae7000002080023b0a5ab4806609cc1a1000010806c08000f115aec880300802c23013558800408037d50018908012080016101e0b4805405930400120802777055200801e081a47f0001d4806e0800655002518818408031d50041a0806608014e30039fc81220801a05152290800608021e9001f3c80040800dcd098acc8012,
  0x5d46d40036080023302688080780acc50001e4771bc002c114f1c00ae080148d0cc2208046080b79100168c80ec7e871c000a080363b0005e8807a08006b957a51c808e08000df1157b8800207a624004c080158f08ef44806e08003ad00a0a083a608025f70094a480ce0323480306086bac003008030bf001264802e02ee900050a5859000360f5d14004c0806697023db4802c2f3ef400580801aff0067d4801e9f8aa80062081e8350013fc801e0800f5904b8d880460800dc70049bc810e0eb9200024030dc8001e31ea74003050ee9c00120659280026080421f00070c80460812ddf00018080200817e9700064080700802ce3033c6080480801d2101af1080420800599005a3c82b208004492c1bb881f208001cfb3232c8306077898000c0819d290007e08006080025100b70c8008090c6e500001c800608012cd08d9e8801c086d3790001808026080d537000adc8058,
  0x802a2f00849080380807c73002d80803c082f1f1000058804208013af3019fc801c01eb34003825d2dc0018345acc02320800853716f88809e02690c000a0800de7001098804a083788f0000ac80642ccc040024cae9fc000e06558800820802d6103e0dc8024369b7c00fe066b90002e03600c00720800119013590804e08000b50ee3a481e835ce7c007008020b1005dfc833e729548008a079bac0072080036d08008f5005631003408000670479b880080816ef1001588801e58c7840034080485b00770480c20c04100088029dc0001e080247f018dec80bc080094d0f255481f208092d50004d8800c604b1000580800067080007f033ae1001808004eb00d710801208017e900135c80de0e84d0003c08001190170b8807801aad80012080059360317480260825f750007588076071c3401260800c11001bc0814c559b6800365f5e2c0054371cb40094,
  0x4ca940006608000c71cb84c80c608051df00472880ce96088c006a01b3d800180801f0d022ea8803608000f108001bb06d8850038082675300016c80b4678c1400400801e9507b3e481d6080856f001538802e089cb83000024802a08010a519f0c8802a0800eb7001434840e080cca3001338805002bfe8004e0807f6100065c804608031db001a708020491e70005adabbdc007c01a67c002c08003f501f08480529e30b8004e0803dc1002dfc801e080169709147080560463dc001c08001a51adf3c80200642ec000608001b1033e008078080015b0573508034080089f002e3880506c1798001e14087c014208011ab1ddf4881be094c3c003025bfc40006397be000e23809dc012e1986400460091680001a0800e170fe28480a0082951b00087c80380800a6307f48c801008004cf00ddf4802c0801fff0035b48004063a4400480801aa7015aa4800e080253d008d708040,
  0xc1d2d80042152be4000a83a7e0003e08048e504577c803c08083ed000514805808001a503c18c84e2080ddc5003ff880700c91f800200b577800580722b8003e08215350000ac803c0813c1b0011d481d470f10c004608002c5094980809808002dd01ae70804204b56c00180805f6300e29c801003c09c00c2615a2800760866640078080153d003d2c803e08007c3003820800c08113390037588036b8e5cc007c40434c00665219b80062080763f001e4c802e04c638001408017cb0507508016080011902be6c803687079800120ee8fc009e02591801380800089020d388364c60de002e4080008b080010106e619005208005f3005cf480260801ebb024e7880de0800d2d01121c801e8a09b0002408005d100b2b880340800bb77f8780805a02376c000c08133f7000d74808008005b30414ec81260801edd0986f8805e0b6dcc0032080183b000ba88004,
  0x1fc230001a0808233006c34804008013af1abb9c8092026db80058081a68007208016eb1a03dc81ce0820a41000a9881ca305dc401b005bc6400ae51cc38001edce7ac0084204acc00b808001f3b193fc8086082d4af0000b8801608022b7036a7480540884e93000054801e0800773030258807202c73c00b6aa8a98004e08408c700034481aa0811041000c6880b80800e2703fd9880240c5f10004208002d762b0ec80f02a7fec0014084248d0001f480460ba5b800360804c330196ec804e0a49100024051048002408000bf01f6e081461a462c033c1e580400fa080a421000e58800c08bdd0000e080095f01d0bc800a1fdfa000060800fa303d3ec80080818e330002cc802a07dc300064039288003c04d2b0001808029e3009cc0801e02ae1c000608b3f110000788032083a3b700008c802804518c01561704d80050,
  0x80b1d300ab54804803e9dc05ba0800335007498800402a1b00080080432502a0d080782892400018080136d0338f0802e0800059080017b07047d001208008530e37f0800e466c6c003013b76c00f4080042d039e9480aa081e58d0016488042094b74009a1f632000420a6914009e11f0e0001008009430033c080243ed618004e08011d113154480180801a2d03ebbc80204249e4000a264a68001a02ec84005a0ad890004e08003a9b8a324801008018370009848054080107b1116e4808405b11c012e02ad5803ca0801d8712863483c293bc90006408007e1622ff88060080020b931ae88036a9017c002c08195a30007fc805404e39400060823d77000250805e080009708000f101adb5000c08028bd0269348026080dd6900013080065edbb40048080008b6742c48034080283d00174c8006155520002a08033a3000a8c803e081564d0006d080067bd72c006a,
  0x8000c717010080a8080011509cbd0800c081a08008a08003010be80c80201366fc029e6c1d88011a0477e4007875ee7400f80800f7f177f94835e445578005008c9a210000388072022ab4000a36b3a0000607895400ae154ba800908327b8007a08176b90004dc80580812b870000fc801e08018c10039788026153bb40036081f69d00008080180c9650000619243c001e080031d005a5881260201bc018c080121d01e0bc818a080089fda0c70803e0803c29000d0c807008174c50002ac801a08002ef371600801608009050021848014499f9403cc4e9d940034b44bfc00680802a83000e0c808802109c00bc02da0400d008034a5000bf480c60802fe70098b88014080011906a700810057c300001e08005d5004e9c80140275d4000608032cb001450801e08000b5080013d017a350070080060724c36c80420432f0002aab147c00f0,
  0x96a7bc00460b17b00078080001f8f0ac080121e1434003e0800ef92161a0846818a630006a3ea8ac01fa12aa9800ae088012f00002c80280801981001b2480061cef300018080095f01812080ba0800e270042cc80023a286800461717bc0060085a47f0001748014237bbc01247b807c00120824575000a08801e08d2c4000e130210001223242c0022115308003c29ba1000500800359005330808806fae000680800503007630808808004cf46f5008080035e00038a08032ed0008e4843e0803dc1008890802a0805dc1024cdc800a080343700355880025b7bf40006080489b000c58801802cbd80040080016f020c5880660800e2f16dd0c804806180c0042a35eb8000e1c2674004e7e59f0003a0800d2d007ee480b41d4e040002080775d003070803008000c50127708034080467f00313880300806f79010ea88054,
  0x1a60cc0010080cbb9005e14801a0e7928005208004c75d8274843a9a9a60002ec62e74003208175270000a0805ab59514001e01b670001c0801d5d01c8a88054085e541000030817c08077d501aeb8804c08223270000c08266097ba400169de6180056221104015c2bc73c001601b198000c0800469011820805008000d3044b00802e08188a5000fe4800e08015c100e07880280800955074508806c6eda20002c0800d79001228801e060b9c00400afecc00740800b9b004d5482a608005d1202f288424075150001a0800137080037705cf9d008e10f6800020080394d00074080a80800047071390800410846800b0025198010229f894008202e980000e08a0e6700001c804c0805e850063cc805c09a40c00220807c81000db080087f27c000280282900008080072755c12080280f5910003608001c901422c8038152a5c003c,
  0x7a7e94000e084cceb0000e08010080029308003df0075010018119c10003808127d3002de0807e3842e4007c08030df023544816e08034d3005eb0803c0855480126045c0c036608002dd015c0080240c39d800020baf4c005a08389270001008066080072711c284801e1b003800220800ddb4a6034800e7ab4d800060f2c54002e025fb0002c050a0800cc0803c65053b40827c080e85100074880288f82d800ae0806c6500d26c802408027370809048002038d10007008351e900009080b001cb5000541cb5a80312093362d00002c80ca0800ae7447e10823c166fd8000c080605f000ee080100807de9000f00802008157b700034080580801a3f02ad50802a16104c001201a0b8005408000c708004d5039ab100a819176000449fc748002208003a1080062b00444d001e080496d000ee8804408020a1005d5080640801bc5009a9881740801f39123de0800e0bf354003c,
  0x80165515ae54802408012472c9034800eb7c5e00046080747b003bf481140800515593a6c8066080004f08000d310b5a101a008007b503a76080ca93696c020c08b46c03066377c8000c01fdb0003c0804b85001ce880b208bb84002a0802beb000d2080500800ad9055f00800a5951dc002a08019ed08da38810e489624005ab7c64800c608003ad0047f48026082d45500031080420800bdd01cc6c8022080286700c70880201d34b8003408018b321a080801ecc1f7400b0080030503d35480520524400086cdf59401720800dc90014d080f805cb6002c86f88b0006c02962801dc1460c0000408001cd12b0e88006080025f41b92c802a0802f510007f880020803dc902f68c800c081d2850001e480ba10f978000c97bc70017408014590053d8803008002dd099bf8802e0814ae90001ec805c222004009a8e28a0028e4849a4000c07998c0018,
  0x2484dc04fcbcdf840018115e8400080c682c00540807cd5006ba4806a01bcd8002c082210000a02964c00122fe4b80006082f7cb00009c801a0800883014be8806a9066cc00300acaf4005c080120d395ecc80165c74e0003e0548fc006a587190005011b0700004c2c44800306bad680006080a62500354c806e08001b11cc9a08154bcaac800c820fba8002408002cf008e60808a0e572407ba0803235096f78800c08001cf00c00080300b9460004a0a64540012082c017000058800a080202d0175bc801a060e2000240806e95001aa8800a08008bd00ea3c803603bd78003c080028d7f7fa0805a08024d9001104804203067800e40800a810209a080020801bc50011148060a08ebc004e0800ce5002900800602e2c4000403f834009c08037f10076a480320807cf70002f0803c67f478000a,
  0x900d09000030826c08052eb00252880dc08bb60011c6a4c38004208032b30013348004080014b013944800808012cd24aedc807c080856f00060c80cc080521502d24c8054080254304af64801202d8700098080080501700080640803a030721088048080059505e2a8806e080274d032e84801e0803e77049310802808006df059940802c0800bb95c05288040180001d1320d880320806d930078f480a02edd84025a081f1830013f080dc173b3800b408006111c3110803008002ef00561080da08045a3029d4c803008053990018f48376042330008a6410c40002080036d08003d1006bd900f4080055133a53080240ff3d8004208005c90050dc800808018a7171a7c802213dd30001e0897f3f00002480320802e03000d30801208024290755e4803c01c8a4008a08107770004a080820404f4004a2d7588000a082f3b700011480440802cef0126c481840a38e400c81a416c0022031530001a1124440270,
  0x3f3680016153e940030a9db5c0008080160f025694804c1f77e40032219250001208000a308002f5064afd005211ab58002c080446f000770802e080229d0087fc809c08003010800493006d750090aa13fc00ce08492b300014083883526b0004a0801345007304801808042dd01b52c8070080154111312480360257a000e612dfb40064081198900015c8014067864005408002cf080045d006e550010081c0c004808082f9000384803c0802bfd004a4c805a2a0120003613476c004210000134177b0800808831070000e080544281880012081b917000334805a0805a4d0006e0806c08738800522e6f44000e08007f70029088060911ab8000c2a8d5000700b48d000420745a400660800043043ec080c008019fd0269408008086920b0000b084246f3228007408008cb0092008006cc361c00640814d7100105c80080803b23003c4c80dcc332f400ba,
  0x28d70c009808547402883999bc02a008bb45f00002c826a080009703909880100804db10003a8804a756d3c006a0800e3b001290801408010f1028138804c09199ed000030801e03fb1c00d20bacf000500376d00012083d3af0000ec8064080619100156c80440800b15006c5c80220297a800083011d8000c081032b00407080d0160290000c03edd800120808ba300036c801e064ff8008c080078b00b24080ee08030ef060edc80ae299a18003204516c003a08000c1080014b11ab1100749e7608002a3ddccc00ca5650200498059eb0001a0800059080008b2d098d0018080898100494c802a08007c30a81d8803c0801e250325008058096149b000030801808000c701d0a0803e0800bcf0014448060081a6d70000dc803a08185950025b080240824679000dc8809e01fdbc00ca080025f17a28881f40981bd90000108042080055d005bcc80360803e41001880804208005cf3d8f74805a,
  0x4cd2dc00e802067c013a080169300b99080344cd71800480800a6f0073f8802008011e74aa0e8803608005e71982ec804c081f36300017480300800a1f6cb274813208018d9003330835c081ae31000d888004027d5000020a5644008a08170ab0004e8801608004c716b81c8006318e40000e12cf4c000a0801ad500ea308006080f82d0026ac800202a38000480a5d3dd00001080900a2ef000c0080326b00cdf0801608001190c68dc8156080004f08000c10eaca901da2b3ca40068080024b029dd480e418c2fc001e094cf00012cd792403ee01fe90016ed78c14004e02e1b8007201bb7c002a10fbc00062083240d0005e480843a1ec4001008001cf89b674800e0802a9d0032988012035cd40016021678002c0987b55000010805a01d93c000c080033d889e748018111d6c000a052380001e08000df1f29848032080472f048b60803a,
  0x356a50002a08001151c8d3c804c06d0ec00783f4a1c0068080074b053144807e08002331911f880e808000d3016db8809e8658bc018a01e588010a080d8290006a4808a080092f4fba608022080146f01761c802008020a10034dc80760829fab000750801408218e7000878862256c874002a74dc3000180687c000384b0650005808017b3103aa080120844b4b0000b48002080f5fb0006e88006081c4950000f480521738380044080006d65ee40800c46467802820800427045154800602dda8001605fd0c00126a183800aa080178d01a254800408756bf000084802408000e904fb6c803c0e69ac0032086a0c9000178802e8733e4001e0e6670000e16cb04004614c9e8000c080655f00ab90800c22090800024f0514007208003f51d57f0800a08001510c9f0c802008005b300bcfc80280800923014244815c03300c0002081b90d001db082be,
  0x80098f0228f0809c080801d000258824805b7a800180686180048096f1e1000028801e08008ef008a5c800406e2140030076c4400263b17580396081e92f0001dc801e08004ff07d1108028080034713a04080c20804b25007ebc801c09630c00020800047036080807079e3600096100004308000671988ad001e0802e5b0144a880900801d630aebb88054055290008c0a0b02b0000088160097c38022a11d3ec00100800647003abc80aa0800c770015b08096080d8d700043c803a2a5d300012080015108001b10317f500a20800aed005058823c16475000220800655267f24802c08009ad00199c80b4080b08d00083c800a086c16d000048800c7f6e6000180c0690008c0abc5800fa080872b0006b48068103d5c017e4b79f801f80801b47061e7880f24df6fc00480806377012b0c80340800dd33604148018081735f0004bc8002080003b13e368801c080098500b520800cb1b778005c,
  0x4f4ef000101383f0000803a220008208001a501418482840e01c400462f8338009c02c4900020080041b8793d0805805676000020801763001cac80b8080035f4b00248236080299b06310080d608010bb0439d4820667cf48000a0800373028464801e19f998003008010c906dd58803e08075fb0002d4803a06ff18003208088f30003ac8022080f599000900804a0b6d94007803f194000608026dd003d3080420815fa3001fcc80cc8a714400400517a4032c080005394be5c80ae080016149ace0811e55dfac00301304dc01500800c5b52f8e4800608003a1292908802c080135701e580804e97c5ec000c0f0ddc002403e4a4000c080013708002b3011a65036408010e700a71c811a0800ceb0eae108038b79700000c0801d9500624880160806f170052d4806c08001d308004a300e755000208010b102cfe080a6080092b0099e4802a0800017714e40813a09f79401ae,
  0x44fbd800223a27d4000e4f7828005a0baa51300000480160aed08003208074e700530c802808003a91f0b6c800c269214003c34572c00740808ac00ca080084103766882300801f51005758801208019ab0382c48084080011580c80c804690240001102c732001500802f45015d4081e4070fc8003c080016f014d00804208029bf03c864801e47244001760825b3700113c80880829159000204802a080025904ab50804e080024108002ab0317c500020803b1100073080160e9094003e080af130055b8801c080069d0244b0802a08005cb9f6d7480560444d00144080457d0040e8819e08015bb00112c80de08002dd005ff0801203c9040304080013d0d89b480185615dc00ae08b8dd10000488050059b48016803aaf80064200000762280080020800f2500355c807009d9ec006c09090c000c08003c703098480084c63dc00b21b3df800060967c4100000c806e,
  0x4ff77c00c00818c7d00009c808004d47c00840800fe9208ed4813e06d628010e20b4e4050e1f0bf0008c082e5800300518a8000c080131900ad00801807ecd000483beac000b80804c550265508018080089b00a860800c05ff28001208043eb001014801865da1400023363d000d6080137b030c248074ab6c64002825640400383279f400280841273000474800808ac0a900007c8046080022d6ea030802a96b61c01e208007730091d8800a7e90cc004408000291371948040080033d0064d4800e085de6b0001a0873208f9cc5000014800c81f92c001608000ad03e2c8801a08002bd008ffc8028080032907cfec802a0803ec300a56080442a7d0800401e490800240800209b777d080360876d170000e4806808000b35c918c80061e5128004c5e9890002608011c3085b2c81b408001190333fc8050080f1e700362c80400800e871fcb3c8002,
  0x804d59024c8880160800c2f003c3c800e08004930bbc30801c0800c5f1cebb8801e080087100d2fc8060080615b0014c480360250b0008408cbf7d000048810a080161910078481c037f02c007a0d426000d204b67c002a115ca8001603d584002408004bd00ea9c803c4e63e4004408052bb0086cc8072240af000a80800347012700800a0f7a1c002a080063d00d15880021e899c000401f44c003c080d3b1005b4480560806b2d000278818608016a900127481a89f39fc00420277080042080043f005e748044bcba3c00e20f6e5801e803b1b800be1aced402901d137c000a08004930117188066080006dbc8e3c80200938ea100001c80480800fef0020cc803c0801f4b14ecac801c0fe99400660800233080041900fa2100384da850003402a76800140801c0900eda08010050100001a76cd2c006a0543a80036a11f540060,
  0x1cb150000808000a79ee000800a0801e710f82bc8048024a2c00aa58d9c800121643fc00781eea04002204aa9000121ae26c002c08030bf0008ec802408002691cd9b4801c08009050d49648002b4c2b0004e080678500317c8040080323506dc7480e608001610800611013c29048a097c14040a080acab00016080540b2d005000008800c273ca0001e0f54a400060800a8103dfb880160800c3100f804803e081d9cb000430804c08003df0334c8804e08014bd0019d4805008004bd008b54800a0800c950014e8800c0800acf0020d080145b763800342ba0a0006202e57c003a1ed5d8000c08091330011d080123c060c00140800565010e7482ac080119b02086c804e5db290001c080015d00baa88018081edf90001f8801e082f281000504807408003a9082c3480a64c03080060081320500025880540805ced00819082846e72a803c6251044005e080013320b8c08014,
  0x662a8003608030fb000c0480a016965c02e80800c9d003e6481ac48982400640c321c001408001b14b404c802824435c000c08181430004bc800866191c0048592c4c0060081efdf000484802e08008410203d0805408121af000c78800e6e99cc002a0808df50005088006080a29b000974802a080bcd5000298803008123df000ed8802821202800b6202b340154080fd0d000d7480bc47548c01e4130cec00bc08000c501550c80580800fe900daac800871f9ec002498e3940076025bd80026080312101aa04806c1325ec00060800641116cd8807211f18c00160803a31044d18803c08005d501185082460816a590011c4818ca6e7740060083004f000144802c1ffc940018080164f000b9c80843e617c001c080118d0a1ea4849a080060d011ad08048221060004c08002e7080099b005479000e0ee45c007808029f30151f48024080040f080049300bf850052,
  0x43f5e4006eb407a800cc9f019000720e4dfc004c17994c00f805159c00103165e40002080004f080013390a9c10084469018004602fcac005a08000df02aca881be02a07c00340800dfd07bd2c80482b284c0006080085301d47881f40802597023890801608003770655a480300801cc90732b4828402e6b401ec080b58d000784805e080210d007ea8800c0336300048080051763a5c0802047da00006c080139f0664e880643beaa00012081204000e33b2a000180804c0d001eb0802a16781c037e44e720003036e3c00006088570900005c8066080022d00cff8803a13b81c002c08150df001f3c804c2de34c00b603d1a8002208058f100282c80063ed70800120800035043e6c801a711fd00010023af0001860f420001e080ecdd001f14804406cb0c00c408083ed0009e481c808c733d00002481d6,
  0x801d2306f11c801c083182f00009c803c01e54c000c08132b50022ec80c6080e48f000150804808021e5007440802c0801c55003ff8800a179fac004214ae10002a091af40008094afef000014804608000e5098ee080180801459005010808a05cff4014a66d128007a09659c007208034bb00a970801008010a5034dd08024364ea8004801af58004e02b7dc002620f93000822dd704028e0f54f00168aca2e0030e15437c0004337f74006e060a60006a08abe11000024803208011a5008798800608066b900026c80a00801f9d014154808c0802b6d00062c805801d3c4001408000e9017524803c0802113129ed48118598944000e2a1fd8001e081ac3300217c802a14b688007608000e5015c9c80141835ec00e40d307c00041dc7b40062083a8110001f0804e25dbcc002808016e1001734802c761d7401b4,
  0x8002f51bbb40803a0801d4b1b81e480600823383000bc4800208006fd05b1f8800a08005fb01ca348032080010f38d790809a088ed030000cc8128080d2fd002c2485a0081aa9100017c80722b2f08005a08017e1001564802e081768004e08027770005ac80242909c4001edbca0800120806bff000c3c804e136ed80050080002f09d28880d608017d5005c048044170fa40012080c145005c808004080031301ed68803008002f506c58880421a4a74003608012af022ae88024108de00014080076100488880100832ca50000d880c807aa28003a080dc85000114801a080004919e62084ecaf54b800360d813c008e0800083168300806002c4c0003c08000a70800409016b4900e603a26403721e32f8000a01d0ac0006082f08000c03ba60002c0806e29000728801e080c437000284800408009d9003e4c805a08094090029108066080116f00120c80140801b9d1fbae480280843c3f0000b48014,
  0x80085f00255c80cc0801003005a6c813e08009710037c881b20b5d4400e2080093519abe080a206c93c00020862b19000098807c055560003c08011270b9c288014046e400022d84764003c083bccf000264801eaeac98002a081458b00033c80b02626f4005a4b352000300800dd5012680800406a45800b608009d91d04dc8028080091d102ef4801a0818d69001ce8801208018c100158c801e99acd80096c693bc004c08028bb01a0dc800e08002a100b318801e8eb22c005e01e030008c08008db0040488528080b4bf0007e8803408077d500378082ee08000b5188eec801e08010511fffc8800608266050000b48008080611b00092c808e0813c93000690803679dba40032ce32a000762f8524002a08003c7038be0804e1122240008031984008a71e0a000160803161032ba4806e0390080070a0fd88002a078c240026080101f0018b8800c,
  0x809a9d000a94803408000b308000b5036bc5019405842c00f42e53fc00d4080113900221c800608000611dd69880701936f8001412e87000105c4870005a24a2b4000610371000560805347003034800416d10c0006082f9d50000f0801208009f500b67c8024065c7c00c608c199d000018806607dc4c001802505c000e0800be922ee00806c08047a50006b8805a0803f3d00b0cc80728163b0007e080017b08002d706d98501bac0f2a0048e08082250069bc8192080004311242080b4aa093800303d1f78002a08001af609f648016049ed8002a08099f100cc5480300805671010ee48024082076b00009c801405552c00542ac1cc003a080a4270034f880262fa6740004080664d0004a4807e0800bdd02d1f880660801aad007b84803c047acc00262b569800700af668002a824bec0012100000ddd892080202280a0026a0800f3119837c8058,
  0x801df500177c80c6080006706181882640804aef001f80803073f86000c8898e50007608f669500003c804837ec240030028a640002080403100a310802a085b9400040815451000cb4801e08031270005888006080fa7b0002dc803201eef80096080041b05811480880812079002a6c81ce080286700d410810e0828bd30000fc82283889a4004408011f500ad748006080226700acf0803c0800b1b001e68800498c31000f80839b5d000460805408c5c5f000038801e086e6c006a0800097037ed8802c0904033000010801206c0c4003405577c00081ae02400240800d87168e3c80721823f8002408012970e2fc0802a01bb0c001279b6880048858f68003a4944b40014082088500016480be087d219000060801a0802719002b9480460802353097aa080c608281f50002ac814c0d7df4003608014cb000e50803631316c013602305801460800eb901a3cc8144,
  0x80003d0b2c6480820800a8b00d7a080300837a6b0000c0802a06f14400080806f1f000afc807e08001b101402080180c12d000520242ac004408002cf132ecc807008002e70e516480440477bc0142080833f00d54880c0080043f00bd78809208031030926a4800c08009eb0e3774807208d4e8004e0890b401600800119038ab483c00802543075ce4815c08022db0239ac801a08007c90029b080423331c4003a080026b271c688066080031303501c80088ddf6c002a7584b8009c08004d503da90800a0e90ac001e08000c7080014b017701004a0800da342fb54809a08b93b900001880860810f0300159480102e52dc00c8080090507f3f4802a0862b801d8020358001ac00604001606df38003e0814ced00142c806608003d7017d108258562ae000d808056ad003430800a0e667c000e08012b504ab40803c08981350000588006080350900530c802a5684c800ac0800aab9732f0801e,
  0x808e69005b7c800408006831ec18c80080801837004d8c801e01c7800016793494000608001a31c3d88808005ac38000a07caac0068080587300083c804c08004cd01595480b63ecce0003a0803bcb001c8c82349ad37c01a4080be75000324829c0800653015e8c801230db20002896aa1000360802c41012e34801a08eec9d000010801607623c000860fe6c0006082202700008880220800e3b3f1314800c10b95400620800ae700f9f88054cc03a0009c08029050cddd8800c08002a1080062300c8f10408302d80005804e1b0001e0802be704d2ec801211caf00018080443b036540801a2762a400400800233b4ac14801a04b818004608001c100f7ec803208016b50072b8811e0abd44014408021970192fc831202358000da08003770359d4804808ddb4009c0825cfd00035c8022039cc0000618a3440026082cb800360484ac006c,
  0x1cad70006a0cb94c0036048e100024c1951800140800e2f038ba080d60b6c040054086d5730000e48012080184d120a98806e0802ea50016948040091914007208007cf0076c8800c0b2a70002a0411fc006008019cf068b4480a41599140060a204c4000a080008b08000970571e1007e092db4005a264750004a08003a100a5ac80421b5cf8007c084ddbf000060802c1500c8005a085ce930000ac806a08001bbc552c0818c08005f3c05b38804205c01c06ceae8018004c08004bd0debd0800c080025f3846188044099c100046080c3e90012b4801a054cd0000616fe7c006c08020650059cc802a0800397005ac880040801ec5042c90801a082bcb70006f4800408001f300af5c800e08003d7009ba8802211292c004e08000ef0125e88030080025937c428800e08005db00a114806a080061f0230e8803e08002ab1ee36c801e0802e79062930801c0800101080025103fdc90002,
  0x8003b901c188800c1f9a7000660802e8500b5ec801e524aa80030821f8800080804d05020fa880348df5d0001e380c1c006e521a28002e10ae4400361f2e10001a16cb7c001005b4f4004208000e30173b880fc0b6160006e2ba744003cb574c4006608000ef043340804c034a58007a1f56f402e00904f47000054805009439c01360a8558004806169802600800869023a98816cd9af40002608001f301f6e4804816adac0094922f5c002a080326f00ef5880083ef5a800041d3eb000f00802405000f30800ea3405c00520801aa70bd33080140800db7002788800a023d0c007208040eb003db080425337fc005408001df02f75480260800a3d00e69880660812247000844802e08d810004a2cb69400ea0800b570206a882ca031d3c001225ab7004140801231074fc880cc,
  0x8080ad0025a8805e64910400260cca30002e01e00c000208142330027b08004da66580026080e7dd00464c803c02c5e4000601d488002819f428013808003d70fa66880180817bbd000468804e0603cc00b60814bf10014e08018068f90005e0800065080014b0adea500e608004ff017ac8801e08064f1001574800c7c429400040347dc00de080091d006db080180800293861c60801a08016af2533ac801208008dd00c448802408022ed03260080a03033c00080080010f07bc40823a581584048008a35ef00002c804c08442c006c08055b7002694800c031a4c000808094a50012f480221db1700078034c80002417a1c800860de80c00460557a0001208001a3055e24802c08099bf000764800a69d1d0002408001370c0a08805a08137470031748018272e5c007808050ef000504808a0800655051ba080420804417000ad4800283df380028,
  0x804d6500a95c8006080002b0d5150803c0805cdd0020b8803608195590000e4803014b644001408027530011bc800a080012517caf080020d5d94000608001a503152080221000061038664800c1e6dbc003c08001a3015b7c80060802851007800803e16e8e4002e023c88000c08001850c891080b408002dd0f35e88020048278004202ba74023e08000b5026f58851e42cae400b2080009701fe78802cd0f87000468e733400067279c8002a087a15900006c802408010f300c47480141245d4000a080214104110081040806421001df880049f9210002aafa6c40030080179f08466c800608021f1002a9080020800b030cb624804045363c001e080574702c8b080680800fd1173f60802408004e10abad8800608001fd49cfb48022179f28003608012df02c01c802408003b300e7e4800e0800373080048100df19001808083ed004328811a397ebc07c6081ffe1000768801e08015c51047b4801a,
  0xc6f3c00e008006c50068548016080038b0357f0801408e3f27000028803c16dff0001208002f50132dc800a080003b2972e8803e0c05e400766d2390006e0802cff0b978c80be080022d0e3dd88006081abeb0005ac801402fdd4010e021a78005802743801f408006a100c4d081a2080115f001284806c0801619042cb4800208183410004108034088458000208052810351bc80180800a63a78664803c09af6c00180876f09000184800a02f4480020080015102bc58804204ae84000a0800409005a0081620920dc00080800b3f519f1c801e0800e6b001190803a0800581013344813a0807c67000328800605c4a4003403f954000608033670004c880020800107053f5c802a153a9000e40845cf10002a880ac54a950009e3c75bc01bc176d5c01360800599008b5082f65d955c01c80f1a8c002a0800bf5009e2080120591340016684750002a,
  0x86bad300004c801c0802831005d0c8026080026501bab8800a081127f000804801e6c89e800022bff0c001808006470029b4801e0a8358001c1446900038020f2000220801bd100237c8020080061f1aa7cc801e0802527001a20801002724000a4107f6800a80804325001768822e6e542403d8205114001207cd48000a0ecab4007a62e01000be2f3a540042081662b0000f080360800e71037a34801e6d8bb8009e081da0d0009a4800608e600006a17511c003608009e31662c08042cf794400300800c5f00f624806059835c002a080033d005b68803e080c5770045348088080141b008d9c81880802ccb01a8c480a801d0a4008808012cd00659481b60647a003cc0ea558006e5f3974004e5a8050000a2a882c001a0808aa3000358804002bc08001a081eba700013c801e0897ff1000088802408004c701a8d0800a,
  0x80b6290020a880040c0720009008003a9014880802408001991470188056082dc4f00008c817a082c7c10005088160276bb802000518c801f00806401014ec88038080028107529880040800097087180812e02420c003c0800cc765b904809608033f107dc808052080159709ef9480b00800b470088fc807cb9c31c00840800ac10035c4801e0804717005ac080861ea4d4000c07150c0022080147504eaf8806808066b5000958802e2cfb74004a1d0938003c080051b0183a080ca048c24005408a2ccd00002480c8081997f0001c4800419353c03080799f4000a08029ab004578801a62564c00580801a6b0064a48050076dec002a080d2470002308028080032b37668080020b35ac000601d590005a14cf2c000c1c26f4000a15c93000a208037f103966c828221eb6800fe5e27f401ce18d2b0001c47edb80098080049312d97880de,
  0x800aa9012ea0802a08031210098c4801e08002e3047790808a0f2e4400961d5a7001b8465ca0002401c4c80016025cec008a022f9800c00800ddb00a758801408032c90091f0802804cc20002a08147b30000cc80068544c00048083ef6f0002d08032028d5c0016446220001e112dac00029fe5a0001c08c194b000018806084a608007e0b7054003c080363b01233c804e080595d0161b8806e8accec00060800f311069d0800a02c85c001435b0fc005e14a048006008036310005e88060090e2801d0074b78016075b77801ee080230b124d5c83b408055f3000af4800a0800065080011503b1c1001e08008f978f7748014041c0c005a0803b590008c881c806f14800163d494c001e0b5d10005008651000049a186800361ded64001a0f22e8001c080c3cb001170803c0801dc50049c88008,
  0x30a600016186aa400500801741016c54802225c77000b0154e50001c08001190a46e88098085cd5b00009880040847c6f0000c0807208506410001ec801a060488007c080016f010fb0801e081085f0001bc81ca3e9ea00238080c1e1001410800c2befa8002a01ff140014020a140024081a9401c2032b7003b8053ca000080800aed0265d0802e783b64000e098d880022081ec4300051c80260806ceb017368801608d011d000054800c04ad0c01520802cb70144a0803c08002690328d88034250ec0004a080013308006f100c60500780802e0100079c80160800841005eb081345f58280016648f0c0054083844001e0ddfe80008080a3c70029488058080082103fc78808a0802c3502c91c80361000013c78bb880260574cc008a0401d8002408004d504841081e02419f003960813a3f001a3c80e40800655a8760480280818b4d001d4c8066,
  0x81d647000e14801808000711757bc803408021f5002b44803899fe44000c08010c9001e2c8084080a42700038c801e08000e90501e8801801bfc800100813fb7000b58800e0825def00011c806a08004430970c8817c0806c770051808024080009d4bbc48801601ebdc021821b8f4005a08012d13217d880960800313013714803c3fe23400be0800935a92528803e082c941000794843208af680060130f88002808008530798d8800e080159123e5bc800a03058800065feefc000e08182b1000a40801c080269b0054188048081b4fd000558802408000490800067043ad1001801db80004262f37c004e17d1e0003604c8cc000808004eb016ea4805808143210034ec81b23e5af002e614dfe400fe081172f00017880ac0800bcb5898f081c408004450567f880240800c2f0531208010cd9d4000240805411001c98800808006fd02f36881f808047050024e880dc080009708c1c0801e0804e1d00d4348032,
  0x804bb30086c880240800607010d60802a04ff1c001c9aade400260420c8007c10000292f2e9080240803f7d000558805a0aa844003e08000710b5a6880cc0867f37000100804602753404dc17e63c0066080038f0ba59080c6080da7b0036ac801826557c001008065ff005844802a0800bfb866dc0800cad0ce80074c09d40006a032f34002408257b90000b4804e317778001a0801d7b0319c4802208046c70036f0802a463d0400320807393008188801c080728f0028e080500de10000702981a001342351c8007e04be5c0022080074f2c6e0880020801a05002044802a08034ff0265608034081bacd0015788018081c7d1000588800e080025900749c8046085bf3f00006080c8091c10019c047b98011417ba1000e00c7b70009a22ad5401620a26a800b4100013347355082f4025338008420a4e0005a08065b9000fb48008,
  0x91608d000024809202ac980024026e3001740ae4580186080993b009094867e080080f516c20801c0800c77005ef88006087fb170000cc80060ef61000142519d800046619e0002408a6dd50000a880d20851d0d0000fc804208192890022b080201709f0000c25cd78001008005ab02f5f8801e080a2b300b6948018080037120e04480060800c310025808014035e5800040a67100014082f5630000e8802ea1e1f4004801be4c003c041a84008008001a30800259088d7500ca01da30004814022000b0080264b00064081268517ec000a023e20074a30843c000e8e8bf000360815fe900103c800a9bf4f00036d2d314001e080021d00c048802610dd1c003001ea040036080652101109080a802c920003a080006d1442348018988fec0024022884006608001df134b38805402d840003c56ac780050,
  0x810349002f6c80120803d0d033a7080100720f000180800025080002b454da1002408001370122e8800e0811861000314800a080cf9b004de8804808002b3008b38802a080a493003bf48150134d6c002a1a5d100044173cd8007e0c34e8b00000481c020d08400020801bc50014d880220800f5b00c81c803e03a9a8000a088175b0000b4802c08014cb006adc805a08182930001e880302b26c800823356040066082e6ff00031881c808076850016f880142c7040005a08000b3080013d02b96d0022cc5a18003873a9d8007808774f100002881deafdbbc033043d1b401f4080f0f1001a24801c080074f006c9c8002080045d0179d8801008006f101678880724e303c00320fb3c000a60804f750337d48002151c70000aa96134001e0c0ba00014209cf8001c080022d572c408002080017b0130fc80a6049290000e080023306a10c801e081dd5f0000888024240a70000a,
  0x81bbec02d2086357b0001788316032ff4009c082bd5d00092480180803923036b4c8056080018d018bc8801e08623a700006480126349e8007e08066d100082c800608008690800905002261001646fc2c0006082993b000378802c100003d8bcfd080520802c2f03d53c803608019b5000a8080b6a292d400820801e0b0b103080621fe8cc016e08000d30800101067f3100400809a2500501084322f982c020682f280013e0800e7508034480246f9674003c6f8014000608096e5004df880b8080010d69988880320801a890c797c804e0807f5b003ec8803a524e1400022c9d70001603387c003008008830ae1bc800689bc0800540805bd500e9d08012421134003006081c003e080109d28cf308046080018d00a71c817a0808ab3000390814610f90c006a080f50b0004b086bc0800dd3007208806408001b1198c30801a08000b5080069d01bced00040203c40056080adc30005c8803608044c9001bec8024,
  0x3d9718001c0801b7317c1908012483d8c005c063b140016080b827000288807a083e3d1000134801c08002ab20c28c804208135fd000e58802a236e8c009608003fd1660988012021f24002024cd04000a080094f01ab8080900800b290436e08030086a00001a0803d400cc0820e9700037c804686c59800b40801c99001ec0807a14ea8400400234b4002001cffc00220805c05002778802c08001bb040550804c06d1b80024035f7001da08002e71e6b4c828a032cd8009006d8b800160800aed1989e4806c09e0ad500000c80240809ca300c89480320802267051c68802204be7c000c0800089080013d04860d00c00c2ebc007408011051f634c801e08026d5000e4880b40814e49001fd0819008087710001b080c008000b5080016f13af110012c1614c004207633800120800f5300633c804e08016b50076988098040898003c080cee30003a0803003110000ca,
  0x80db0c007e080502903b2b8808277f394003603145800384f68e800360d4e9c0022089672500004880020921f69000014800c0681a4001c0803e77002724802c5c485c001e08007c30772008042822044003608aef0011e022ac4024208070cf001af080ba0baf1403a81fff7c00a2021d88005a081a65f00013c801e080009508007db0182f900700a4ec8003611fe44000c12339c00200dc544002e08000e51b1668801808023330018488096cbfeec001e08000a308001a5025741009204eab400a00801a110fda7c8032080025900f428802a0804e17007bd480160800d690016c88012080009d080029507a4cd000801c31c00400800853029fc4809c080017b08001bb081da500c0080368f00137480aa0d167804bc08008cbcc4dc082924b2b5c00c20a1b3b9000008807808083e90006f8804e080013902d64c808a080446f000398801e0b9bf400040262bc0026,
  0x802fb30174b8800a132f0c018602d1c800c6080036d00c72c80ce080315d000920808e080705101ba44800e080034726ea98801c1f58d00002b1876400880800095210e1cc00e0703c0004008008ef002340808c0b2037b00000882ca1363f403d60802cdb0269288008c2537800660800fd32c12ec807c112374001808000a708a8c4809e06533800720447ac003a08000df0684f0800838fa4000040813a030001c88006080055d3a7ba480180808c530084848014082f92f00077c801e080238f0041688004081b991000db080b06a3ed000300499900064098ebc7000018806c3de0f000982bea00002a080198100c64c80183c9c5c00100800c4100692480aa0800e950018b8800408b80002ae08121cd000704810cd0f47c03c6090f00003c085cc5f0000d8803c3898b0000c5674f800140283700018041ae0003c01fe98005a,
  0x80070900f340803a080724300ea24806e080003d083630847201b744002a0800ae5003a98800253381c000c02138c003065303c0010080685d0011dc805a0800241288288800603b01c00260803aa9001330808a08003470051a4802a0819f6d0001a8800c0809a6100053080640801073001de882a20455bc00783a55bc00d808098e300b224801c5f7624007e0805671000c90803612b514007e08015cd0045488018087a38002a0803f0b00303c809e0841d801326f6b14046208003590109a0800c08024cd003a28803c08013672a10f08084080452b00965880040803a1f04ecc0803c0812f5b001488806008038210012788018db1a58001e0ae0b4002406d6d400323a47d000281cf62000180801a21048930802a063ccc005a884208000e0227b40018080872f000c5c800a0857cd1000198804208060df00027c804212fc00002a52e12c0002,
  0x916ac4001408031730005a4807e08005ab06165882d40821125000db0801e4e8fdc001a051820000a080689900f89480c2262958003c0ba9100046044a3c003803eaa4001e0800925007e288010084964f0003a880300801b3104fb48803c0829b3d0007e080928bde6400fc097b25500001483f611c7280072080003d08003fd043c05007e296398005e0e7ef4002c0800c5b011bc480120802f5703b2408040080032b0b2740800608006ad01802480360801ab10f7098803008001bb03c7c880080809409005438803408016c30024f0803c08244f30000a8800c080010f0a1be080300800059065880803008001eb4603208018031d100030c5d1b0000208192290000c48064137c04001e0800805003be880140800b9b002b60802e08024df0cf6fc800c5eeedc03fe08e8c37000010807c04ba380006080035542402c80180819d590006fc8056080003508001bb5a85f1001008181f7001770804a761b04004e,
  0x8009f7103f6c801c0800851b2a12480540622bc00380808a410003d48052042318012e42fba4031608011a1297270807208003050334a4800e080374f001d508048033f80001808044a100d13080462c12640002080438b013240808240e2dc010208010930991688122780bd400e8d3e3fc01100801f3909e64480300800949079c3480120803d3f001f00800aac323c0024080092f0037bc813e0800d1f016de880a20a068c00e429f3dc006e08b84e9000040806404e4c8014001e05800e20808c7b00492c802078701c001808038330747a480ea0801b6b026ff0806a1be394004e080001f080010141ef81005615ca040052c92d90000208e23cf00001c80485dfdfc0024aeb79400220912e19000030803803b920020808010871a40f08188081230b000b80803008024b50e8c6081840804639001de880c0056388003c030a200078080002f080007f0cff31002a,
  0xceb64002807185c007204bcc00002080259d0493cc8066082c143000290800c90ed3800b20808cdd00fa5c805a080065b052140803830cb3000060802947007bbc801e209368000609487c00180ebb1c001c0807f1300144c803c0800cfb03b124801a08001df008f68804008119ad0010988074080024b00d1808018c772f0002402516800540805ced01d1e0800a0800f6b20f5a4806e0805003015d90803a0800e3b309774804a8440d802ec080430f0038d0856c080001d0d11c88084537fb00012039a6c004603a200004e08125f5001524800e0813913001b888024080008b0bab00801008004433a5060801272a1ac006c0802fa50191f480020c5860001c0800f4f1fa8388008922bc8001e02890400220800e7d01ce1880385e7b18004610000593ea7d4807a080016f00a988800a080047f964efc80140809bb10018ec800408021b502f5ec81500814669000b04805c,
  0x82126b000098806684ef54005408001c910918c80040800e8f216fcc800230da18003a08056e7001d7c805c0800043080022d036165004602076000900803ba70125408134080314301107886243bd8900022075654000608037df000840804208005ad0ce694804a0800c5b001358800ac0d41c00300800bb9001b548042080011b0226b08054104f5800200bf0d8004e023c5c004618ed600030080075792f7c0805a080011926d8c4803008027730ab534804858c014001807f1f4004a081e03b000148802801f638001a0db01400944af454003e080d9510063d0807209e9cc001e37fdf000240804091000a48805e23b4c400500803571009c748090080399507175c803a080015b080052700f259005a08002dd007bfc803014315402d0082abbf00008480020822ddb0000a085080800191080042700b7f1001e08004a902b47c802a02d00000680801505000b3080121b0194000c,
  0x8006c507e1d0802808001370254408156083f79700033c8434135404016c0c15e4001a3d8ee0000608ae37f00005c804e0802a4f06c0f8805a083d08500007c802a19fbb0004015f510001e0a098c001829952c00300804f6d012bc4800c01c08c001408074b7001a7480ba1dc8d0006408059890009a880062925e400260806439004bb0801e080179f015b2c801608146b9000588802408145d90001e080020cb34400120c8ca8001c09a2c000321cc8a4018a31d0b8002013c05800e42bd6c00316095fac00b4080bee50004d4802a2cab8802700b7cd801800c6348001a080de4d0002ec80408ecaf4002608000c5cb16c8800a0800a31057594802c49381c0006080849500208080b808d0ea9000030803c09cd377000018805608007f70052e48018234ea40022080033b01be88806805b5380048080076d0287488180,
  0x83959b0002a88064041af0006e080fef5000104809611393802bc0801c4b00771082780800133047ce0804808006230286d080100c6b10002c08004430ebe988012085800900002c801c08008ad0497648336080612d007650805a2f51f400387c7f0c00360800be10af100808217dcb4007a0802a6d003f088018096268000a0fc36c003c080023b05211c803c05fc640066080758b0037c880140801e7101fd60819c0800c6100481880846790e000a408000ef08001b7012f690072547ba4015a0804bb300d2c080027f36f400280806449005244808c027934004008001372dd0ec80320802e5b0afbd0805a04654c00ba08009ef0027388148cd44d8002c0804c990003a0800a08000c5094ddc80aa8c88c8004e1a1f4400ea080b65f00ac4881cc4f72500008408ce00010080036d023c40800c08000b506d6c8801e080a45900120c802009e314003a04cd880014,
  0x80028300c13c808804e474003c7d39ac01be045a70022e0803a5b0008a480280277bc0038dafc740010cc3a74002c08004a904519480282363dc00600801e2f0228b48060081a3530017348048544d4c00144fa4dc006a080fe41000c60802a0864840020080009d0800167108f1500820800329080037301c3c9001a23209c000608073e500470880060822505000e9c80160805c0b00273080420801f9d0112d480e008020c500d454835208040bd0005588566081c68700149c8004080534700a734802024ad9c006608006bb3b726880060805507000d9c800a0804c6101d5c8803c2a6e10003c04d0280018333d98004e539db4003208016cf1dec7880520809bcf0001d480601691f4000c0808a4f00102c80020802069066f688006080433900091c80240803ec300047c8004080025f0098f4801e08010f331fd108006080002f0abb4c8056080002b0800469090089005a08011f50017fc8082080aac90003c08014,
  0x8001bb0536d082cc0804a410056c8803c080c5d7001ba0800608415db000064804008b706d00002480422f607000da0801ad7004864805aa23b4800160800d2d19305c807a081b0e5000878803c7c6810005808c4600002080049d0d5e9c802e05b08000fc08a8b8006c6347d0001832418002be080003b06144c82d605caa8004808003552f545880ec174e5001c823e82000300816a3300250080243286280034080217303d770806c0803307001188802c08006410117208010023d00000208001f301b5bc801ed6fc4000700800b5707bea080380800de7001df0807c62c50802360bf7441000004801008ba4bb00006c806e0800a750ca0f080220800d130011dc80486716640048080078d09b5d4802a08011452b3d58803803b858007808060cd022cb8805a0828e430000dc8106098736100001882d808005d5005e88808e080043f01ec54801a08004a300a648804808007eb033298802a,
  0x138e9c003a047550000617166c00020803aeb01ee60800c0456e8007608f994020608003b902ef1080a00802e01053670801e08000c125cc4480203113d400360800649004ef880300801613008c4880660a14f400460804ce1004530802c08019a914ced8800c080b999000140803a0802b9900ed548060080410b00b0648006080204d0151808050bd9f20007608004a30e690481da5bb54003c2168ff400f4093550900000c805c082262500015480640805cdd0004ec80de08000a302614880a808000b310dda880bc080185500ae70808408005a7003ae8800a75158400082310bc00ca1efff0000e2ecc84001806da2c0088429054001e0800923022d28800e7b0404000608e51530000108028080a27900810080240f976800140819517000370800a0800287cb9f9480a4080a0db00052c800a1a1a20008608009a3003a4c83222f48100104169c48010c,
  0x811aaf000808811204c2b40048080059300324c803008000d3080063d0148a50008080139105cb34803c08002cf00781480165f66a0003e375db4004008052730009b4807a6df1f00046080006d52c7048032088b80001c0803fe90219788038080013302189882a682390403ae081430002e2554a4000c8644a4006e01cc6000a80205d000fc105308001c080b6b30088e0809003b64000500800e172d272080120250b400ba08020ed05e4a8801602853c001e164d60006c0496c800841acac0000c489af8000c7f3e9000740800293005ed88004147420001808002b33e7270802a0809b59001194801e546d2000184095900038080075101acc080960277f4004008703f3000024805a082fd8900012080aa080df1f0007cc80120374c8017a7531cc01e41c7a54004e080980900021080967352640020,
  0x829c270001688044080388f00425080280815ec500264080320bd2ef900000480780ba7c40010080534b00711c8038113924005e0cd9e00036026e74004a051b20006008006d900b3e080c00802f4d00d8e0833c08000c5012a2880ba0806ca900707c836008001750148e480ba08217450007c0814e9cf654004a0804bd90050908028080001308000836672c1000601f5fc002a080092b1ea6e08012080010d06cf54804a0806209000748803408000d3045e4080061261140086080227f001768802e08029bf003f848014463124001608000b304933880f00822cc9000318801208017b9002f1c8002180000d79d3908082080303b0011ac801208005ad107598801208013f30495e4802a080dd15000c3080020801bd90018bc800608011f500c4c0810608002812ea61c80a4031cb404ba08004eb7dd078801a05bd74029e080022d0273a8804a38e63400042fe53c006e08051f700691080840800779002fa8800a0837beb00021c8026,
  0x80264b0a904880060514b4004008419d70000e48006080689f019410800c053fb8006c8837400002081694002a459658001e080a0210025dc80123c1e38004e080079f57d92480360e5c00003c0248c8015008088cf00368885280808fab002e1880900818fc1002618818008100ab000178813808044c902145880345612a00048080e0530017d08008c6d300002451f3080070080276b0057a8803208009d901d4ac8022080005908000610ad491005412e208003c58f5f000060800fd322001480260812319000a18801c025f80000c080017b015f78803c080dcc70003f080c0091e43f000030802c080042d04c498802208002090109ec81d41684ec02840800f4d0026e482f8873b7c01da1ca88000a20800611012b4c80120800fa7003078800e179a8c001c081cd1100056480140800d3f181924802a81b378001c01bb700008100001f08001070d2401000669b23c002e,
  0x807b37000dfc80d20808365001d6080a21e7f640364080010f080011501647d044a08000e5042840804808003d718b5508036080122b000c84801402f4ac00581538c4002608216ef0000a08034080003b080010d5262a900380811a130007d8800cba88d00016080051b019134804e199c68000c5d0c30002a01f3440050787cf4001086fb8c00200806be1001364801608000ef0210f0800608b4f6d0000b480a20800ce3007e00801430e13800a80816f1b001888802a44a844005a080baa300088080240800a7f181918803c08003a9046cc080ca08010a52f37e4828e080c829000330801a08014e301732c86ea0800097080011b0e2389006c08005db2eded0803c0b5f480034080085100d11080362528f400140805b6700b3e48004080334700045c80189fcc6c006c080577700461480200803941005fd48060080f0a3000f34804632e3e0001ed7bfbc0018080d0330003e4803c020a3c004e100002908000473bb321002c,
  0x8004b102541880120887ff10000bc8028080232f00a5cc825401aee4001209843800660d10e4008806cffc00120802fdb000a0880a217406c004ec51c48000e0800dbd00199c803c12bb340066080025f005f9880a00807ded0003d880500800fe944ab188064080050300af2081326c251400620801bf718da18800ad34a0c000e9fabf8002a08001610257bc806408007c336f3b4808c0353b4013633de18019e08007730697a480aa0802ce101131883c0069a88013c16e06000384504700064080f7d3000168802c080644900143080280384c0000808000592f95d0807879fc400010080191b000f60800e08049d3009f8c803008042c5003d04801c4743e400d406f98c000a0801a87006810802c080032b111568802e0803f79000a8c800c0c2ae4001408065a1004da4806a08001190800373016ed9000c01d970004e084042d00035480205a29540078,
  0x804285000c40801ebf04d4004057fbdc005a0801ab900675080389789a0005208003df005a3c8012967038003234785400d8081f1590003a4805e511db8005a3a63ec001a434560008a02020c00ba08003fd01f7d8802e26c1fc003c080085f02861482b20803f3d00d92085c408006650036d880260800a4906a01c802808011ef0e6d6c8048086934002a08000711e229880a808093b500232881385e69680050180058000c081289b0002e0802408009e330f90880120bda9b1000004802408624c700007c801e0802753018530801208001cf080033703b01500242ef5d400103fe874001a080006503e17080a00801a23005af0800e9390340036080184d007e3880060803c170030dc804e1b7780013203eb24014208001eb527bc88036375ccc003c07200c00620801ad701d8108184080187104693883aa4b185c000607d4c8000a080095f9ef94c8056,
  0x8010510b189c807c334ddc0014081396700037c80300805215005ce480366d4f900042175f34000a22a178002008004a3016c58804208011591c3f8480a6080010d013518804a0803bad000694800c080015b87d7b4802a426bf800120e65dc004008001e701b5648018080913d0004a48020065c0c002a082bb1d0000e08034080215b00bb98802408002ab0d4850806c080202d0011b8801a081a6c001c080036dc9ef4c80a20800713005538800808010fd0585c8801e0800aab00194c802e028740000c0800425003d68807a034b6400a808279f100008c80de080084123144884ec55421002d01a5070000c035d08002808000fb013ba88030080f53500265880240508e0005a080013900c99c8006080e16d002a60804a080b7cb000d54800a76cf98003c08001c91adb4080de080094d6e391c800c0800dcd00375c800c080038b0e4c6c80240b98d4000c9df5b40012c3a7d00008,
  0x8004192c6e3881740643e002a00aa760012ccfa21800620811f4b00079c8052080169303d56080081c2e50002a404e3c00a601ac70000201a25400660800b511af2608024086ded10002088012080eac5002f5c801e08044fb0003f8803608075b9010afc802e270bd0012e080170f0049848052071370012c08425bf000138823c0327a00010080002b08000532d0b41002008007db0026008024080e323001e6880040950700026befe74003005b69c00ac08001b108001eb05f2bd00620faf4803d00800047037e1881e008025cd0257b880141b98200036080083f001d6c800c080341303c064800c08112f9000484805a09a70290000108048a50080001c8ccd18007e081d72b00009c80fc42a2fc000e0a621a5000008801808001993734c8804c0598b000120804be30009fc814a080078d0973c8806008050b70006a8802ac69e7c024e091a36700002884cc0800061080008307f3b100aa,
  0x9df12f000008802208005290566f4800c081e31d0000b480bc08001193844f4801ebbbcf8000c1cdef000340809c9d003ee880241616a0004203f3e400861024f00018069220004cd26768000c049a70000e0800359008414802407a29c001808013af0045ac803c03354400402094e400ae080570b0019f8804202841c0002080031d024680801608024dd00243c800208161fb00263080060843457000154807c080033d00ce94813414c2f4028601b0d8022a080184900cbbc81023eb480030072e080003c275e180022086d35700006c80300800ad90d4814801e080acaf0026e880120800827002dcc807e138768001e080f87b000e7c8008072c34001215b2d800220a0062900000c8032088e94b0000d0801c08059b1001ff8801e04836c0014781f4c000a081ad17000fc0806235b09c00300810bb30051748430080041b1506e4805a,
  0x805f350003fc80260fe4b00090c3529000241cd098000c0811ba50001908094522cd800020808a5b00157c80780801de102f38c80580e25e40042321b4000140800cf1002cf88036080412104db0480ba08011f50068c880220494dc001822c35c006205f000012608013ff0f42448120080049d2a7504840204987000960802b9701378c8018141884003c02093c002e08000897418408006080993b0001748014080116900103c805a08004fd01f538801c08001c900c2a08042080033500f66c801e08000716e0520802a080346d01ec6c80e40801ce100a824803c9fd4c4000e0480b0000a080059f00e0048030080010d0a3e6c806608005ad02f4f080e4080fe1d001518803606af8c00a80269ac000c080116300e994800e54c698003601cde4006604cd80001c080004f0d2918802408001150b0a00803608006490052d48050b41dd402f80a91040566,
  0x1b8fb8002a0804e9b01ef3c800e21d088001e0805c750008a48010083e5b500003c8036081763b001260803c080034704a0e8802c08001e70e225080be0800f31049a4c80c8545d04007808018b900408480820800ad958e870805c08001252da4d8802201dbbc008c022b34056413a29c0046019f08029cbe3e700006080aac90013b48016080268f08ea58800c08000df08001850aa2e100242abf58000c08000e5013ec0801e08005a717f1248012080083f15c420803202c6ec0064c0bf6400aa0899a870000e0804c045f18007e23e0ec004e0801343137f70801a08001c186f3cc80100800a8b006414806208003d730e6d8805438387000c00808c170007f0804e1c3064001c08020e70385a4801e0800025060ae080960890ae100012c803691c45801627bdc44034e031f98001808038d5028818807808000e50de97881084b850801dc020500002e08008bf0b5e6c8024,
  0x8004c1b7a4ac801a080093551d1d880f64b0eb4009a0c54780056080955700acac804006a94400500824d5500010c808e080163900a6e080c6080ace700174c828e0812bd5002c2880563bd934002808005c9004674805022eb2c00240800a390048148088089ae400fe0800049080005303294900122cf12c00241a077c003408039a10050dc800e1779f800061686f40084080024b103f548102041c80017e03d76401ce8e747800380c2c18005228c2e400020800e87006dd080469a3af40030080485b0197ac80320df580008208139970004148006080e36300657080ce08009a90271cc8054aa3c6c004208329a50001a880240802f4b04952083160de0e403560797f80024080051501c340801c5db5c800020b16ac00485c02ac00a0057b9400f808002d70a7f4481f60800139080015d020c590006080345700caec803c0c2544001e,
  0x8d1bc0036080472f000dc88018909df8009202f2e400a60801a3f002aa8801e0af6a400360805215001e3080380c3c8003a008002b30089408390080109d0122a0806203fc34000c03f94400220243000056aea0c4001661cf08001a08001cd01f45480340ddcac00260800b9900484080ac0809dc300034880b6034c7c0064085a6c50000e4801e080016f392928803219e11c004817f8b40064c9774c006205a35800520d43c4017c06c2d401da799cb8033a0800a6700621c800608073df000f78800e75d6ac002208004810403c880aa07946c002202451001c401a468005808000a70bc238803c080030526028080240905b8000209a98400041e759c007208018d125f2a88032080377500d67c802808002ab03e76c801a1a47a0009617b87c0090105d940112302a90014a,
  0x37ff74002008004cd020594801e0803f65000758802a0806d0f014504806a0800c6146d190802008529eb00005080780754400048080071f467a1081a208019790104648030027a5c00502e409c007008054df0056f4802a080011519b198803e0805ddd000544801c13f35c004ea0e5880012080095fa9044c805a272af0001ed4e43400aa047c00001008007c319ce6080864addcc00ac08053b900396c84d00800d8b113584803a08204bf000168804401b4a000b4081dd610007e8801e0801d7d02c2ac801e0800a9f00350080040ec238001a759ab4005208001b11fb8a0801e0295a4003e0800b2307bba8814a08050b700367c806a08002e702b80080060812ddf00057c80387515d4003402aa2c003c0816145001f4481dc67e6f400520802e3302b9088026203774000605e5700006081d74100049c8016033eb8006c08017bf0041a0801408014b7000c58800a,
  0x2b6cbc00f00800101012c0c806c04f77c00e60805e2b00d57080cc0801327004a98801208000bf034924803a080074f01bc60803601b7bc0042083a549000690802a0800fb503b7e48012050118005c0800aa9024100800c091958007e08035a101050480160800b5130e04080d80830dc3000090805608007c9854824812a570e7001040dfda8017a08000b5080025105614502b609487802d6080215b03bd6c8018080151f021ef4803c0800d1f0a8f54803608227fb0000a880200800593dd6b488022080086907ed148026484cd8000caa3b00005e0800a318c9ba48006086951500010880a41d83700016d695840110d2d7e4000a04f770001e372ec400740d7cd40036080011900fb00801c780d980018053ad8000e0dae6400be02f70000140819961000c98802e2c4e34000e17276000b4081a95d0003b8848c1f0be000340800be901c6988072,
  0x8000c11f8a3880087dc7080004c828c00066081885f0002f4802c08ff247000044815001b2140036080069d05baf0800a43bbac00060883df50000908042080061f003da480020800c250508a880a608006470565ec830609e4f0017a080006508000e572144d006c08003fb024d5c800e4474780012045ca40036080060723a058800608016d900814c801c17b6bc001a31b8e00064439848007e08015250014dc81da05ecc80102080153d32e9bc8062080acf100a460812c08010b10069c88016080023b033b7c80080800c7728f7448054b604c400103d5c0c0054080044f03af1480261fab70000c080d991002728801e091edc00240800a750bff2c8004080b3e10008dc80ba0800493027858805c06044001c819dd10058608008db7e5814801402942c003c0290d400160a2678002608121e100263c806602cd4000042085d8003e08903cd0000648034,
  0x4c404c001208043ed000bd0801202916c001e08004a9009e70810eb4792c00320800115018830800c0a9ce80012080a4e100a83480340801f1b01e62480265be140001c970db8007408018c70045a0805e3e32a4002c080992900dc9c83300b4bb4003608030fd08fe4081de08049df013b3c80620822031000a4081780810ff700129081f202c10c0008046d8400940fdb0c010e08fcb8003c26b320000665283c001a080009d075b2080120b87440036080166d0066508046110a3c001208000a302ac60800e17692400d60802351115038821e03643402200a02fc00d808001d300d5fc803c0803541016bfc80140800d2b002bac800a080030133ef28803211015c007808024cb122384800c08004cd00496c8024081881b0004fc8024087fad100001c802e0e8620003608001b170230c8050831aac004e021a280120028f280370,
  0x50d1802000802e5b008318833412b790002009cab37000010802a080016f00ea44800a01d838005612a8f4000c0802cef00106482040c1f54002408001bb020b0480240fb57c0016080050b047fa0802010412000760488c400600807af5001a94812608007eb002808800608017e102f37c800e044f0002a0080228500274080d0042660000609d1a9d00000c801e0800b5d058698802449b81000320ad95c002808110f50019d4808c89755c005abc515001181c3620002405f4d800d20800a7f06e2448008827aa40054d7c6bc001c29f43c000808052930017bc8046080ce99000888805408003f122a340817a6efdfc033637d820003c11341800060800a6700225c801a08016330cb5188036280b1c002a0802bf30b646881f201fd2c019626e458004a08052270077fc800c080078d5aebb480480a58140034,
  0xd8b28007425b16000360802db50223dc802e01aec8004e2846f4008c08073bd0165f482dc14565400d01cf01400ae08035a10143d080120807d59002094804a7c2a58003a0d5aec00b607a3a802200807a270001f880a408141b9000fb0804e052cc40022084caa5000030805a0a01dc005408027a704ae8c801a32c2a0005408004ff011758807e1ab2f400040225cc005443ec6c008c08006b9005fe4815a08002575c78408014087d88003430a2f0002009286d700001082f8081e335001b0080d408001cf080035b009429005aa9750c00640805deb0164dc81208f2be4009c080063d013584821c20d15c007e044df00006050424001e0800db7009ee880080f0518000c0801087007e40808e34596c000807df14000c08102ad0001e4800a046ab80062080032b044df481380808edb00db94801608098c9006ca88108,
  0x82f73100021085c654185c002208010a3018a8080861ac074001e082d65f0005f8805208d48c00260819b9d000188801898bcd800160c7a1c000820603c00a2080299b0a3d3880127d344c004e0bd808004008001f79df158803009ef2f5000018806c0801ea1000d208020080094d27bde0809408002f9075a0880302318e8002414f9d000060802da1009114800c038bd400380523f4007208011450012c880a608002bd00c30c80380804787001b3480a601f950023c057818002847a0780618075e58000c12e880005a28974c000e0800823951110805208018e50ae54c8018084207f000594802c61a78c000408004a30259bc8006080128f007890801408000d31b54e8802408015c505ec0080fa080ed3d000d2c802c0c835d1000004800c080035b02cc54801e08006470073a0803a080011b0eefa4800e7625b0001253a9bc00be4310700054,
  0x610e40012080269f00074080242d599800f08f9138008a043c1c001008005ab0c4494803e080003d0cfff8800c08001750459b080ba09dce4002e1be100008c081a7d3000218802203963c003c080052924f834805a08001d3395e08803e3a0e940436080a1c3000b7081b00800679137c70800e0800d55001594802460dde400580801aad01302c802a04864802a2081048d0002d4804607a178012808028bd051338801808421270002688018062a080022080377f0654548002023800000a067a0400680ce5b0900000480a613dbb0008c2ad6580030d431c8001286e35400280cfd1400120800fd9001d408078060d5000680848dd3000200800c08027350094188030050308000c02ddf000060807087009b3c8082080db6b00276080020215e400660920deb000010811408001910849b880280800c7705db8881b00801645002b3880b4,
  0x8472d300025880c8080058f010bf8808a0801ea100244480660ad9a80004080b435006b1080300824143000630803c080161b014b38803208056e700034480303cfb5400de12ef48013208c3a5b000034816e1939b8000408000b36f8730804201f5b4009c2c6334000215133001c808121250005e080b808009854014f0803c0800407018f18839608088d300021c801e08001bb26e35080120a98ec100000c80380800c9d00b4f48088080004f0800577091b5500184134cc0062080162502a12880880c3378014a0acb24006e0358e8000c08003c701a72080481159700006080177700133c8024080368b06cd6482260826fdb0004508026080011b0788b480060802acd040888803402b110000c03ab78001a0d2acc000a18075001088e7700025a23cfa40178363774000c0802ec3005ed481ce08007e1023508824c04fd100066080064d008ed480060802fcf00511880aa,
  0x85b4b0005a080392f00045c801a397fd8001e08001157a371c80d20802e85000c58801603df4400de0d20c0020609f90401b608001bb633b98800a0800955397a4c805a3d5900000c0809b8d000198804e080068319d4e4802608005c9118400801608004c798a954806808031c300949c8004020a9c02dc080007111c8bc80ae0397c801500f4e4800bc083c0df000470805a03cb0c000c08034450010048028080021d21375c802c42fcc4004e13e8c0004201e2a400a0080729b000c8480140e1e8c009c0800ae5001b64805e080ae71006d20802c0800445007408814808026f50461b880f80800269009368820208001370faddc8002088e6e5000100801808d490000605dbcc000a2ec5900008565f6000481000035822ef080220801ecb196d94807208031ff028698803208000ef02fdf480ca046470026c0fee58009a08410fb0002ac80d808001b712945c80f6,
  0x8003590eacec815a083db6b0000f0800e080051b8b27cc801806ef6c004c31c08c0074092fcc00f008002570f8d7c821a08faf330000308074509378001001d17800ea080007104092c80140fd0dc001802792c002a08016eb03fea880580d4c280036060a4400e418818400301a25540002100360001c7467a8005a20bf74001a08005b3004540806008001d38f4d0081a2025ac40264626b8c017c0fec5400727066280022080863f00089480060863b45000228800e080636700368c807008009fd00452480020802dc7000818805a8c9b9c004685b6d803b60800713010dfc80a20bdd18004c08019db0012c0804e08017b9008f1c8032080ddab0023c0803c08001cf0826288022080c383000dbc8002080e41700598080221be7b400a236571801e2abc40401500b8e0401bc9194b4000c0809da9003fa4800a,
  0x800edb010e1480e808014452e446c8080080366b003dcc800c0800bdd1a022480f01000013af28cc802820b0ec0006079b7800500925480034080021d02b98080080269b0002208002dd123d5c812ec42e90013e16870401aa6bf90002ee0801db700bc3c801813fffc005808001390156e4801208001cf08005a700b8e1002a05a1a4001e080008943fcb08012080112d002fc4805a0801471031d288002080c9af00328c8046255fa8003e08279dd0001c4806401acf401aa5e6e9000fc080b26d00016880a8082eac50008588024204c0000080802485000670800c080f2090004588006082d953000514801e080373f029db0802208139f1000114803008000bf214fec803c08000b509d26c806e21dcb800c6ac19e4000c080076d00f68c8198080370700a6cc8058080644f0012e48018080018d1c1ebc805a62af90009608005db0590dc801a08001b7080045d017c31018a08006df0b9b1481ce08001f7019560806e,
  0x2d214005a07fb3800240803a7902942080be080ebb10001d4802c086e8030000ac800a2d148800420215940006083112f0000d880420d113c000c0a0c18300000c804e03c0f000141159180190080015b04c8d88170630f9801140b08a00042098f99700001480c008285c100014c8070213b7c00300802fed04161c80300668dc00860803e650018708006082834001608027c1001278806208007510021ac8018087fc7b00001c80d60800cf12463188356081609700088c8046080003b1a3ee0800603f60c005c11be94004824603400580800fad00b4b481e002e3ec02dc031a3400080804c010004248016080307d00e0b8800808269ed000c08803c082ec5b000aa08084bbbd480006ae7b64006a098b9f5000018805608800e900006480303c58cc001e0be850002e0801525013b2480780800371080044f0168cd000e5ba70800420c995c018c,
  0x8006070052ec802c0803ad5001b8c8006020c3000060801ce1002a94801c0849ff10000e48068081b557000a0c809408fc2b100003c8054080061f00d2cc80a4812da4027a088f5001225c188c00107024ec00200e432c00780801b4f00d174805208002410753d8805c8ff86000a0a81fe000cc0801b73002658800e0806b7500ae6483a2591bc80024033160002224764400569086f0002e08010a512d83c8024080026569c864801e468570005a829fec004409548c00780802ccf00077c80e20814dcd0007e080ec0801b550013d880fc7410b0006a238a4c0122052868004008003f1003d3880780fe11800964df78400020bbbb800400806f610028f88048084081d000078800c040050003802500000344e07c8005408002ab01071080621562b4013c080553900078c83c60803325000f18800e1fa4a40018,
  0x37ab680032a1b594000c776114002408013ff0e2ea48042442700000a03fdbc001e4f50900006a7bb9c0020082f4290000c4801c02a8dc0048080179500ae0c804e09ab0000c808001390d49908316033b9401b00800b99004554801a0813f0d0033d0801e0800b938b4a048022033b70006608009ef1d9424801808023c900327c8024088f135000024806c0800727004bcc82100800c3100b70c8260080667d0017a480100800be9001adc80b00802a1d002e04800c0801127001034801e17b660003c0802db30255c88010080189b055098803808009d90f21f880300427b8004808ed3ef000068802ed0df7c00540d440c001808003a9047c948002080122b44183080580841e7b000180807a044764037e08002bd1e89908004116a7800903065b80084027660017c0800ef9025bf881360eb854006c08002236e66f4814610bce8009a0800c2f00255c8048,
  0xaf1180003c0839d510000c8800c1606d000a6027264023603ecc8012015eab801e608008530030648006025fa000ba7be29c0046d17ae00012022f5c002008003d7751a0c80c61cc67000164ccc8c001806744c00aec4c878001e2cc90400480800bf5176a24804408982b10000c481869c93c8009c081386b002060801c08060f5001ed880620819e8900008c801c080038f0066b480ba11ee480042080013301746c800e08048550028e8800608161b30020e4803437563c000832d73c003408000f108139c803c08017772c0becc084085684f00027c809e0800edb149ad0802801ec6000301db14000a208a0fed0000e482060805701000410810c08004eb06235881dc6b626001c608018130be52480065501280026105cf4007e08004cd00914080ac0834eb500007882240dea60002a08000295b05f4800a080029302a1988078,
  0x80bb09000cf8804808013ed0040e8810c08000f100fb40800808002f9262570805a082b04f000ca4802e02aa20010e100001f3d6eb48284063ebc000c734ccc0004080015b028ddc80442bf49c0012057df0002a07a204003408013c30017f4800e673f5800340800053080047f0bb351003c08002c52eab08806803e9d80036082973d0007b480dc995e7400380325540010080061f546b048078c5243400f0085512d00003c80bc026324000c024eb4000c481d14003a0819021000e88803c0800779006bd081f808000df1193a08182081e76f00008c81d8034d340078080221b02087482a8086b90500005c800c0491e4002e0800a7f007ff8809eaacdf4004804e7dc005e0800e216a3110804a080045d04792480220aff080012083acf30000b4807a080045571bcc080100800a8501c620804a122fe400e80800d81097a1c829a080023b01f9c880c00203e80044,
  0x84aa40026081df4500055080182fee8000cc0ed7e800343d6f8000320806bdb01232c8118080287500074480302600dc00420a74480012080add50033fc800608008ad0123a880900800fa7032a48808c01cb2000ee01ece401d40812e2f000804803e085b5650000a080300800cc7014ec080540800557031168801e0a5b9c003a08000ef02b45882661bc554036a06e808000601c83c000e08eb0790000208064080262900cb58801a080e75500070c804c2547fc00260800eb10074c0806a02febc001a08000a308001a502ba490136081821500056480140800133011fbc80520321000038175150003408129d90017e88020051aa80010080013700c708800608000e948516c801a108718007c764610000e0804e3503e804801e10a218004608001150800277027cfd005601a30001360811555002574838a080003b08000b310428100360ad6f4003601f5780020,
  0x41c08000408019c7092e2080120801a89000ccc800c0809ea1000324800e08015c100c848802a08088fd010edc807c48174c000845368c00480800b9b02a98c827c08013d5002d8c80e412adb4003608008db21f91081780354c0001a080634f0098b48082080008907225882220800a3d01674c8098080332f000af4810e08001c1028e2880421304b40046080008b05143880242621a00032080094924d19c801c080363b006e94801208018b907b2a0808a0b597400240800dff00192c80da5556b000280802a25005700801a08024df0499dc80ac05580c00ea08002bd02886081ee08027c506e3bc805e01ee2800f00806ff7016cf880080800b5d1e76e8801e13b6f4007826413404a4080341300943c80f608019b50010e8800608027370ea7f4801c0801a3f000bdc8054080006b0c86dc80a26d6b4800060862c3300003c801e08001070b69408020bb9c000064080033b2bf578800c8dfd200012,
  0x8067190008a0805a77c73c0002080021d47bfa88028080020b12d9c880d429c150000a080139d0268ec80ec069284009c08006fd382fb4818a081c54900013880141ad590002246377c0012039fa8002a08178c005a08051170211e0802a08840130000cc80c208061cd000928803c08002c51445308018032b6000e2080082100b60480481d273401f80806ffd00044481f408046b100120480040800af30017f4808c01ff1c006608008e9002738804607542c002a080049d0800511003e29002608013eb0024a48004093039700000c8008080a1e300034c806a08008050a1f10801808049d304608080320801003002114800609d8d8900001082581bf82000d6080388f00cb6481b8040364001c0800d1f31b2948032080199300c7d8805e08021b300116480ea080c5db0017888324080028d36fa50810e0fb1cc004408113ab001c3480d0084c7d100015c803802a434001e04ac60004e36218c004e,
  0x8009c700251480900801a69003f9c8056080049d7f8788800a084870900009c8012080327500108080b00800665089c20814208001eb020814800c03f72c000c0a5b0bf00000c80507c774c0024081270d0006048084089f8b300002c806c080240b0dbc04801208c6f37000080801808026830c87b0808adda73400b208011fb005c288050084d1b5000158809062e4f801420801693085f7482163c49c8014408000590800061042c61008008001390c9220802a229744002a39cc28001261aca4002408002f5005684812408004270615e4808419508402e20800745008d18803002824800141aafb00024080219700141880060801655003c8c8072080b81900b168812a080dd69000aec804206e6a0001ec52c14002008b7ca9000014800c080eac00302cd36400120800611d979688048080227f0013d880900ac52fd0000088384136f30003003ca30001250b3c4000a0800923058bd8806c,
  0x801a21066f9881fe08d21990000348106080289f0147c081d60804f75002bdc807e08001190a9bc880300804fcf000c38800a0807d3900450c80180800139089694800c3fb6f40012080159100a368803e080107b012e5c809a783fa801f40800b9b0171a0800c0a976800484555b8003a368c4c00140790f4000a08003592413c88030080146b004068801a2f7974004007de2c003808017ff00527c8022080002f0800175793c8100240fa30800683cf15800166336fc004808027550035dc801a0801675129f88834e080a4ff0007f4825e0bcf2000040877b1b000108801ebef0440018080d9b5001cec8066080016f08002cf01d2e1001402b4a800a004b258003005efc8003c0800259095220800268257c00720800599d499d8805e0801025001b3c801408038350007b4803c08024170433cc80160217500032b65094009a142de8012c191dc00210080007fca7be081ce,
  0x1fa20005808084a90001b0801e362a8400240d39a4005693a480000608013870077ec800a08001e71af9a080b40814227002aa8802009f1033000008800c040720008254bf7c00780d63ec00381800007080006d49b31d0090080051b00b7048018080a5dd000524805409490b900001c801c0802e6f001be481520800f25148718832a3e46d403f60843181000128802a08c2fb7000034800404fb540038a9778c00400803c1101d94c804208289730000a8802c08000a308001611790010052080006108001bb05b9150066275670005c0813997000308802809e7a800f62db1e400725342b800080800eed0084c880120801139000d34801e08001af08001b100ad990028080ab0b002238804404def0008e0802b6d0267b4800208016db003050801609d7ac003c08211a500057c80140801105002f14814810db44011a08320e7000240822408006f1012158800a05e944004489e43c00ee10bc00011c,
  0x80efb300302480480807af9000294803e02b26800460801d410b199c806c05643c014a0296d00102a64e2c03d8bad3740218260ecc00043b44a400140801afb0019cc808208001cd00910880448178b00036080550700ccac801008004fd0151bc808c08004a9004844801e080f605000f50807076c950001a081c2310005548036220bd000120801a7d129f1c801e1f2d9000481625c00010080059f00bbe0800cc85578000e08074b100020c801e0801ca3040190802408000610eb7f8800c0800b89002d70800c0305680064082197d000090802c0808a23009aa88060084c5800e2080051508005a700819d005408000530a16048114080074b0021fc844a89d6f002640818955001608802c05c81000820814b3300033c80080b0a1c00600f9f34002a0800095080010f144d59002a08248e30004f4807608039af000f7880020938ec001eb97c58006c0803e11013ab08018,
  0x82d941000078805c08006fd0275208028081a8a300009081040db3b8029a5fdb44004808003d70067848046854b98004a08022f7005044806a0800ac10334508108095e80003208004631208e480240800c6d0054c4801c97536c003608001df0b3cd08048a1e0e00026b08184003a080b8eb00096080087844b0007c434fe801d408001bb00b6d0801e1d2e3c000c0873b0500015c806201b6e8003a01ca0401be080c3bf002c78801e958aec005a04a828016c08004a300bb2082cc080023302da888012080077900d54c800601cbe80010081f6930001088014117e300010080481d00159080800a3c30009a08002e300ce6480aa0323c8006a080044f12485480d408b2037000014801608003550066008032082d5db00052480280800bfb00bbec800608000f1080011926f641001a080082700a4bc801c056c1c00ce08002f5050908805a0bd075900000480220894c090000c08006,
  0x80402b0010a0805e0800823038a24803008037f703438c8002080d7150065c0802408017a5006688805a1a6c5c0034080031300882c802a080543b00073880060800971011d548036080281b007d7080060802fb30005ac800208000e30800a31010401001203690400700e022c007204bc7800c60811bf10022bc802a2693b800685251880072bf4acc00343104dc00060805a130004b0800c08009f5004638800c080040774fa608074080042531080880c60862e4004c2f4474003c0813c39001c8c80420804a7d021e58801208007bb0db0b480180801e8900498c809627ad2802ba080005908000830872bd049e9df4f8007694a4e4001e01ab800044083b10b000068806a12a62c0072080015d0e28c080742d351800046e439000060a98cc003c08000c10312fc804ab10b18000a080010d08002870a8c6d002409463bd00002480060658b00008080b1070004c0800a0268d4002a,
  0x2f2c400182e3c0c0004935874001e1843f80068080059958da58804c080d2bf002c70803c08007eb0078d88018080022300ad588096080240b00180c806e92daa0003a1608b40002387ff800420801b4f0bee64802a62f890001e68cedc01a20e6fd000a407ae88001c080038f005cd0805017b8d001c22c5d4401bc036e2c028e0802e79010bc88072085240f00004c8052080f563000c908062080386f000454813e08001c10136f0800a27b244001808024411187dc802408004553c5064800e0c2428009414e080002a1b0dbc001808003350920c4804205ba5800121e851400921e06b00004dbe8f8000619e93c002408006f100cccc8042080189b0bdab0800c08059bd004788800c0803fd3000420807e10fdc4000c0800269053b2c8024c71724020008023c9001c8480580c7c140536778da80024,
  0x8051cb001c8c801a268aa8004c08082df0003c0800c08000fb29b0688002473a340010080c2a7000e4c800801ea1c004c49f1ac00380802fed00062c808a08634bd00009880a2080698902338480160867a990000488032065f8c00300807d77003c8c808208006230a55a0835c0801db3003ae8841408008db4b964081680800dc705c930801808000d324e740805207d9c4003055c164000c08002a101ffa4802c0847f8900007c802423a7e400701608cc00060801159001728800c080028357af8080482b97d00006054f54001a08121210002b08054081196f002408805a90064c0028080125f2f217c8018080b4bf0016d4801e038c2800060800fad00bebc80504e413c001e08023d5109d3080fa2250e400680959a400065d5d2000820a9c44006008000591e2874818c080001316632c80449a6534002a08002f58bbfc8807c15651005302586700012,
  0x84f0fd0000c880045c4e10001a20353c00220769680014080011910b77080780800fe90052a081b6810404029a19fc0000520cb82c00200bc11c001608139b50003f081dc085ba7500011880720ef3140060087ab7300008c80040a7dfc006c080bc45000444806008003fd1d1d14811c0899c8b00002c80c40800c4103531c800208015290063b0803a940f74000c04106400d20800011080009516da01001408001990fbc98800a080011b01d9ac805408009350ef9648032080395b039d888036080033710f94c8016949da00066083e55100033c8020080006580fca4863408082c7004e54801206df3800c808004e1002f08802a08014450188fc805a11af500028061c20007a08368400120801723004258803a080027701ca34802007d85400300800b6500184c80ea1a822000104e2280000e3cbbc400100800d13004ac4808c0801c8b034c2480580280bc0078,
  0x8016e1004bfc805c0826b9d00088c80240803a4000c08034c900568c8042080220f002e3080282496c0001e080032900bf94800608004cdafc728801408002a10086f0802e0800e8f00396c807a0800acf0080808012b5741c0082043ff8000e0808cc50001b480e2413598007a08008db20189c800c06c34c0018096cac002a08003d7073e888040026ce8004e02be24004e0800407007170827023bad0001408010730051e884740800c8303f74080240805363020918807c08017cb01c80080242e8c1801740824fcb00009080320805cbd00fd6c802e54b0100014080335b001258805408001b71e694080100800e9505a360800608005e701b1a4801a0800fef0202608064089089300007880260839533000674802205f958012008000a70165a881380de9a800aa01e8a400340802bf90140c480965a405001020a1484007a08019330efa08801008000b308001bb01a56900180805cc30010388038,
  0x6253c00641afc04004819dfac001208004b1003ff08042080109100417c801a080004308001b11af2490018080069d0755788046080118101a6dc80a8b51994004e08000f10a6590807a306fbc0030080943f001694802804b0b4002a0800935001b78801a084fd6300004c80dc080010108003f5010705005c0801813150464805e08000a308182880b008006d9871bf8816c080015d6d2c0083500cfce0004c080872f00b7a8800e032e6400480801c1302e594801015bb5c001e1bc24000c0218c4000662259cc0008086622300002c80b208002b3043800804a08040df000464802204f788002008518210002f8802208342d9000084801a881530007808282b3000c80801847029000180808bd50028608022087e6e50000cc80203036c4002201b4c800329db8ec00360d2f0802aa0801db30021cc8018091a01d00002485a65c01780056046654001e08002593ba5b08052,
  0x8016f90012e080d20fb5ac005435021c00d004149c0084081ca1500114c805053e19c00300b4eec00720800b1b001618801c08001f700c8d0806e05aa2400065abc08000c0804393030110806408252cb000d98806804a668002e08000c7080019906848500900801da5005a6c8032158908000408027c1001050804a12f3d400060800a21021b90800c4ef778000a08007c33ffd2c820008000591b676c81600800f6b31332c829a21bf10002c0800185010498807e08002b3005dac814a027358009684a3dc01f8080830b0002a48010086b22d00003c80080456040028310c14001801f0bc002a8a9498003808009710073788004035eb000a4083d80d0000b8805e080013308003cb00cb9500381ab67c003c083981100007c809608033a1064d18805208000ad2378dc8012081cb0d000cf08060080020b00c090804e271074019a08010390d30a082f4169c580186,
  0x15e8a4001e0878280012086271300021c81ee08070390017a8800608005d50047cc803454729c006008001c91588a4803814d2e4006a080003d19acd080260801a03095c148036597208005802b54800d2211fec05a205fbc0002808000f1015e7080620800ffd0090ec800c0803761003b3c80a221ab7000220608340036080f2a7000120807409ce98011808001750238f880060802363012d44800601c89000660f19740026180178002a08eda1300002c808ad2ce90000408002ab2bc96880b4080012506060080920667c4000a080006104657880303115f800c001b0a800080855b4d000058801e148234002a05ade80036084dec10001c480a0080028d08002d70086950050041d04009a0d5cd801be08001b7bda18480e2082e921000ac884500668e8001208354a700005480500882e950000bc80160805f57003f1880140808b070142908018,
  0x9328801449f4d10006808002833fdf008004080010f018e2880249d299000a20802e39000c6c804808009590122048030088dead0000b48198080152b004b24819208000e31cf9f882c008006530034b8807c080cc910001b0800e3cb26400640800a67047a2480260807baf004d80806608074890024dc80420800f530062b08082ad37240020080038b01525c80160570c0000808092ab003a708028086f8570001e0800811ae500072183ba4003a37eee8005c07aa40004c08bd35500004880200477e8014a081432900350c8022080010f014fd08030088af650000308056080132704b30480ba1322300102047abc02a008005ad868dbc81f208031db030ba880060f2254002e02178000960807bf10003248042021ed000180843993000060807e08096fd0008ac8050875ce4000401effc003c0980dc000608000df23bab880122bf9ec00ea258a80001e,
  0x6e20c00a04056540024034674006c0800e170032f480b00630bc011ead146800380655b8003cb97a30013608004a3003804802a080035f00fdb0801a0c68bc004004f644000201e6880006068a4c0072131638001c998190009e080123100503c80b425a7740036115fa0001c0c35b80006024024003c080588d001e6c800e080358f07a40880660806cc70007fc80d018ba2400300c8b2c02120806fd3010a6883f00272f802ee1738f40004080035b0424d4803c08008cb001e0c80060809e17004d10803c1e6bb8000e08006ad0039dc801e39ef00001e1ded6c001608358b10002e8801208005c901035c802a080060d026760803608030a900d98c808409621c00081906dc004c0809b630002ac809ecccb7800c6080c49d002bac801e0800abd04c90080300800577003c2080460801c2703b2d480de,
  0x8048e50012bc81b6080dd570013a0801008009851eeac080020801229324c2c8048080010112b96c8070080dac300057c804a080179503fdd8805e08108110003b4804408086e90110e48058035064000608080e100058880120802c5905000480120800cf71376d080308c7ed0003e09b4c150000148016080721900157880e4080496303be20804842d1700020437ed000580813b89000a2082720803995006ed4831c0801e6d0097bc80ea23ca90000c08037f30081d8800e1f865c001e08001bb00bec080d807c5b0002a045cbc01ba080644f000dc88012077ff4000802231c0016180918004e080026b01188c802c0801e490050fc80b24d06d0005a0800761003e7c80b61a28500006081406f000cbc8012035b40001e080026900f184805e080089b00a788802408000110e3e808212080193318fae483700801655000a44801804cdac0012080015103487880441ac2600028236910006e,
  0x19f870002808002c5295e00800c080174101fcc8801a01ec4c0046080007111bc98801e0800829006cb48036080616f001f808012100002f2fdbf4803e0a19200010086484f0000c0809208001e70d50a48022080ab730002b880b60818d450001cc809a086715f0000488146866014028245fcf800460800aed04a5bc8008080011908001bb01a39d0148080eeab0001ec80144c334c036a130e0000200800923006ac080f401fcf8003809ccb0500000880046e53e0000e149ee40048ba7cf4002e046938001e109014005a080059333268880a20263ac000c2a65c40054081b57d0001d480500dd1c40064080206301149c8014c64294004c1f5f0c001e023700001e0595140132080006705e5608116095224025c206de401160e191000de0801877003cc480c4080080f001c1480aa0800c7301f0a88022080b087007194802a0802d490061e080aa,
  0x8009d90f39b0804cbcb308003e0800283015cc48010080220901f1c482c6067bd000226c293400ce0ec5f0004002cf7000780807d77009300800202e844005e08003357011c080480289b0006c07b588002008003fd007b98806c080078d0a43c0809a1c50e4052807ad24003e0804a7d0014c0805a01d2dc0024106954000c080025101afe4801c08000ad7519448032116b10004808005cf006580803c0858a6f0000f8802a080089f013f94824408000a706bc3480ae0800abd0032d0803c08031c3039c78800c080001f0738c080800809041002a40810014e4400018db7a10003e08042dd0069dc803c08000bf0800281037ba5003ac9d51800aa031b5c0036083cdf10000e8837008001d30204d880080802eb700bc9880700475c8005c0294e0001e01e73c0060080055101958c8184080023300d59c81a01d94ac000aac5d3801260802b13007a3480b6,
  0xd824000aa61b2e4001c08004a300d1ac801a080010f046b8081240800fbb0dc48880540801afb003a50802408000b3230898803eb8190c0238051e64008a08043f900220880660801f97002b5c800e3dd120013223e04c022008003f10e46e480ce1965e0010808013572c14d080ee08001eb010e248002096ef0000408016070015d8804208040eb02766c80560833f85000118801808082c70160788010029658000c04a8b0002408005650042d88084080024101194080f203e4bc004c101bec003208003f50069e0802a08018c1000a6480540800737028d14835a7eccb000bed004ac000c08038d70145bc8006080838f010ef08044080b3810003b8801002d2e8003c7a0130006806e2a003d83433d0002a18993400540801f1b00177480340acbfc00082f61ac007cb182ec002a1aee300030080645d00e8b0801e01a8d40002,
  0x8000e3760f20c05005a8c0004e0821fc100065c803608049e10021c88006080154300209c8004085f53f000054807e1a80f8002c084f5710003508012046ba4004e129790006608c3fc700001482aa8f4090010a2c85a4000a080759d001758803e0802ddf04f394804003111c0068083f8a70000ac80101e9534002c57ce74004208000c501be80807c082e849000738805008001eb0bc8488034080001f08000290e808100ae054f3c003208005db006c40801208008ef00443c80d808005573e08f4806419383c00180804a230409ec80480a58c0500000c809c0800443004e0c8002080089f00797880ac080299b01c590805a4307ac00f0081315700026482cc08b4169000014815411709c00b608a81fd0000b08100080540d01b5108264085f657000168804a01e23c00040877441000084801e19ee100038080052900418080061be57c00401614fc001408006a355fd3c8024080251304955c8022,
  0x800cb9006de4800a080161501d9d0800eb661ac002e080c4010002e8800e08094c30004e48006c7db100042082364d000b2c80340802135008b8c806e3e9818000c08005e798e5b0803603d6c400ac0800acf0407f480c60c7e00005614770c017808005fb08007c900272500720801d7503108080420456b4003c0807f3d00030c80500c95a400de0801525008f1881ba49169400c208003c7004a5080240809581000e0880ccafb410019edb948400581a985c00140800ce5008674813003abcc014608000a308003fb069eb100040f2da8007eb79a44006c04098c002c1b250c00160414900008080045d08006d9003aa1005276296c0012080c3e30067c881b60251ac001804013400240bef8c002c0804a890006dc80ae3e2180037245ce140172183fa80002058c54005a083444b00010080700801a2f0052e0804e01ce840012,
  0x80024b039924806808009ad001dfc8192060ba800d60802db5000fcc80140806697003f1480420805afd00113080523dd9f4017401c2cc003801e154003c08007cf03014c80e408024dd007b8c804c30cb4c000842a2dc01f6082961d0006008300cfd8000038038fb0005e0816b1d002b44800810dca40046080014b00bce8803e630c8c0010080067f01265480143ef30c003608068d700b548808a06d04c004e08024d900078880400808963000858800808025cd0008488040034fc8004a0caad4005e080059300526880146b63f0001e0800139080050300c1b500c608011d70193e8801c0800ce50061b080ce13f97c0022182df0027631e42c00c208058df0030808028080033b005d30802608433db00024480120800b7b0254c0803608045f700050c816e088d7800b40821c610006b081f69ed7d401920802a6b04f20080fc08004930556c881b605dd8c005c,
  0x8000ef080015d045c49000208286d500068c800a0800a39005c7080720800fe908adbc800e08036e9004750802a258764000a13246800f8205358000c08005c900b2a080400801979027d20800e0802327001c7c801e06981800de9ea6ac002208141a3001a58806e0825a0f0010dc800c08002ab0a50dc80300801003001904800a4b98a000b00801e89000e80802408033cb001568801e08034d30341d4800a0802ff5008958800e0801b7f0008248004026fdc007a0801f01009bf0817a080a72300133c80f60808ce90127d0819e0dbd2401ae0802947000f18806e08012af06ebe481f819ce44003008fadef000014800a08000b301588880023c86540064093204001e032d30002608007ed008b9c801e0494a8001e6f069400a0080020b080dcc8012130878002a264d140018022cec0060080065b2afa4480127bbe8000b45c44f8002008003ad6136b8801e0863b6b0001048040,
  0x21b40c012228197800e40804c6100769080d208014b7002b6c827c039c140252162e9001504c57f0000605d37c003a082d6b50000908018083a751000300804e0806227002cc48090080007f112fd48062081106b000380804608008db1346ac804890749400420801d3f06ac208002034694000a08000f10213a8806608006410f58a480182a003c0018399fe40038020eb401fe080011908001330e36f103d608000830afdac802601e428001e0f72a4002e080071300642080500800b9900da008040318480000c0800823073578806e0235b400960803fcd0352a080161d934c004208045d90014d0802a02664c00a230a668000208026f50015ac803c0800e3b0dbc5c815008278a500079481180da3040062082c97d0001d88028055998000e31b37c002e08012b90b3040802c080141b05e7488154be56c001b6080169700e40c82ac08015410033b4826a,
  0x180000b8fede8802002c9d80334082248300054081520803e7700859c801e08011ab258f20808416008802445e26f0001a080001d08001b10d82fd001205081800180c798800121dd29c003406347400121a5e7800027fdaac002a0804eaf000740800a0acf8c007ea991100012155ab4000620dc000012248e1400624b24b8003c06b26000b20800b5d003b048002080002508001b70844b900b208002ef2eaa0c804a0885aff00004085aa04350c00ec08059b1001a6c80220817c5d001290806c080142f0133f88012a4b8cc007a0801727055460801608002ab0178bc802a080120d0220e0801a08007db01ea3c805a089c2fb000028805e240d14003003720c001a01f198018c3970d000c4d15f3800ae0805efd0014c480060800313d1e7a080120801db3002394808c129614000c33aa2c005408ecdeb00001c80300faffc0094,
  0x1c94c018a08008f95953208036a792bc002a124320005a514fd4005a689f58001e08008a516341c80627ea988003c197cc000280817fa50010b080620b2da400120c39e8001608000251a3e5c8048080147100705c801a1306e800728dbbdc000c097c38100001c8004080e96300195c800608043cf0003a88026023e7c000a9cc498002003740800180803367000c98801603429c0066080052900a2c0801e01a6ac00603128940098049e44031ec9cba80124080166f001b30807aabaf9c0024051f14002a0810e490011808030174020002208188750000cc804e08001255df0c0805a08e767900003c802a0800161035f28801e080011501d24480480804e05008db4804208054a90008e8800c04341000380801ea101462080180800e750035f080fa091ac4007e083ba7f0000c0802a082926f00012c812c080ffa9001af48156,
  0x1964e8001814bd28000c0850ba5000060809c080260b087bb8808008008dd0bacc8802e7a303400560802aeb0226a080e401dd980006088bc5100005c80100801ee30014dc80447cc424001037e96c001e08035dd07c9c88018080039700e8c8803c0815265000de0800c4896a8008a02dad4002c25ea1c0052080015d552d988012a0974c009e031358042c0803ca70032c08460081dc89000a808006044db4001804019400500809d9f0050848052054600002a08089fb000f24803c8ae3f400c61feca800080808cab00a478800a080e77f0068f4801a286cf0003a080109300a6bc80506078d40094c01ee40018516f0c001a09be1000224474bc000687c4e0002c080008909ac8880468d8f940024388efc00780800b29013074803208000b3358220805a0f673400362f344001020801693004d9c8624,
  0x8006070c993880ca080470f0024cc800c01ccd401921fc518005608002ef50d764801cba8e44003e0924f7900002880ea0561f40028083ae6d000444801408238450001ac812c0808951000b74804605ab8800140c551000540c7bf8000a0800bb9063a5c8002080619d000b90801204291c012408027ef01cfd480fc0a2edc051005b0d400200802a1301e71c80b202eff8000608029d50045cc80620801a2d0099f88048081c5ad0003f8808a86826400300800edb0121c4802208051cb00a1d081080800013080019111b801005a04308c00a433b6ec003a08004ff11ab7080080801ae30a4c80801e17b43c005208011ef2d6ae0802a08006cd027954808a080009d08c2f8801486ebb0002a0803a1500b41c801211b3b80004080005302b9b0805008012b5008e108036080686b000ebc828e0800dc71aeec8853408006a3c22a00803c57e1b8004c0802fed00a5f080840800a31282f788060,
  0x801f85028b04801e044c50001c5e0fc800742f74d0009a08008ad019d0480249986dc003208012b900377080400aab50001aac75b4005a08002e703d62880ee080a4210001d48038ad79f402aa03586802e408001b7068b0080580842da3000090807ed2204c000e080dbeb000f58801e08353e700005c800a08008711f6e48800c0804fd9009330802c04ccb8014810000292cff588084080139333f7e0801a08000ef39650c8022080bb9d0004c88062089b67b00007480120803cf705ed80812c0657e800820e9a0c011c083fdbb00025c800a080016701c6f88026080175d0bedec804c04902c00d408008a55f4d6c80ea0800557032e1880284283b80038131a28001c447480026c0807fcf00216880180804955029a88801c080040f00ec4080180805f27024ed080bc0fa8b8002e0405b40138051fcc00620800139386e2880ea080a40f00374c8280150d8c00ce,
  0x800e5d002cec80ac080069d013bfc803e09b03d10000108004027fa8004a030a6c00580804adb021084821e03fc0803e4080006d080016f303101005205c2ec00020c59380010029d78001e0804eb5005c04800c08151550000b4802ccfe1c4003c6a75dc005a35ebe0002808013af002b50804408030d700072880642cc4c0000c08370090000d880060800be112edb4804e080001f080025710800100542a41880030080065b01a1a8801e0800b9399e5bc80320812ec9000118801c56d720005a0800955018d8c814a08000e308001850aa179002008077710079b8819c080007126cca0817407f0c803de0845bbd00005481440800a310682bc80b6036bc800647c3800001e080422900ff3c80260c21f800420846a65000044801c080059f27b8a4803c082a499000624803208001b14ea360801215269c00ae06a820000a9e81ac0074080130d001b4480120803d37000ec080d893a3700042,
  0x33b9800460960f37000024829c080413b02c53c83ee79a4d8004208050b700635480786e7f54001a301c9000280807ded00654080140803437004178800a089723100003c803c0801b91003bc4809601b8a000a8084c6ab0000308182aaa1e400180b0e9c002e080008902cb80800808002d7518d10800a0800a99076a948038022eec00a22edc680028a86948000808003a90e31c8802a08976cd00006481ba080085900b58081b8080094d003230808403fa880046080276d0c1a4c83d40809b3500057480d2392630001008001e7008610801e080472f017dcc800c01c5b4004804e414000e0800a9f002e7080700805b3d0011d08012214fd4003808075a70001fc807608001f737f470800c9bb938000e3a435c0022080034712fca8802608093b500b57c80de080078b06cbf080424495540156080886700fa0082260625d4005a27ab000030080181d000c60803e,
  0x7346800ea0c6755700000481e0287aac00065c62b8001c13b45000060800e7d04f56c80060801d7b000a088006032ba4000808a9140004052ca400ec3ac57c0006066230001c08003a9007d88805002c6480042082894b00005c804008014d5017b8c8048080172300ca5c809008043e1005004804844d23400de08003d100d788838008024f51180e882620801147183b64800c08000a7186bf4802c03fcc4000608004a959c7988004082c24b000150801e080835101632c8008082ca8f00025c80160a8108006e28e32c00b40ac1140172080079f5b02f0801a0800d8b153164800a0a165800480800e170fad58809c080169f00a5c0803e080025f04504c805e08157190020e88018080020b008208800e187dd4009c2d11fc0010080015106e0948134088151700004c80660c4910002403cfc8006408000590800283098ee1006608014b102694c802008019b1002744801e,
  0x69ba9802f808ad5a50000488194090ead900002081ae080263b0022d48012080139d03642081a4080041908004eb005d490276d0839c001e08088a5000ff0802a08541670002c4801e0803835026ee080140d4578001e0826a85000214801032856c000e021800001e0800c2f6fc9048060086fcfd0000ec805e08094c3001fc8800808021dd118e8880362f30840006080164502ecc08018aaebd0006c0800db70213888034080433900051080da08b77400a01d95ec0092080219708b9188334cb925000480800bdd01be40825a0800b9b004d8c80d20fb938000606f1fc000a6ef2c8001a0800607087ac4801008004451c6e0c80080ca6989000004804808008ef210fd4807208052c70003108006081085f00049c801ca0218c00141288ac00220834c000780803feb001bf0800808014a100f8c080160226440048022f8c0012066ba0002670b5d400eed3ae080218,
  0x800f47022f9c810c080b26d000174801a3d4f800036080106900dcac803c071374002aa818f80070082ff570009a8800c0803f0d0016b08042080001f77e9bc8084082d5f9000084801408024df00230c80700823329000084800e080058f36e42080166da7cc00306d95cc001a08138950011e0802e08000b50800329033c85002a080001d123750800202188400187b2e8401b40819b3d00039c801e023088004a0802bbd002d7485ac0802b7b03d004828208000a355ef08808a089a525000104803c05828c001c9504e4001a08005ad0cce30805871f4c000060802cb303c4a4805a093c00001a30191c00040801393005b74801e0813f270000d8800e50f0740016680940001208019db01ade4803008007370024548012082a0e30000a8802a113eec004834b204003c37f764004e0800ab5421620802a42bdcc0026080004f113000805408007610023d8804c0254400044,
  0x14e7b8006801a2880004080013909606080180801b4f018390804e4f65b400fcc15414000c0664bc004e5862a8027e0802fc30006048364080010704ecfc806e0800f6b2c7f98804808032cb00d778805808000670b5758800c0c98100008474b20002e7496940006044a48009e1af51c028008072a3016b9c800c323b740002080067900bf6080280cd830000c080013d080040703832900120805675001fec80300801c810b0e8c809e0819cb1000c28802a08ea2b7000014800a0800fef0cb7f08002080224b000f348060080a3db00764c80520801d69014f2880a4080e8e5000b20802808070ff002790803862aca000300800e4b0deec0804c080194900f64882e408000c1087920802e125d54006802c78c002e0801837061008801808044ad052758809601c824005a08009f5025f68804a267e8c009c08036f700b3d483a6723bd0005a7f8cfc003c08076db0125dc805c,
  0x1dfac002a1acf70004808003f50270c08002102514000403f2940074038e7c00220800883018f1880b6080130706476c81840806f2f000324848e0805c0f00a8088130080036dca1148800ed556e40084c160dc00060801145005c08800a0830d490008ac800c021b9400380844c330000f48024080384704426c80725d94a00010080038b0508808086a4042c000a04386000b4033048001e0dfcbc0086080076d0328f0807008006d90b1c30805008026c302c3b080580802f0905c88080b40802ee70012d8800c080007108000fb0f6001000e02f5cc002e08003a901de68808008000b508007ed01977900a20444a4006a080864d0002d081882967a001ec080085f015c588012088e8c1000034805a080046300e63081f20800b650028dc800a33646800081a4d58004c0817527000cf0805008196d5001eb080f608695c000a21aa7000de02016c008c08a268500004480b2,
  0x83807b00009c801408070f900c64481f20800409011828862e08013ed0089c4802a08008714f4b68803645db3c000e187790005208003b9c1b8ac810835e35c00606dbccc005608002dd0217f0805262592c0032080df09001e588030080035523eee8803a080004f02fed4800eb3f1e800600237680070080034700bce8800208b8e8500001c8012524950001853e780006c081b9530014d8800aa4316c0032086ff0003008229e100041080580800eb90634e08218134e70015c080049d0286e88372080244d00118c806a0800493007f80802a39d9a400260801c090029e0803408033ad034308804808000b3017028809262fd7c0070080029301830c809220f2c0003c080c7a50079e8802a12c4c4001e0962a8000a080004308001fd05f76d007208011ab06bc4081b2080300d0801dc800a080b6b1004bd8801a11223400586269c4002a08057af000bd0802c0a4048000a,
  0x7dbc34004e0ed190002a065af4000a081075d0012488018b79618004a0835a01000094805e05c1a80006080006d08001cd1a25e50024082393b0001d4802608009c7001d48808809ff780024080062f019770805411b4280042080061f002bbc80628d7d60007063c480010a08003c71795948036080009708002b3077e01003a080554f001524806604b54000e4080006b080010110f4890030816bb8002c14a4400022bcf25c005a08007cd002a78862c08c1bcb000070800c02d668002a640a6c00480800a850125e480d8080026503ce2480164e9e880066080811d00d9a4801e05625000246010f800020841ae500025c809c0800fd100e0a4805403dfdc000a2cc370002a08000df0fb67c803c0b31cc00140f0a6c006a080017f0128b8801e080134f3db42c80300802c39000c54806e14317000100808eff00027080140da888003008021b50ee748800a,
  0x455be0004203b0f400380801933001e5c80241ccc6c003c080015d01778cc01e080f281000190800a0802abb03654c800c0800943067e9c808ad63cb0014006955000187bfe00012c08014b7222898809a0800dff01be3480d80801dc500192c844a080132d06a230816e080177b0397a4805a0800cc70120608098ba17b00036251b1c001095c694000c025ac40006081e0070000c0802a6941dc00120e26c8000603df14000e253ae000820815fa300023480f20e6ac800301fe308004203bf3c0072080d015001490800cb2f4f8000c46144000e408001678fca28800c080494500322082a008edf7300002081021137f4024c05c92c03420800709004f008010080004708000591f5361000c098093b000018800c332790001208013450145d480c0083d0c0006080041b07350080a80527d0001804278000d87418100002,
  0x80529d0020d086bc080109d00aa9880180800fb503dfa8800c081d12f000730810217c6ec00645ce104000ea963280064080403103c900801a080ac09000254804809635c000a0800fd90070f880c0756e8800089cb3c8009401d9d00006080092b26421c8092080005308000ad4728410084d21dc80016115f2c0024a6979400cc080103d001c8c800e0801a2102d790802a083b0ef0003d482d4158eec005a066a20003820c8d000124be1340024080b8c7002b6c80d008016ed05a53480620a0d2003ae080078b0e878c801cc513cc0096080160f0e8da0808408005fb633018801e7cd04c0008080d0ab0010f4801208003e5006a588034809580006608008e101fc2c805c080cd63000ae482880800cb901fe7c80129841a801a20865629000144801e0d14a80024897c00006065a54000e0783680009c0800133cbd1588004080d3c9000e408030,
  0x18fa780006ab07f4002a04d46800300315b80042080074f166bac8042082296d000640801e077c2c000c0800b57002024810c080023309f54c80c2080089b0f20b0822208125a1001004809a08000a33db6a881b80801f390de818801c080019108003b301f891001e48c24c0030080009708000c102cc0500320800095062570800c080034716fee8803a08045ad001cd4800e01fb28008a081f2c01500801aa7000a0c807c08002690800859007efd000c60ef4c00062e1d7800f004a53803f035cb98006605d6240002276148005207e8f4003844233400120800515279e908064080143b08299880562b38d400a66f0090004a0800a49814c0480b21367e801e6080199907dd2480060804b0d0004e0803008010fd12b280802634817c0052023790003008004090d11f080680801de101cd60808a080b82d0065d4805808096a1002db4803e1d43a00030080011500f6408028,
  0x8000fb1a322c80728882d0000e08260530003f4809a2bb30002c6080038b02363c80f0082de0500005c8010080463900204c802a08013bb2fa8a0805049e580001e96ac94001c64f32c01a60801c8b0c7c408198081fcff0009508202d9e90c002601c84000d008001f3d501e080181a931000120804a41004e84805c0802c0900895c800a080006d080031303d0810026080abf500431c805895a6e4003808b1e400721b52d0006a05b1c4004e08081df002040804e080007f240414805c1ac294000a080181d0031f8806008046e5025c6880ea0800b9b0053f480080804223055604803a0802e85000cc0803609d4acd00000c80b0080017f0127048052080120d001950802c1f91a8033408009890c0e7081020800e6b28a57480480800aa9002ba4803c08096fb003e3480c2081c4510000808034080033b07465883ea77843400d8616194001a0801723007ca0804008036bb0233a0800c0415c80020,
  0x83adc5000240806008011a1031e00806e1ca6a40036104978007806689800068bec940222122c08035a0345ec00040aa343700000c8024bb6b84003e080038b08003f50043a9005208052e5007464801e02a9a8002a080b6090001ec80060800463ad2c088144bd2910004e044bbc01ca08005170050008070aa99a00020080036d0212e0801c066978009e2b34b4002a5a44d8003c082ea2d000620805a228b240042cb2228005e0800191080035f00f625004e0800419bcee90805a08002e708003050195b5002a432048000c5ebd50000e0800a99101f3c82e005243401800800515c7029c81d0022afc004c080025fcb14a4805c08d05e9000014801e0812deb000c08804808125d1000158807008000890a9548801e36e10c00260802a7306eef0800604a26c0070126e340008a175cc0124080386f003d2c800816729c002246e9a80012,
  0x20abc026a035b000192082498b00008c80220293280006080341b0024cc802029e204000c08020b10224bc800a0f0a20002608baf43000044801c19d6c4005a0800c2500e448801e0803a7900d3a4803608004cd03dbc080b00802e9d037d20800c211838007008004ff01e04880b42a70800008080b4c10002f0801008018d715381080325da22c030c0f40ac03ae07e0b8001cc26c40003c162978007e268f5c002cd6affc0016080002f080023308c899007830aae8004801e468005c080109122bcb0812008000e9080022d073bb1001c08181f1000e88802c080a8c1000f40801c080103d53a7f8803e080085301334c806a0800d2d003d68808a03333c002c1dcffc000a6655680026025364005208057070004c880300818e7d000528821e0db28c0066082016d0006a0820204a4b4001a2bf268003a0800e2f00221480b4dda7440006,
  0x80016700c5408068057b500084080f6610002a88016503e2c00022c937800a88f817800100801087022158811a080af6d00a88480666a162800500d93e800240256a00016030ffc001e1f7fe8000c08147e3000420803008000c553d900805c080247f00b578806403b2800014080d4e30001a880fc08005b31937608058080260b000b70800238bfc400fa0800b2d1f13e881be0800061164cd4810c0808ef700042c812208005c9c239208388064a1000140800eb7490258802a023734002e177ca80002081b0a10006d4801e2e0588000a08002390122ac80f23e1640002e08004a9026b74804e08011ab138a38800208005cb007774801c08071d100069c809819ab7c002a61e148001c080010d11a5d0804e080249b037524802a08003cb005fa0803208005fb099bec80660763d002f8080f689000540800c0820d67000228803819e6c801720273e40140,
  0x805b01000724801e0866d270000588024bf7980001c0800071055308803e0802d610071d480160807c190031e0802a080283f00ad94808008005c9020a5c80b4080307108fe3c80120800c5f62c3c080300816bf1000fe0804819c5d0001c080c81d002f888006092e09f00000c80e0721714002462ca1c001e08020fb00122880461acacc00720807207019d8881ec080049d02d000822e0ee59c007e02089800260801b4f01367c80300844deb00051480ea2e4f98006c1765f0021a08f63e500003c806c11685c0002030ac0001e25f8dc001c0800a6f26eb6c803201a1c8002a08eec03000014800a11df000032080013726c30c809ac16ff800901bbb0800ec0803ae1000e308198080919d000740800a5b6a34000c08006850b15ac804a0826009000080801e02808400340707c4002c08258d9000e2c802e26cd4800bc0cee700138343b400400,
  0xdf6a8005208065ff0011dc800808001670800373010bd5400cb6094400180803a5b05d8d48036080122300106080ca08164050001bc803c0386ac006c08001df008064819a01c8f80028080110b001488834808031b1007e7883680804307002638800a095220100000c800608002bd0866288008080066506c3c8809c026db0014802fd6000927a07d4006a0f9f48002408017e1000d2080680805cdd015ad0801218fcac000601cbe0001008016a90042008006080235309a7f4804e0800b6f163d5880560a5f1c00042009ac002c08000a73b564c802e080468d000630803c08451f10004f880b6080098902be1c83e20801dd7000e28801808002a500bf8880c00800ef901f42885ca0455f400020800335c3310080240801169001108803496f7b0001a0918c4f00001c80040800b9300ef94808c1cd2e400160800f6703e730802c08002dd5436088036080bdd10001c48006080004708000f1769a0100640804135027b58801a,
  0x8000d30b34f080bad2ab3c004a080069d011f3880a8080d12d007508803034a168000408006ad0056d0806608025cf0116948042080002f1591e0803e08019490108f480780fb164003a0800de7713f4083e0080074b0044008532c98bbc002678edd0009608002a51285cc80460801b4f00160880360de3e4000e0800059080038b02f471002a0877d6b00008c800c084a0e90001248012080137b001b80808e080027701511480420809c230002a08068080c36500187080520801af30009fc8072080732b0003d880385a8558000a08000bf1a35148018ad103c00920806817012d1080ae085d77f0000a480720815dff0009d0804801b2e00018080109d008b30801e7093b4001e08010bb00be188214080015b080026504e57101a408078770093a8811a78f6b4043404bdf400720831e1f0000f8801c01c6b000540804ad50003a8808c0800115012fb0802801f800002675cbcc00460807f310035b8800802d8980048,
  0x8b0b1b00001c800a046a5800124c2594002008010b12755cc802202f430004808027c1005640835a08273e300048c800208651cd0001b8802a5deeac00dc08030a3036f0c80025d3f08003a18d8cc008008007b507fd3c819e121e2802fe2b42ec00723c1188004e49443c006c0b8e8400200c569c00248709d40022022608002608007eb00f4248016763fb0002608004cd0838248004081f8590004a4806202e7a800060800bf5007084809c081dd1300037c80180801c5500605c80c01287d4045a08006b9167fd08038053c00001c217d5800840850de90003c0802c13bae8001c06ba90002a080142100104480800805b1f0216f4810e28e440009c055088005408003f50f2860800c56e31800365604440010080538700183c800608001e708006d900e3d1004a080345504226c801e121b20001256e27c0046,
  0x48216403ac0d760400304bf1ec001e227ca000240803631000c48802603fd9400acb58054004e080268f017e98805619789400461f9c2002a808222910000b0801e080062b03b0b480220807e35003ab0801e0800d4f007b9c80120801f1b012cf0805c080243d006788802408001512754d0801008000f1080010709bc7101980242a0000c5fd34800140809b93002d2080221d367c001406f08c002239c1b000380800a1f02df408040082cc5d0006c080443f67b80054080050b39e050813e02a46c031857c79c002208000536514208014043d180052086b8c007a7979e0002a08a08c0010180000508000c1679f45006c0bcb2c000668ef08030608170ef000534817608b0d000a60822fbb000ccc807e0800fa32b8918800e379d740066081d4050000a0800c0802c35000c88805208032d1015e1c800608000bf91dc28800c83e980007a,
  0x1a81400fe080290301c12086600edb2000044ed6680050a89e38000aa70034000808004430147f4802a08031390005c080060802027005654800a1a9460000c0800049056a4880b60800cb9009bec80f60800209744d708028c58320000c0801a0500f4c88026037474003a0800f252367d8801a085256d00003480221ef03000482fd780004e4e060c00242c5f2c000808002330174dc80880807b19003b1c8048b42184013a087a2c10000b885f8080683f004f9880084b6568000a081f5d30000b4800808016eb030f94804056d1a400b608047bf0021f880a008004bd233148801e61001400ae0800593004170803605502c0012080018d906000803008030ef001560809602052c006e0805999006778801e1ba804001e08085b7001ba0800c0804f3f0297988066081a561000184803c0806265005cec806a0805093004ef08056081a60900027480240320140294,
  0x8001bb2750a88012982bbc003a08001b10f84308008084c165000080801e2cf294002204cb0000140c7108005812103800de08012cd014e5c800201fe8801e006fdb800040b862000183000003a3e5f080200800edb01759080221ecdbc0054041c7c005c1caf7401ae090141f00003080304e2310012c88c2a80030080010d21685880080800161044b588018080079d009d4881cc080006508c4c083da080582700c8fc8036080024b080026b016d210016081d8bb0000e4801808023dd023c7c800e0810999003d28801208002872214c4803c080109d0d9c24801c080115f03ba8480020820969000190801608080150062048048141a74001e08120b3000b28807e0800a8101818c8018080329900060c807808019b1009c9c801e08006df013980800808124130011f0805a08181a900130c806a0800283080044501c4290002027cf4003a0e48d0000208007c9006c5c80e42bccac0016080003b08000e325a23900ae,
  0x1997e8003852ad58001208190330001e4806c085dfc100017c80040800bcf0f573c800e080bae30069f8802a02cccc000ab080b0001e081d12b0005648030080546b00060c804a0801a930b5ac0817209940c300000c80920801aab003358809a0580bc002405bb54000c0c8f6401d604995800ee0332c4022a081adf500191883f00800d69001ce880220800aed00366c80144918ac00100a4d6c009608043b5007710802a0f1c8c004408008e901a1448054088e74500001c80040809e47008664800e0800dbd03e7c880160ac6c3b00000c80780802af10620f4806e080829300e75080a00dd2b000261deae4004e08018eb0012988052023f4c000602c65800c008001fd080026905ce69000e080023925c9e4807c080b38700243c803605a22800bc0b0cc0003acf8d240038080a83b003134804608ad14f00003081ca0800a210120dc82560800067182e5083505c09b00024,
  0x800017080042d09ce29013408010692277108064,
]

theorem S0 : RSFrame.seg 52999778000000 52999778997904 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104004511105401544011151414504144110554515145555115145554455155555554155555554155555155555545555555555555555555545545555455555555545555555555555515555555155545555555515555555544555505554555555555555555555545555555555555555555555555555555555555555555555515515555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999777991808 0x0 D0 7549 = true := by decide +kernel

theorem F : RSFrame.finOK 52999778000000 52999779000000 52999778997904 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104004511105401544011151414504144110554515145555115145554455155555554155555554155555155555545555555555555555555545545555455555555545555555555555515555555155545555555515555555544555505554555555555555555555545555555555555555555555555555555555555555555555515515555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999778 * 1000000 ≤ n → n < 52999779 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999778000000 52999777991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999778 <= b) (hhi : b < 52999779) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999778 52999779 RSData.cov b hb hlo hhi
