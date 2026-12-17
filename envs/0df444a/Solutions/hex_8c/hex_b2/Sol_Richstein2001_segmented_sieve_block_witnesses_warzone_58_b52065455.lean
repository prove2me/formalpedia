-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065455
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:29.618534+00:00
-- url     : https://prove2.me/submissions/15f9555c-d0bb-46cf-a95d-23cbc313a87b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065455. Every even n in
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
  0x8002232ecee4800c12ac5c006608006df002ef8803217c54c0004080078d008964800c01bb340002a77fe0004602cc1c00140cbce4006608026c30f8aa0801c08000d301a3588056083944005e137e800048080024123d27080540800029061e78801e0800d8b00746480600806113003384810208001d33d28e88494080c0d9003820803a0aea44009808003350086fc81da080108711bd788192080980900017c800428000077de23c80380807735007594801c08002650755dc8050cf1054002e977148001e0809c2300398480180803fad00bbd4800c0800e17763194800201ba9000100803e57001b9080720851ac001201b0a8003201ba6c000408000fb01f88480d20801f91053b08803608000b505991c800208018350146188030080201105693880060804dc900133c801008000d301e4748086080139d005b10801c0b2938002a3e8e6c00300348cc006c08000652cd0e495fa,
  0x802b1301580482d6080b9dd0007f8802a08002ef080064d0097bd0114080006d0b097c802086dae4000c080b2c30016cc808e0e380800081761b8003a0800a9300e0c4807a08948ad0000d0807e576b6c006a2bd3a0002408001b701f33880021036e400120800251021f708036080ada100016480be044d4800cc08007cd001cb08110080529d003a708030153070002e0801b2500b994800e950bb800460f870c01e00cd4f400cc080166f01b2f4805c030cbc000696e8d000220803577037f2c80860826beb00074080966da92c056a4cc9c0001008013af00f1e08008585470004010000df450270806c3919f8001eab005400020801d210d6528800a0e0b4400481083fc00260b9548003008f9a800a015a068005a09fbdc003208008e9139930804606ce1c0012080bdd1004c20802a05bfa4019a07ebf80046,
  0x800e3b001248801808077c5005568800806513800580800d0f22f8a88096080013300f12c8044081ce9d00023c80f6080ce9900029883008c9d68001cc44190013a1b571c00e408109db001bac801c0800059080046904ea5d0030080152900bb74805c0804ea1000dac81c20801d2302e180804006d500002c127798008405aaa0000a080393d0049d4802a080025f1740d8803e081631b0000ec80220800bcf1e0cd880785869f8005a17043c000e2112c80226080f69b001d7c81ac14ba2c0070080be27000234802a086f08f000120804a089939b00001c803c080cc9b00089c80a6080035b010908826c35071000c4034a58000c08012790048f0803201c3c4004c1431540048080c2b3000a1480120d13a00146a22a7c007c01a39400b608009250018b0802a0801763000d6c8010080268f0c58d480060c79b00038080051b006680804e080bfd5001a5c80360802a6b001aa881ba,
  0x8006fb03f088805287d08c0008080097116f2448028023cdc002a0816987000900806e080116301015c801e31c0e800ba1445ec004e0805da9001bc8802e01a37c0378338d9c0020080073758838c80100800d1300308480024bff3800300800101012ea8803001d4f8006a087f60f0000e4807208007d300a7708002080125305b39c806608010c907a0e08024080a6b5008fa8800c0ea88000220804919000fe4801e080146f087c00801a0801b05000d84802ac9c838006627f5cc014a0802ec10843f8823e08001af0a8f6c800e49ec80001008015cd104ca080200802ecd0012208028080042d0672f0801e4478ac00780803ec500b964802c2893dc010c0800a8b001aac80080800a7fa626c48058080017f025fec809608121e1003dc882f40800233013f20802c08001d327c938800c0870e1900019080460f576c00a2090720003066b340003e0d8ee4003a080032b8c5050803c,
  0xad5280002a08004cf08005270077ed00a208006f100d2f8802463172000de08011fb00616c80121e4ac000520801a17000b7c80140a049df000014805a0800265bce1c0812c08001a358ab88850408056ad00fce0804c0802f29002b9880c2083d4590000ac800a080155f00111080260801f9706f2a4801601afe8009c04740000120cc8f4011c0adca400d240000028ee050c0060803bff000e5c800401e0e4001268e9080030080eab300460880244279e0005a77693400260801a35006020801608007eb0415ec80146b1bbc0054082d6670003a4816e96900800a8082068d000148814808000970c6318801408021dd00d3408004514f38003808001f7078488807613a1cc01a42e3e5401fe08056f300121882ee36807c00201475bc008a112f48005e0802a250059dc80260803a1f049de080040800bfb019008801462daf00012085f3bd00002c80121e44980048,
  0xf764c00640c66fc004a080011b6459d0804c0802665016578803c0800083120ba0804e0801f490834548042080366d0006008042034ac4006005418c000e09558bd000020804203d144001cd3ab8c00060940a53000018811681ac6c001e0801d9500ca10800c080253d022a688046080006d06528c828e0807baf008f10802c03a268000c08231d70001c080100802c87010c2080020817d9700022c80340800649417f84801e08025ab0080b8804e080032b20f15481d41a5e3c03f00800c5b057f0c806e08cf73f00003880105ef51800fe08006530180f480102cb77c000e01ace0004204886c002803219c004a080c5090003288010080a0d9001de88008080006b08000b5029d29001e0802027000904802a1649d80010473e98004e080affd003504800208006793d24a8800a08145b70017ac800e1f35b80024165bc0000aa71804007a08006ad00365880781208980024,
  0x80015d010f3880561a629c006c08000a712800c800c08194a7001f048016395970005a081e33b0000cc80f20b1e48001e08b5b79000044802402b624000c0800c77015424801c0801a1101e12c80e05f2c6c019e04dba800ae0800b7b55808c80a80802d4d000adc81c0080029303a47c80180246fc003c6a05fc000608a6c8d00004880540802bbd00192080b408007eb02a49881ca0809ef900c7c4801208015c5000c408010084c32b000120802408016cf013c6880e408004490038708018ce5aa00030661980002003c5c0000c06549800280764e800aa0785e4003608006c500cc5880962a6bd4007013d2ec0350080041b0309a4804210002230093b8834c0804879001170806009ea30009601b0cc001808003fb01b2ac8020058a0c001e01ce0800fa0811de50001a480444b0ed40084081b4b700035c80400801c8b01326c80122d38d00002,
  0x88e53d00009c812208100b70021e08004080094f0028f880f20802e370019548004047f64002a8ba53800200800ad918942880100800b5113d988800c08002bd3ff660801e93de9c011c1c08d40102080038f8ea588801e08302570003448048069d64008208dc80b000018809008006df0c2b38809083c80801f408005ab316c10803c080789700060880dea89464005808fb791000024801a0801c73050d888034047c70044008364c30000d081723f04d4005c084b89b00006480040598ec000e08002650b47f080060801c4b00145c80420801ea1000be0801c08000c5080045501e37900784b9168005a2b9be4000e1f4428001c0807577002490803c08106eb0046c880260822b5900038c802a31d2d8018417dab0005a08160b1002e14800c1553c400b4d8e3ac002c1cfa3c00a60adb3800840525f00032080064d00406c8100112a6403021760680178,
  0x6ac5fc00480801127014a0c802408020650055ec8054082253100015c806c2bc1f400aa23dc28001c080002b35a000801e0ecea4000c02f274004e08002d70051f08048080008308002830c1981017c080094d22a67881b00800e27033178803a080ad81002634809816e0ec000a0802cad0154b0803c0801ad502350880b61faa8c03060800359080035f01358100060800b2938576c803a08001c930420081e80d0570011a08002f5024f8c80160e94f0006008004ebb59d708018082c2000420ad46c001208008a53e020880060805a9500132c80502bf2f4002805eaf400180a2dbcd00000c802a080346d021138805a0802f4b0010a480ea0801d1b037110802c1d709800a008006cd0098b880de04095c002c0554fc00180202cc001002337c005a08002690ac68080080801db70058f0803a08002d701638c803608000e514e7d0804e0801b05092ae4803c08023f900216c804e0203a0013e,
  0x4359ac0024080820900107c800c0800455014b3c801c0801df5141cfc8032086715f0001b8801e08000e5035584802a0800c5f35aa18803a2347a4001e01a658002c080059301b3808040080059902430080660800b5d00201c806608009d90248288038080328d082d188016080009508000bf182e15008408bd0c1000084805008fecc00a802748400b4085205100008c809a08000c5448398822408012af03283081b4715d28015606660c003203c7a8000a0806d610084e480120803be303dbc080180838a8f0001508026082ad8b000064803c080006508001517222fd001e090e8e9000050803c080020b1c95f8800408020e70609308014080c22100236880100828c13000438805a11b7dc01040280b4011a080dc0d0001a88012080e1970003ac801808556f300004481c005a2dc006e080d93900072881560803ec304c69c806408043f10003cc801a44890000160e8f7400ce08c46a9000038828e0e31740006080026915fdd08016,
  0x4e654015e084edc1000218804008013af064728800c0231300030080045d0037b080b603bc6c006c19e9ec002a08c7a2f000038801808013c330b3988022080009d2b36ec8008080da0f0002e480220800e17026b50808008007f7429bf081663736ec063e084449d000038803697c47400ba0abd28004020a618001208003f13fcc6c80840803cb50004a48008080029500dc64808a0801a050856a8802818c07800ba080485500d104806808010bb02528c800a0800371007b30807a0800b2d0808f4801ec8f5a000120897bc000a08011a5000dc8800208000e308001911d6f8d00160801e490746e8801408003550056f080240801b050925d8801008004b1562068803202b6cc004e20f108003008015250d9aa880705b23d8004408007552cc3608048080ce7d0003b083a208004270174048028080010105e94484980d7394003e08000a7080062b016a310112019ddc002607ffa0004e67f6c40018,
  0x81a7b4007008065ad0008dc80560800d01018c40801e477b2402d401ad8402b2044da8000e0c203c004c08017f3004314802c06cc74000623ad60004e2f86b4003c56fe04001c07c0ec000e080045d018e0880f00a0798003084ecd80010080159b0725e880385deba80102aac3e400241b94340016024f90000c02599800420801583024084802c08080e100e38c80120e9368000a0615e4008a08001bb085f5082360802a9702f914809a826e300326082093f00139480120800b2986b160801e66874c000c8cd9f400280759e403aa0809f050034e8800a081244f00090c801404411c005a06c02800060801a110f03a4801001bc0c000608000ef08002b30648c1001217edc40048aba89c00180815e390002c48006080020b0098d0804e08001a508005270086950006504408001408b1677000080805e,
  0xf5778011c32a610006a080101f05262c8024094c06b00000c803608022250592f8803c08008e902871080200403300016080074b001e54800802f29c00045dd92c007e08003fb08006ad003cf100266a280c004ccf15b4000819f33c0024151e1400a6080095f0049c880fe081affb00158c80e21c282801be08000471f17c48102082d6730006e880820cbcc4006808036f70008548246429c9802340801aad000e00804608009a300ee8c8018080223102715c802a3067b0001408dbaa5000058801008796bb000078800808a3027000068800604f0cc006015bf44008240f038004e37a0f400fc0803ab70004ec803c2c937c0018087bdc001408011d700133c806c080087106ba14805208009892f1018808a0871b9d000024833c43d94c0072457db800740ec270001803faa00040082dd15000060802a080024b8edd0c800e080089b0b36b08012,
  0x800b2991795480b8080046302b9ec80060801c2d05cdf080209a2bb0008208003b901a1b48002086e5130000e8807208055c90098748018070e1c00840800cbb69eb4c8046080179b00a3e0800808016d3000cb080060804e4f0257d4800c01c46c00222d12a800566aa39c004808016e1010e7c80b40446b401aa2041f000e83bf6a00212526a5c010eb5b76001c00800115042c608018080003d08001df0801f10014211238001e0b91bc0042080a10f002c68803c12f910000c080035f004cb881180805a01001e78802008475df000358800a080e101005a24807a06214000400800097078fc0801a90821c005e20f610002a08039af001554803c927f84008a08845d70000308048082c48b0001e08048089c84500003080c870edc0001c0814be1000f7880f208292a900013484a808036e302487c82240800989483ca4800c0800d55177d6c801c58806c009e033b80001c,
  0x80871d00026c800c08003b307190c802a080004908002f50c73d9001e080077901082c803a617b680062080521b001414801615c07800381de6a80004080b2fd006240800c802d280044080159101d66080780801ef7022af0803c08012df0047a880340800aab8a29d0806808016db002600802e7d3b8c036c080028181fdbc802c01b664004608001c919afe8822a01de54004c08005cb64377c806e04a9e0000402cd48003c0803533000ae080aa22b04c01aa1aa3b80100266178002a0800239028f5c80241d8764007e69102000081cf7b000d00379b0002c12a7d80024082c3470005f0801e0bbd140012080dfb7005e308034080020909238880680806d730002988478054288005c01cf70003a249534001e081bd930002a080022011c4003a0802cb7005fe8800e080e92d000194804c08568c005c080c28f0040c480640801a6b010f2c8014,
  0x8011591092f0800e6ef1c40016218fe800920800ce5008534815408001610435e4815257ab3800b8a8edd8007e7dc514035c05516c00180baa2d900000480a2080131900b6008006221b0400660340b8009c046b7000061c06540036056a280028080169f005dd88006080788500b4e4804208149e900142880187d2fc80006080023300f294801e0800a8105e1a0801208002f9053004803e0803b2d00cf80830c0a72d802b608005db1f9194812c0800a3d0029648312080004318d080801209b0d9f00000c800e088f587000040800a145af4007e08163db0001508018ba7800005a01c464001a080c3070002688010080529d0002b8800e0804219007d44800a080017508001d302cdd9000c08101ff0000f080200800427080055d007af10042080102105a45480063275e0003c08093e5001948801803ac8800b4387770011802f6a004a60800b470802e48004080134f0c261c8044,
  0xf8270007665acfc01220e150001de08003e500a82480502993bc0016454278002601972c00423b1ad800460879b4005412e40c000608b338004208001c13ea1d480260546980016080420700459c80320de0f800820800a751b6b4c8032080025900eba0804008083a70038a080144b6a7803660cd162300000480d028b06c00380219dc02fa08559802dc08189a1000110804204d9e4004808007db005dac800a0805fe3002aa8801e10296c000c08010390014ac801e0268080060080060d00de78800c085ed830001e08008080033d016790800a0a128c0036033c30000c2c58d8004e5f3e5c0044039ecc003a08005a71034a0806e061f24000a080d5c1000150809808006c501ec8080400800fad0231008018080017fc2faf080325e0a44006a47e128013408004cd0e55d0814808003ad009f6080a8,
  0x803995024398800c07e4a00048022a300030080442300b270821615a2bc031c046794002a66a578002403b19000360801a170f7704813401d54c01d8080179f00117c808a08025d9000f7880860314e4001c08396df0001d4800608032b30132a8800e0803bb7069464803008147190015a4803c738b2400940800239186e648072080040f00e8c8802609be9c0046080009508000d302373100309d9230002a08003b9043ddc803002903400380802c9f04c15c805e0800409005c10804a19c6c40042084d753000098800608045770006348030208a2c00c48ca5ac00e608024d70996e88240080036d142f4881b4080006d08000a321a891006808009230153a0800404e6780006081040b004d04804e08001c90966f0802007093000e20801bef00bb44802a0800481004c08808c08155b9000b008016080006d0216b48014080033d02dff480280837b6b0000fc804a39788800520802f09000a14807a,
  0x1e6a2c005c0b72cc03c60802429005f48800a08005290339e480502c4664002a0c67f0003008202fd000a708004082c4190003d88014080001d0bd6808030080005308001616bd0a100224e9ccc0024080b56900198c81024050300090032c7000269d1a5c00161db9c800066e322c0006732ba0001a19193c008a08011270038d88258114818024608799c700017c8046793290005008009778a06b080041363c80014080031d4bc100801c0583f800120800199080077300cd15004832aef4002401a7540042174168005403ada00038082e7c3000890804208040a900067c8034043ac401560800b03a52568801408008715b4db080ee0c7104000808c93a900001480940877017000174804a08321f1000098824a0c582c00c0020d3c009e4a26e8001e08079f7005e3c804208014e3006de8803a08423ad00039c80fc080069d0071dc804a,
  0x800115139f0c820804610401ca080078b009580801008024d908fe2081700dd38000780800e1708adf0802408037df000688806a08084a90021cc80bc193f24001c2b9b0c012e08022db0536988058c5e068002a78e4cc0024080022306d67480740f59e40064080263b008e8c8006526b6000724466ac00140c3bd150000048030080667d000314803c100000b59ce4c805808000672a2fc4802c1b0cac014812b61c01640801d39001f4c816e0804bb3002fc080900800f0b004c6080829458dc001808003fb0069cc82cc8a7dbc0112080167503135081ac40c1f8002208009c7002cac80260814f45000e1880460804a8f02777480c0080040701ab5c8014b870b4002289b8f0000e0801a2d0fdf4c80469cff48003097add8004408000c50a81c0801008116db000a20810e08032f90421a481dc068e34019008030ef000b7c8026034ae000780901b0f00001080ca,
  0x8093970012b4802c0812a6300011c8088080305900fcb48156080010d04e390802604492400060f09f800360cfbbc00480803833002b8480164937d0002626c4c4006c2fe6c40034442bcc008c080add100599c816c3eb83c00b01f3de401c28f77d000840801fe7005af8805a080038f004bac801c15f0540084098980500000c81ce04ef7800c2080035900572c80222321d0003802bbe0002e9f2e44002402718c002c08003f10c34cc802206d9e002ae1f6a2c00280808687000cfc806808000f1047f0c80160b425800508498d800281a78b8006e08001c907c2a483ac07d7e4001408013190010048012080312d009f0880066117440004089c9400321cc9300088080007f0a2180805408002cf0800859005c8900360314c4001408016db206104801008065c500185480740803bc3006e2c80a016ac7c00ec,
  0x8fb240030080025f00ef1480400809a4f0002648042248b20001808006070037b08080080fa21002990805a08038d50384648040080085d002d9c8006080075590add080500800dff0657708064080008909c01880a203669c00c608000a70493688068130a7805fa124f4c010c351ec40030081ab43000564805ac7102800540800a9705472080187bc8d0003e080267b0809448030cfd96400c008001390ef7f4800419164c000608009710a8840801208070a5007dac802c084b9cb0000f48028d8c0e400124f74f0001403e64800160800083080016f3d16dd004265f508001808008272780b8801208013071837ec801e08462a100007880020825b290002a4815c32d05c007202ab7800460802755007374802416ee64002ab7ac2001b608010c903ce4c82f0029b0c02ce331c38000c080008b06ace080269afd44001c0800cb30047c48024ae9eac0018,
  0x27572c00460306d8007a080027711b57c80307ae78400a23625c001d8182bb002840a011d9000008804c74f01001342bd498018c01f8d00034080095500ccd8805c0801dc5002110800a0a59fc000604fad00048283f200030382a40009245d4bc003a02437800140803e87011c00807608010fd01f734808056be1400dc08d2fdf000084802a080628d018b28802c08017090cd7508010c2bf5000620430dc003c0800cc72e73ec801608013d500b0b880120342fc00200800eb1008b9c80300800e953f9d1c813c08018b306c15c804a0f1558026808003df006e58826c085bf91000070824a080062b1374b4828419a194000406c7ec000201aa6800760808b0900483c800208003e5004268800c080036d04160080121570fc00120801ea1002368802a25bdcc00340827f11000a2c807a0809271005c488040080026b5855888002,
  0x814ccf001d80815c080156b00257884660a5624007e058500003828d93000120804c21032fd480ba08110c50041f880420801e7102f68480ca06be2000c008002c50419a0806e08008f9001cc480a0080061f51afec8032063260002e0801ca3001644800c01d1540042169ae80054686ac0006203af3400042d5754006e080975d0040188028110bf8003c080077301323080da0803bd100166480668d0a7000121eac7c001c08001b105643c80c20885b0057c029c180096080314b0010b480161d20e0004ecfd4ac002408044230008f480720801183188268805408821230001508030571e30002008001cd01573080a8044fc0001c314bf8001e0a494c0006081494b0033c0807201e264005401cf14001408010e7031624800608a58000420294f400422299580076080161509bd548090091c740044,
  0x358300028080074b080089f002041000208008ef004f4c803a08096cb0002b8802408019930022808012080035500fa5c8098083bc330002a480ae0805d31000a70807c140b080026080035b19a794802208004eb00c0d8806e05282c001e41671000600800095080018523a5f1000c0802a6d0049b8806436d1d0000808003b900b180806408002f908003ad006f19000e3a15b4002208e2bbb00001880601d551800900800c0b00a7e884820354140016080930b00d1e8844a2f5a7c004e0832dbf000078800808001750379a8800c129c10002862b920003eb0cc84001208018a70028008034080101f003a088026081059d00026c805a03b8580052080bdb30004a48060080563f0054fc808c08002830546ac80720804fff002c088016081386b0007a4801402af640024080b7cb0094fc808e08605f300018080c608000df725cf4800cc3528c0012085638003c080025901c5c08012a3601400901360ec003e,
  0x804679002ea480b40803ba70005dc809856cb7c00105151fc003808ac9400543d61a4000c23565400c00801bef0103cc830449e6b4002c085d62b00005c80548ef874008802601c001e02f748000c08000890be5f0800c080f87b00046880963a6a3403b60a3040005a08009e300e0a4806abf4c4801040801fff03f1d080788699c0009a0803f7d007e3c804208010032c08c88002080035f068204803a080821f0003308054080006d0351a88032056ac40048080193304c0dc800a08cfe8d000060803808003fb005a50801c039018003608001b7008f048038080e453000ecc806a0800265218c888018080004f0375488020019f28007c0a986000da03e39c062e0801dd702451080120801f5106c57c800c12a17c001a03412000e8080b11d0074708006d998b400061133280012cd2084006206617000541d4fb800cc,
  0x80317f0011708014088c5800420830181000194801208031d508d44080580800e1d1fbb70803c0803661018df8801ed7bcd4000208030df009fe8808e08358c00c62ca990000289da5404920802b27061388802e08007c9072c54803e08000650d89b080462078dc00240a1816b00000c800e080189d0b9ec0801607a844004a080085f25520080700802fd1020b20803c4ec7f8004402c8600126186854014808003971c54448014089b0c002808004c10735b480020bdf280046035d9c003c0801d7104929c809ea4acb800040802e37000a80806eab4de400041599fc006e040dc000520800035080009da1afcd00a839a4640006083dac3000240808a080276b0028d48170080b6090012ac83f608198af000160803a080187d01a10c8012080032b007f0880500800bb70600b8801e3bcdec00360800097080013d1d8f0100100dce60008a03dbfc001a25d6f8006a,
  0x247d5800500a6f28001e01c4cc00460800bb70433e08008035f90000a031a340026461ef0000a249b0400620800191058dd88066080386500134c80d025a40c00a4778b94019667eb880072119ed4007ec7b048001a1435dc04900fceac006c08000ad08005ad030e1d005a146a18003e08016eb0032e4802426a4c400460809e3b000198800cdb6ff0005008e883b00005080e40802e93004b38803408014e7002940805c08dc14b000068800c08004554066d08094a4389800380800e8f05c6788048077498009a0803e11000ccc80d80811f6f000bf480263323c8000a037b0c0086080006b08002e7139d09008408acb0003608001cf063b0c80160823e91000078804e62250c00680c013c004e080031d206ed080d20da1c400f40804ecd00051c8036080030500cf18812e080052f31a3e483ae05a9e00058086cb4d0000f08030,
  0x9f26af000008806c0cf710005808000fb08002870aa581001a10109c007e0800bfb034a30805a080780700c29c801c9ea51c00c00809287001a7c807a64c690079e080254b00205c803408012b3015b4c801a08041cb022948800413cb9000560dd2ac001e081a91b0005c8805408007cf01e3808010080abc10010e0801408001c101c138802208015f700d28480bc0f1e2c00120c87f80028080018d607638808a3386ac004a100002f3a5760801c01f608002a08000ad08004630646d5001e92b398000c01ae80005a080657100af2c80860800a630119c0804233c22c00900800257021ae4805408618c50000c4802a104ce000640800a9f0050e8801225a58c00620800641173810802804542000540804819000a08801e256adc04d40501cc02d20803b53006110804201f0ac00825cfef80068086828002408e1f8b00001080180800a31949360805808076550078f08054,
  0x5f157c002c0a8724000608004e10a9f6080cc024b680756080003b080006b0e6c9d00e4080a93900015480cc0fe7c4004e080022389ef60806c080894d005ca8800446e480001203eebc000208008830024c8801008065f30058988018041148009c0467d0002008078a1000a308070080e66f00747080380801915000dc0800a7a5b0c00142b459400340800347b5a04c802a080e8a90001f8803808003d701056880d208018350605a480221445d00018091d4000501000305073ee0800463f2e8003c08006230728a080f6038bec00067663c807406b5aa800180816d2700056880540776b0001e1155a400060811767000ef88010100001f080004f74ec0900a2081199b0008dc8020a906f4003a080007f080009d043771001a0984dc000a421578000c2a63900090080b69b0029708036080b413000c24801a5bc21000c4098d780014228da0000c,
  0x802ac500160c804208000b301ab0080180edc7000760805d6d00191481c49a85a404da840e0800240800335038720807210844c00b413f93c009408032b706d9ec803057ddac00020800557027bf8802808123bf000b58803008004451173a8801803cb58002408163f70001e0807808000c116fe9080140802ba3036998802808000c779a748808008079c90031e880180806f11003338802e077a3c00b6080184900190082383df83004d008001010466908012370d3c004c08214b50000cc8032080050916c9f0800681a0c4000a0800d8b04fbf08090085291f000210801e080003b084a7480060800a39006d388018a358e8006c080147107e9c080080800841006a908054080201d000b78805a3964cc000a0802f11003b408042082ca530000b480a207a53800c08d9498004a080566b00f77c80049ea84c0002024578002e28b414000e08001c90502a0802408012b3099e08800a,
  0x80657d0019b880040809ba7001560803c08058030010f880200803d33021098801e08055390002e4801e080006b8d15d080480807be9009fe0804e08cef710000148040080d493000504801a080edd7000eb080c042c79000e45ad4f800e4043540000a081b893001ca480569ddc0000460800373370d04809c080124707b96c80980806dcf000694802a0803cbf003cb8804c08112eb000960803008002b3080046300cb41002408009550b41c8809e098fb4005208003c71d4a3885be08074b1000d44806208011ab0032d8803a08000e90ee6748072745800010a0235b400169762c0006c0827235000618800c08001df00b5b0802601aa0400343e52e4007408010e70b5bf4805e08019c713d1a8805008013df03cbf88030088ea590000c88066080215f000ebc808a0800059486c28803a0813b1d0005f48066080010f8d41b8c00808013f302cf08800408209470000c0803207a4c4005810000bf3aefe48048080089f005bec800808006f700553c8084,
  0xf62b40006047fe0001208023e30109c480cc08002a502f5fc8192080022d1425408028054750010a126664004008024fb006b64801a0971f8003408000c508000fb0285c1001a913de400060802717003f8080400570000386080016f0592f482ca0966469000020804c54e4a8002a08009f713599c8030080031304b21c805c4712cc001c090ccc0030212cac00480800281007314802a08019fd074ca0802637b3c400343c29640002080045d022cd88010082c99f0009d8805a02a0e400083fb3ec0022099600000c082383f000288807e08012bf000d5c802a0847747000198800801c68800280a2af800c8028f2800646d4ca000de1d3a3c003e08012cd01e698804008008ad00295880aab3308c007e0808663004e688004080352d009db080420947f4300000c80960801dc501a460815c1d6718055803fe5800660800943181d1c8002,
  0x801541001b9080200800c893d5d10802206375c001803789c004ac3b99800120802af100143c80281bee8c0008081e7eb00138480460c9fa800500801a510029d880162e2e9400cc15b064003608002cf434e9880541ff440000808006d9004f10800407edc800120760bc00143d989400165795100078080017b0800241009b41005a08691c00060802027003c0080a208308c30002c480962a1b9001ce080038b00824481b808035bf002ccc81ae048768022a19e73c0046081b5f9001548801421d420000409dc575000018803208007274d2124803a0800827003fc080321221f4001208004a300305881080800eb1003a58806a095be8500002480200802635001c34803c43ce5c001c08001cf27b10c802a08005ab039d508098080aa83007a608012080004f02d424800a0406c80012080306700c93c806608009a33894d8800c5dc7e0002a0423cc0050,
  0x205800050080045d0080208018080060d1d9a50801c081ca7100046880aa085f2cf00002c802a03b89001f8080065b199fa0829406e5a8000c0800107080026905122100540a7c080028080191b001ff88042069dd40008080ce7b000ea4801837e4f4000a0815163000270801208b5ce500003c8036080014b00f6c0807e0a6374001e0804be90433c8802008000a3073c1880340800a1f048d20801208021dd02c2d480200803c01000464801e02564000040800649021ca8807808008ef28c9f880180800ef900b238806e084c807000034806c188c2401ae16ff08003e086c2407268919400010083b2df0002a080380800f0b003410802801c1a000242451a80078574c9800020a8614000a9a6650001a083341300010c808e08001f30846c0802a0800151080029308b17d002408005e748e8a48018080078b145a94801e082634b0002b88026026b9c00a80834fe10001dc80420816a410026088004,
  0x2c64001dc60c9e800d88f414800589ec508003828b7780088080079d0043f880b608000ad015f8c80480808021000814802403e29c00160800b8d0046f8806e4da7b4003a080016708003cb00d189005a0805ca7008d54800c24e6dc0138080395b006d44806803798400040817ef90004a48062080010f12a570822673a51400500730b404fe0805633000d58803c080326f02be70806a0dc9bc00720800371006078800602235c0102091bf1f0000188002d4ceb4000a2e9890005605c9a40012030a000028080025700f570805008fdbef00001081ae08005db0226a48042190a7000322d7a5c0042081c7e30000c88076245f4c00326aa6380060ae8d38001c0802209071a00800c0800e9b00226880720833bd70001d48006035028004210287c002a074be00044080058178b978805a1c1ccc003408031b1007d9484fe,
  0x1f6c1800340802bf30007808012080001f07794c80727e4b48001e080ac93000abc803025137c006c08000e9010efc80205120fc006c08007570031948004080862100165c801404a834000c6aef9400f003ea140094080425b0032ac803c080017f5c903481e008011ef04a79c82300fded4035ea013b8000642f66c007805058c003c080009508002510267b500020807079000490800c023e48003c080037704f3408054080047f01bc98800407a010007408018a7007888802e02e9a40038091dfc1000014800a030318005a08ec93300003c8032a89530003632626c001010665c00140220c40036080d631000430810206f614025001b17400c20802159085858811a080da51000604804608001f700c198802a0800b1500db84800c080e0270051e4805a08023e3013788801a204c5c00160800503d9b07880060813f2700011481d008181f10000d4811e,
  0x8044090004f8808602d41c010c38edac00fc0804fbb003c0c808402de94008a080033701ac10804408001b708004a30219f903b4080881f00022080ac080022d26d1f8801802edb80060531948004a0810fa3000284807c08090df00144c800c043224004a080025f1636a08030140300004c080e14f0006a8801a21b10400ee027378012801bcf8000c03d270004e911aac004208341d5000070800a080518f0037a480560802cad006d1080d208101a500134c807c2ae22c000e53fa38001081dde8001e0800d8d073854809c040a4c0002068cc0001008000ad0154e08018362970004219fecc00320801475006988876e06142c006c0b0404002208063c1001890801259f93400ae114390006008005d5067c50803e080d4f5000824804e046e38001c0812095001500805a0812c130022a4800608001a308001df0141c100123bf004001a,
  0x80e7d700021c800c1905cc000c0395c4005012c56c00220231000002081048d003f3480a0a49bec023008008db01a98c80120801c3d01095880220830d4900009c80240800125027d8c80420800371a60e48804a8030fc000a0db180003c080015b032e68804208082bd0001d4805a1c3710001e0800f530fc204801a0800e590316a08058080048b66bf108020898eb0003a5191d400ae08043a900042080020985ac007e080b11f007b2080460801f01000ce480184bb63400540ac8c3100000c805608001190800511013c7100289c7140000e283cf4026847148c0122173e9004605b69b0002c0800cc70063f880603a0618003c08003df003ec0800a028cd4003208014a10022a8800a0805afb00293480120800e0901131080600800e1700fb10803e0800a610049fc8094cf450c0018080011b01842c800608013671bd6b08032081384300013480601c3c4c0022,
  0xb19e4700000880e808016ed012b58833e0801d89003d9480220804555000df8800c08028bb00b9a0800208007f701d21c8012098f08004066ac98033c08069c5000cc0815c0800f4f0a9e4880021ba8ec0060080226309f6348010081f89100090c802408022db001f2c8018080109d0424ec805a0800cbb001e48801e82ac7c002c081974005a082a8590001d08022080e9510036e4802a02bc98009208d874f00001480125accd0002e08001e702b86c800e08023590027f88016080c4eb00111c811a080128f265b78803e7464140042080051b199628811a152f9c021008007c302db2c817a081c26d0004d0800a08067850010748024087163f00002480560804a3901fb08808a08036bb00100c83c0080349700943c80de080f8dd001d3880465c9b44002a889098001208005110191f4801e1124e8004e0a8e34005a08042b5001a8880182d9cd8003c0820c4500012080260800347397dbc80940a75b0900000c800c,
  0x800191014830807612f024005c07da1c0042341ae8021a0826e570000e482460806dcf00142884fa3a696400220472b0002c08003f5074e88801e12ce8c003c0bd3c99000004801c080150b0039e4802608001070243808010080bc1d0037e080084b3410001c08018b3000e88802a128a9c002a0819a4d000090800882eee0000c0c1a3800280800aab0284b880360803085005c348020080430f00733c80340de29400962e89d8010a68579c00c00806c55008ad4801808089b9001cf4810c0800151b5794c806c0800a490384b4806ead26180112080026b00db6c808c185f2c005a151388007c24c3c0022a100006b207e7481ae042870004208055ed0168e4802a2ac76800860800cb900b26c801008049df0246e480c80801ba700cd6480760903bd300003080ce170774007c0835140050407b6400362002f0001e081252100028c8096,
  0x973d400ea01eed00020080077900fa9080a8317e600070052e00001406a948000408000a7080016706b8b100680c7900013c08006ad0161b88108080094d063318801a2f08cc0048080035504d60c814408001eb0800287039f2d0064080064706aac4807401bc4c000a08004490206e8804a08000b31c821480240800d69067bc4801209ba67b00000880463c9b04006e08024cd000d008010188fa000420d00d4006807baf4003061d8c4001c0b9ba404c2022a70034208000e518b994803c13dd6c003801be0c0018080016f01aee48034722a0c008c080a3db000aac803608000c7080017b2ffd390070084062b000348802008034bb000b48802408023290024808028a65690002c0d4d98000c1055c000721406fc003c080f931000b148124964d94002c08007b5cfb824803604bf98003c08074b10013a080240469b800a60803d75002b5c800e,
  0x14b1e800060800959580cbc806608002390af1408018114690000603e54400020800871252200801c0801b3b01c1888030080074b004b18802408856000180801387248130802408004fd008268800616031400120756d800140802a8b01fd508042c22d3c0012080062b0e9468803008009fd00c8c880220807c1900060c805019f12400043352a4001e19cb6000420839e5f00057c810a080a0c9002dc8801208024df0d3dbc8088080047f01970480500802965006cdc806a0801591121ce0810408131150001188004080fd9f0008d0807808000613484e08036083097900045c80f208067190194b0805e0803dcf0005f482c07a7db4025004859401760808641000268801c6c4bf000120892fe70000b480300810dcb002e748038080046300a3e4800408047ed000ad4802008009850178f4807c905c34009608105cd0041d0801a0800b6500607c80480803ad50017a48066080036d02d4a0803c19be9802f2,
  0x603d8000208001a508002f90164bd0042066af0001008070f9000b7080e008001a3019090800a0800ad90019ec8018258cb400141b65a4002e08f2a01000018800e0c2cf23000004806a051be8007e052ca400e67252d0006a0803bcb0004ec81101ce484000c9c29240030080ae05005174806401fe54005a01ebe80002d1cca4002208000e5080035502250100360447e402c6080772d00ede880a6042e7c0246080044300a5f0808608033fd0079ac803676a0c80060034a7800103e60e800320802ff500303480045e20e40024080066500245480841dddec006c08000a70800139016b85008c082083f0001cc8198509b04015615e2d000280812c1f000f0080300801cc9013020803808008cb0c3e50804c14f028004a61564c0004108084001813d04c00ce08001d300ec50807816b94000160279fc025a0802e7f0005e08424,
  0x800a1f068e0482c8080123700182480de08005292405a080ce080b82d0001b480220803ee705718080480803871006ab08008080146b145ca08030192f80000a08009a309d314803c0c1f5c00360801c13000a9880f60810bd700459c812607b450005a035394001a081c771000578805408073ab00b0c0801e083d78f00013c80248df1e400f0080453100715c81c201e48800ca080160f0c164481dc0715f40006094b8000040814999000378815e0800e7d0017e4803c0805ea50007ac8034078384008608125b9003f10819e3212440028080246b005004800e080078d017678806a08339ad000324802a08000df057300801808004b107be70804a9369d4009a08011c502bd288078baa5a8003008013df00a578801e27dc7400aa316708005a019f3c001c080014b00d35c804a0801e0b0027f8810c08003e50a23f081100802027003290857008155fb0000d080180800269006460806601ee7400be,
  0x6b52400420800a7500a00084e608109e7000784806408002692c40cc80080800167009e2c804228ca6800be66b85c000251a4c800f40800b9904dcd0815008000e9028d708072080193300531c801a06164800ee093c96d00000c8036022950000208002090800577010335002208228bb0010f880189b4438003808043e700bd28800c08ad6ff00005080d00802921003e10805008030a90008f081742c427800cc02b2d0001c13b8880122080028102598483280b906400180544a4006e5deb7800282f8068001e080014b00ce64804a4baaa800a008023c90066488018023358004e080032b029f048018080019100c894805008005991ae274800408017e129f1848042080048174f430804208011ef0379ec8062047e5801120e2494015e5156480114380500008491f9d8001c080007f05d3c080660800293042fcc800c08001a508001c90fd9ed00020814880216,
  0x8000c511c424807a0800af3003688801e0813dcf00139c808424f1b400a0089cb1d000084844c073aec0028080f2b100252c829008027b9021d84801e179a70002a08003b300934480b2d5a668012e0801ca30c4bbc810208001cd008fc88064080008b07803080060812409001adc8042459a20004a4d59ac000404e7ec00060800a8b01f6c8804402b4900010022d70006008009ad006cf080ba09000fd00003c80c0081a66b000a2c82cc08011d7017c5c802808004c7d194b4802c0d05ec000c080089f1bc154801e0800293059578800a03cda4002c130a140010080692f000da48162044838033610269c00c6081fa5f0000c0803e080020b12f19c800408002a5036144801e0800151014700803c081a25b001098800e44f4dc005ea0a4f000500800175079a50808a23d7b40046080030501bf30810e080007f2182d4800e10c17800220800f070256bc8032080025935f6f08006,
  0x80184d02e98c800e02e250001808003f101d5008046459ec4001813d99400249d8f84002a0800ce30012488002080e57500022480060808da7001fa8804c0c5100007201b0fc003cb71f14004808a55c900003c80140ab914001616eb40003802821000640741d802040801f97031c80812682c71c001408100730012bc800608013eb00130080300803be30016a08028023070006e020f0c002408001f3080060d009c1d00040644f400f8c7bfdc008a080006b0800139321921005e08006b9127e84807e83c9280216080298300066c81a408000e5062634806e0b102800d0366168001401a95000400800599004d108038080064902cba080841f5118005a0c775c012a78d110024e0802b6d01e94c803608001c108003df017a39000a080029510544480420800053088ef08066056fdc004e080043f074ce88068238d480022038ebc00b4,
  0x35b5c00140800a8501c6cc8018290aec00d6082cff5000420800608006cd3d740c80021431100052082fd1d00090c801e01e450003c29e008008409b6100042c42bc402e24de4b803440800557079b20804c08015290414d880327cb80c01900e8c74005a08001cd013dd0800c0801433004908809e08000df080037101b83d001208fc180088080114707fd888054d579e00056083a939000094805407a36c0036081a1010000e0801e080f60d0027dc8016080076d64cfc8801403d4b0004e08022090008bc80ca04c32000a402fbb8003c080276b07f8e0804203494c00060802581002210802810d88000e00806ff70092c0802808000c5080010102c0d107e20a44bc0034028434003008003fb0265148024091b0c001e210c60003608009fd07617c8014080c92f0001c48010266514000e08036ad014e30816608000ef08001b10404ad000e0800067032df8802e,
  0x841ecd000104801208002a5007538803c02254000060401ec003a0803761001740808c057298003408000836fd440817c082cbf9000098824c08005b30414d083725ffeac000a35b7880054084b02b000030801a080022303337c8058080010f0936e48026080067f1a8ba080220a7664700000c806e0800b894e7840802e4d43240026081435d0002688084080018d08001c106ea510028524f4000140802b97007c88807608026b30025ec80de08005d1006270800c080095507345880aa080048b01ec4c8012080142f06f2208016382cec005a08005110ced0080240802fd10a1958806013fc98007408052970066d080360e030c0024030e6c0076043c5001320800139080022d036e1d0446038f8001da083590f0000748034d3d49c004a036b300004081e0530001f8802a0809cfd00414c80bc0bdf8c01fe08002a107b400801c11f148000c0801237001410803e0d943c001e08008f507aa28800a,
  0x5874fc005a080214100b448803208024dd04d294805e080038fd4ef08801a08022b700773c861e2c27980078080122b054e98801c033e1000ba080de4d001a94809c080002b1a6364803cb5ad9c00620806a9300e15880060a8d84012a080bb610007c8800231aa1c008808112a9000ec48036081bfe3000288803608008e10028ec80420808ff900448880080807e7101343880a008e49bb00004880080800067107a98801c0800d856c4020802a08053630311dc8014429884006608bdc9d000068810c08000c5017340818802395002ec109a28015621984c00121ad3a800120800c5f0994d4805408ecda3000024816e0209a00024080102530ce58800e4235bc001e08078530004c0802a08857530000dc801208001b1012f2880c402934000080800ab500539080120804f870079cc805a080327b03dc48801208007ed0095bc8022037c5001100958700022229b6c009601c6200002,
  0x51990002408005e700ceb8800e080157f00e47c805a6f1438002408001370108b0802a0804d1b00091480b456954c019008011d7099fb480260800101019ac881f2078124003408036b900ff3c800e0802159006d4080a00a3080013a308c5402d02e96fc0018080289f00884c80240da5540028080017501509c804a0833dbb000130801c0805ea5010ba880cc0803379008640801e4d051400240801b8303eea480360800e270151b0800e5740c4008e01c36800142e08b000222450dc01ac0803feb02743c805808117670003fc801e08497e300007880b60804b49005894806499668401e20808885001670818a08082090034d4819a019aa800a0080390100b0288018094334b0000188008398528000408004bd1798e0800608006c52b02b4800e0801fe7000bc8802e08140db000ec480d20800c610072d880bc080ece7000800804608012793280a4803208009c700395081444980080016,
  0x81333300015080542432e80020080080f00b858800a08007b502022c80540800eb10169448048029e1400480805803004ee4825a01dc9802862863ec002a08001f7008208805c83c6c000460800eb7011d24801a0805e85019f008012080077308c114802e0800115207480803c080146f003eb8809e080068300c1b480d80800a610aa2248018074cb4002e638610005a0808dcb000b4c801e080228700bfa0801e080013d024bf480240802861000f54802604e310005808000ad08005030286e1002a1e219c00660a9500013e11dffc00d4082ead500013c8064260874006008007bb01c1c480841ca43c0014080c509000afc807e0819009000278815604e8cc000459b944001a080062f29c840805a080005308001eb118dfd007808002ab09734c80ca080018d08001b106352900f6086f49700006c817408006df00846c80a208519d900003080201ea630000a080041900504c8018085421700009c8174080003b08000590d4ea500ea,
  0x8009890fe104800a080375d05fd308050080064d007250800408016330050588042021564001a080032b109eb0800405f358000ebdb1dc0046080f455004080800e2f746c006c08000c50440d480a8080b5af00af1c808e311fa0030008001cd16abe081280800061ba94d0811808001670382e0818608015970036cc80561fdd58001e2c680c009a3cd0f8000608269270000b480140814b850001f4801e23ffc8001802e9b8003a084161500050480200801795004c0c801c0803b1b0009e4805a20d97800560802ccf0a42dc807e0800b7b016f10800608263a100053c80160800137017bf881161f1c9c002a0800dd3639dd882d60808e1f000824807821412c001002613c006c0800abd0028448008142f940022628dd00024101418007a08c4cf100007480460800fe9007248806604a01c00aa01c9e8014408154b500038080040801da5016b18809608004090bfafc807e,
  0x29e080092080a22f0004fc8046080014b03a998803608008291870bc804803f8c400540871b9100002480063b7c7800060810525000564800c0804807004a048020ae95b400120800d030c3bb0801008002f901689080140218380048b4c8c8002a0803b7b000fac80603a66fc002808137e30002648072080130d1f7fd08062089670f000064803408364c006008033d307d7b48032051e2001960472bc000e080160707cfa880541a3f500124080026b085ed880180800b1507fae8801e0d6d4c002408002cf193404804a080af7f000b60801008029ed00510080500905d3100002080060aa6cc001c080010d03423c806808000b30800959015ecd02be16b8b000e2080015b00d05c837208012c100f8b880141e590000d00835cd10001e0802c08298250005a8804c0801ce11bd9b0802a0802b6d0298a4803c080ea71000b4c8056023138007cb8f200001e08008f523d7a480bc31220c0054,
  0x8004811e3dc8800e60d46c0034a19a3c005c0800347092e4c8046033000004807b8700044a34e88004208015650330ec800408001bb00ef7c80140805d05014af4801c080029500b7fc803e08bf285000080800c0800097067dd88018098ee8009604901c0096d622e0003c08671e10000e8804c3e30100308080047f00424080480801f010200b081f608006cd056034802c1d708c00ea17e8f800be080067902a5c48120080803f0017ac806229a78800060802db5002c54803a080029300844880147a5070005a0afcc4002e64aee0005647611c008808018130ba93c80480801f9700078c803808001b7260aa480040802f27000d8c803e3383e0002e26e1ac00e4080060701fb0c800208000a70e7c988112080028d0e02bc800e07daf800847a9450027a0937fd500002482c0080c0650029e48124080161500477c80f271ee10019208009ef007e4c803a,
  0x2c08f000480828099000460805406ee4800c4080ee4f004830806608010f31025948114080dcbd001ddc803e08005e70f93808018082236f000530801e68cadc008a2f4a0000160805b3d010134800e08016250276f880160800ec32606c480260819cd30001c0803c08000b50329488156c3c4f4007010724400c0055c74001a08001b108001c901920900d21b8b5402160800d3f12d958816c4879e0011c727e980066080016718edec8022071f28006e0ffa7c000a080004f3af3c8800c080009502bc50804e71bf8c00660333d8014a090dbc016a08036b9008bc0804808011050047b080180800ffd169d00802e083152500048c814a0812193001d7080c80801fff047d80801054b820006ccd4d180050577688000408437f30002a0809808256ff0002b080120803091006274810e175f10001c081447f000bb88192080072701aa6c82f4081732d00159c80de080089b6de5708054,
  0x100035901ed2c80c87159b4002a08001370fc9e080a208002e32ea3fc80240800f531ca02c800c53dc5c001609eb50003e0e7f4c008808000b508000d3715d05023a08001eb080049301e0f102a2080926b003f44800608167cf000dc080342f3778005a0ac2cc003e35ba4800d808014a110d12882641e3cb00034080069d026298809e0801c2b01a87c804c08002a508556c80544b08dc003008001bb10802480080a718c0028080518900ad1c800608007132e6500800811c0300024aaaa18001e08005c900349c8018b4b56c00240805deb005fe4802208003a92e2810806c14dd6801f804d98805001b26f80030080280d0007d88030080044f0639e880120800089122a4c800408006d905ccf4801e08018eb00264080300800755395b20802c0800305004ef880463e3e140060080094d08b95c800808022e5000e84811eab4fb00012067efc0066d2678000540337c80014,
  0x52e0400580800c31328fbc81260802db5054de0819a0805f630004fc8016080002f0ad400800e2ca32c007c080fb7d0002c4822808018d106aee482b8080009d56133c806c08006bb003474819208000c7285c3080140800d2d00480880480f4388008a081040b000e74801e0801d9f000c08801e17672c001608004cf0042c080380829d230000d0805e080eb010021e4801ab452a0002aa719bc000a35be480026080739300e944801e080110b00581080402984d0003808003050f9b80802eda6b5c001e02d8b8003601a4e400e608016a9015bb0830429f83802c487e4600180654f60013e142b0c002a0862893000150801ed086840044055c1c0070080090702a444803842b854003445020400f20800083187cf08010413fd000020315c400281c9fbc000205ea48004e0848c070001cc803c0800bc309559c80c608008418ca248800a,
  0xccbb8003608002dd123f24801a087968001867146800160819f7b0000b480120812dd50000d88054116190003c0807c8b0001f8808c0800b1107b7c0809c1c5aa8001602ff94004a0625780004080060d0180c0815608046270092f4813a080017f015a6083660c7bcbb000004821034da04016e135ba80052080689f0004ec800c04f92c0032088563f00005880a009f868b000018800c080b6a500156080780527d0001a9b756c00340804261036d5c802a87f900003208007b563244480405f6bec003c649d4c00540800a6393825c8032082ce870006f8804808067c100c7b880460805539015ccc800608139510000f080120803b2100ff0c806608000ad08000fb172c810044086788004805d95800360814ed50007f4802e08017c91f1b208012080668b01dd9c803608024290117f0800c0800b65801378801894a7d8000c08047ed00fe10806c0801e2f0007c8802408000a70d2930801a,
  0x80114709b6f480e00c8f7401aa0801c330144b08174aaeec800341c2ae0023651159403f65359e8002808016d92239f88006080068501971c801208002cf00622880380800f4d02156880040807a93007d108078a40fa000920e3984000608138b30009b08028080030523f0a080ae08006b9112ecc8032080041901b2e0802201a214003604ce30001408009f702b2b8813832e028001808693a9000098800408016251d31608096a9944c00300800d8503726c8002b626d0001008062d7005df0800c08006bb65fa18801872c3a800560809bb100d444801e57d00007de095db4000853cedc00340806d270005f4801208031990015d8809697d64c00084d66ec000408007bb0055448030080035f19e03c8056d3c748005204446c001208020470992708014080b2690005188060085c3170000b8816c5243d00068080016f03c800802408008c30a1df88010,
  0x80257302f12c801008003b9b1501c803e0820f83000c28802808000f1020268807810384800a80806ae100043882d20800d2d25154c801024f9e40038080183702a2fc812a0801d7105934083a22c39ac001e278640000c0800b9bae5fe880547dd0000024618c1800380364480012080023310db9c801e2233b8009008018ad001178804e080c6a900071c80362ab740001e08013931ef1b4802e896b3800482ac64800bc07d6e000a8080013708001b704567100160807051000474800847521400282359bc00b608029870061a8860c136c40021c0800043043478805208029a700486c803c08068870017ac80020801a930021b880300a2008003c3df9f0003a080399b0003e4805c100007f0dc2bc80407880f40018045e94000c08010e7001c5c80122b8b2800320d22b40010080228705c34c80060806f8f001158802a0bf01c008c085fbf100005c801c,
  0x291a14008a080481904899080180b59200018080854f0005d080540374e8000c0800665003210800e0801f0d001ed482e01a5fec00240198fc006c080975b0108e4800c020814003c08078d900279c80320454c0001e080cdc1008da480180801d3f000d9c812a0801021003f00830c0801f5100277880c8065918012a08010910365c4811a03fff00012080082701692c803008003d709fec4804a050558002408000e900fe3080109c6f900026080368f003eb4800c0802ea50024bc800408008150ba654804a08032d1000610801e08007bb008b348042080191b1387908016219d8c00fe0802da10154b8803c096a0b90000108010655b3000861fd584008208007b50f7ec082062055340100080115f0012248212abfbb0011e0800419090174804a080e5a50001c08004080594b006e58801408005ab004cd08030080337f001bd0810e17ac140052020a90001e081d4b90001bc8020,
  0x629380006a9996c007008087cb00ba24803c08995f500009c8008080014b080036d020a4501cc0808e150021848110080013347e57c801010b96c0018518f0400020804d9b0011d8809c080613900ca3080a044ccd0005408000f1057168801a04856c00c008011270185d4801c0800509a0a67c823c08f14403a21de9c000340934c80054cc81900014080b735000ec88024069340001c7eb748007e0801d7d00168c80744fd19400588100cc01fa0800b150062808060080061701b040800a366444002c0826a970000ec804608094130005b8801e0815e210014ac801e0800b115399108018080099b075ea0800cb611c8007208003fb04230c805c01cd5401a2080eadf00019880060e46e4001406691c01c26b92f0000a080051b002ba4805a70921800120801fa5000b4c80260800815022d08808acac19c01aa3eb73000306c08300046,
  0x800851055ae080ca144dbc000c28122c0006081a9bf001ff8800e67de4c001c080007f3f35f4802a294a800042462e94018c08000f100f11480bc0801871000a54805a025bc80010058a5800ea02c2140020b985bc029e0803139074aa8815e08060650013e48036080092f350da0805208003f539ed9c801208aea9f00004880366ecc7c00d208001af046068804208017cb000edc8002c3d0c000820801549006234812608001bb519f30800e081714f0000bc800c06c9440004da265c001824e79c00360f8ad8001404b5b002d665f01401aa0987d000100348f0001e7521b400a80f4adc009c06210c0284080a765002e34800c08003a901007c805a08000d31d00d8804608000e90308f48116080127d013d00818008008c3007a0080120464ec0004082c5d900006c805a0800fd159f16080420800d3f01d31c8030082718d00036c801a,
  0x800047a5025880300812aaf0009a8800c0802e1f0067208002adb124002e080bafd00a2008002790b1c00220c7a28005408005cb027db0803c9fbce800141253f00024057c980022083807b00006c80061f7da8003c180de000cc080040973ba988006468fe4001a08018550012988046063c540048119c6400a83ca44c0008068f44001608000ad05da20801e0807a11000294802a082ba030006f0801a917714013c15ce340036525708002c0801ec100f220804c152ce8000610d85c013e053c4004f4143f48005e08351130004a4801210c9c800203992a80010080b6ef0019c880b4080587b007ad0817c187b580036084804300005c800a08001010133c88012080102b07aacc801a08000c1080020b05ab210054080a8550045b8813808276e3000ef8804e86632400c608069bb0114e0800c08017410e9878801c0800c73011a3080f8,
  0x1eaf000160800cb502a99c801a080c7ff0068f0800a08066e30002f4802a0800dc7054b28801408007c3029a40800a0806191021cb480440464b4005a0802795003f1080160800fd306d344802a084622f000150806008010394eb4f0801e08001610254dc806637606805640c1f2002a076c7a000140ab2625000008800a080043f5856b4800657d2480014065ab000523f1c2c000206813800780801591060da8803c08002510463a0818c080071f4a7d18801e0e19f40018065fbc00848099b4001e080121f03b7f880420f472c001606aa8800020f74fc001caa1a8c001a08080210006e880040f55b000120811d0d0012fc8030080775f000b4c800e928cd000160801d4b00999c8032053b0000540b47d23000008802a08027b30af03c80300808893005abc819e08035bd01d9f880a838916806d808003b902fc188114058240000a0805c870007d4802a,
  0x800d790021b4806210a500001e0800cf100f43c80100801997016734800c17451c00de080152b022cb0c0240807a15003ee8801a2cd6ec003008048590017ec802a732920001208069d30002848012029b58004808016d9001528800c081a23f0001d084f221fa3400780e842c00c60a0fd0002a40f6b400a208000df08001bb142e3902260800dcd34ab148014080072700205c80c6080f2ed0002088016080085f13f8fc800608093d7003780802a08007f70023648054080f7eb001e9c809e38b8980070082d4af000228801a04525400225e7df0005a081b6a10005ac801a08064f9007fa8800a0800db700e3948012084ad9b0000308084066918015203740c0246080250100fd4884622f39fc01560c31280028087b580068081070b0000f8800a097cbc000e154108001c0800061080033d0a95610018373f50004e0648e400260800ae700381880d608086f500153c8056,
  0x3755bc000a575e08002a0ee4dc0018080006b080027706603d001e0800b8d0155e880c0080871d000bb8801e108aec005a080022d077cb8803e38d6bc0156080260b03005080100c4d100054080187700e41880442e0d2000a63d85040038081410d00040c80d008032a70034ec800c0800509047ae48050083b24001c08211f700068480244585d40006080002520f400805a03addc009c15fcfc0012c129900002080c51d00076c80341137840008047edc003a0808ad1001b00805a08006470098dc8098080179b0017fc80a80803d7900dedc818c0806cf50016fc8078080fb47002cbc84fe0807195000778805a08008db00f494800a0801085018300800c35b39800603e7678000807cbb80022081003f0011ac815c080003d08000df079eb5019208ce4d9000048803c0801db300c780801204cd4c0030180d8c003c0800bf50e2e0c80020812b6b000280801e080189d1a3b648040,
  0x8001bb08006cd0100e500782315d4004804efc400120814d41000158802a101c0c006a08082f10074408062019ef40024a4753c002e0800175080031d039829006207b5540004080229100162c8026080c89300014080480801b91000d10805a080065b05cc0c801e02164000d80800fa70380f080642303580006092b55d000024806852f064002a08003b937034880e808651b3000048818c0800a75554a90800208001151f115c813608001c1014dc0804e0c88bc000e0800bfb601018800c09c2b0003047fe3000240e87080016674bd40014172d84005208012af239430803c08002410105d8817c08014cb0caea08034603b88000e08001df184e7c8070080019108d75c80360cad10008604be540034080038b030b4c802010495c0076080443b013a1080080800dfd001520801e7902740018080146b0924a4807e313da800f6190304042c02267c012c,
  0x1970a0001808001f7364950801e037d6400320806cfd0085d0813208000e50303ac81200767540124080018d08001cd12972d01640f0c4400b8080034700fe6481646e6af4013608012b501f06880900800029080003d2a86e900500800ad91fa6d880040918691000030811c0800469006278800c08004fd27d72080220e8ac4004a0800119b23648800a08350710001bc8002081550002e06c87c00b437c3140068c0e6fc01a2028098004e080281f01aa54800e1edd60007202d2a4011a0800a8b02a87882140800d011a24a0818c081da67001758802a0800aed0069b4806c0b814c000c0801c45008ebc8014045bb4002802547c00360801f67000de0801a0807f43000a6480040802fe70004a48044312184001c08004810067d48002092594b00002080108e7040001a08085cd0050ec8018047c54001008012cd1b435c82769b4870013208000b509e6c481d4d6710c011c,
  0x34134c008c08006551fc394803008007eb020ddc800a080292302389880fc84a560001208001010139d480028cc3a8003a0374c400a80e05bc00f608009590e1f4882485b8de80070080393d05e12880024050dc004e9622d802d40801ecb002eb08038258aa00016080003d04c8cc80a80800305399fcc80845213c400080800463007a44801208386690002688054080004f2ee340800a08005570190bc803e08003cb04ea30807e08c5b4008e085e633000048812e08ca5c0010c109440014080093505cb8480540801e3d00be54802208043c7004b488108080551b0009488230050428013c2752200216080040f0064a480de0393a8009c08005c900bb80804ab59e3400064ac720000408005b309f738801a51f52c005a0679d0001808005f3033d40804208146650006f4800c082a97900013480480805c1d00e98c80460800dcd0ccd6880b001fbf80004,
  0x5148400062cfc60004608b6d1300002480183d2c0c005c0808ab300f0148028080043f02682c80720825127000dc8801a0800c5b032adc8012064e200024080028d00998880300434f8001e35a314004e0871a0b0000a08028080158f001d10800808004bd4433008088080018d01a7f0802c106298002408006ad00469080d8087be00004080090504a83881400801c2d09cf9880a6080001f080085108f91d00321a1aa800f0080060d004ad8802a0803413009cdc801008c207500005480020835bdb000050801208002a5036d64802e086e32100009080e606ffbc008208205b50002408018084f487000030806e4a425c01420807c19000690801e01b77401f40800c5f01983481ea08001bb021228808401bff000600273f0003208025cf00070480105067cc0008bdf67c003c3b301401000ad3ac003801b59c009c236cfc010e0735a000ae08b549f00003480d0,
  0x87e74f00001c80660821721000370800a082b06d0001a4801e026e80008c051608000a0800233053ebc812e080de83005d0882fa095644043e085d53f000028806604e9f40016080004f2532908036290ba40038080244d0b695c80040800d0103bba48018080c3110001748002501bd8001c08017f50086408060080033d093780806008003292a834080060800b57006b1c800c03d68c007a0802e01092708807e080067f01309c800408047cb0011dc801e08005a70350b8801260591c0006912318000c08009c70196e0800e02b66c00044135a400240907d40032062050002e08001df02970c8014081065100107c8096080020b008de0800408d5f0d000018801e08f1b4003824c41c00700807c37000624801e0801ad5043fb080f608027e30006e481c2a3dbe0014a151584052e081210f003d50808a23b77c000880573c001213a378000c0803139005e108012,
  0x8dec9500001483e208003d707fd1080a80800a6f377a008006121d04000e765898004c08037c90054c0806008000e912f1808054082396b0002b8802a12c294002608e2680048d825e800520814d3100027c8002983200001e4905f4001808007270455b4801608009fd0688f8808acf77dc012c9d3fbc007474353c003608606230000888028075fd8005a080207704341c802c080158f000c34801008009550ada5480ba08011591cea98809c24a680003e01e7cc022c63d20c05900825cc70000ac81681810cc001608003fb005fd080302058300062561a94005a0773f8008e080083300357c8012080042d0234d8802a0e133c00481308840060107c640008080121d001b5c80240817249000764806a0806989000348800e080bef30018d4805402a914007e0808df50002688010080004f20a828808a0828cc300039c804a08003372cfaa08042,
  0x25f94001c086a0ab00005480180800f0d02132480780809c2300147c805a0908827000030807e04d46c000603b4a8004208001af113fdc80720800923012360805408001f73acdb8800201c174003a23b5c0009c0503b800da0800029062e54808a29e3c00028080028d00a23080320801807000974805e0800065080049306f511000e02d3bc0046087505f0000a8830e091bf03000014848061c12c00de0825277000070805e1ea14c001e0800c6111c2f8802020591800161202ac001208025cf006c48802a39b3340042080134f0f72f080720517140014104eac002801beac006e081467b001618802e506814000c159b7c0032080033b0118a0803490853800140809161001970801e06c3bc000a0800133029e80802008008270112c08018082cbf30002f080d80801ec5000d60804614a684007e07d6b801e00215e800e61f66ac021c,
  0x863413000044802408001eb00c784802208000ad08000e53dfd29003e0320d400d208001cf22e2488024048cb00066020434002e08005111951f8807e17a21c000e1106f00040080033d00ce10800c08dab3900004880720896b5f000054802a0268e0001408002391d0038808a02c3b400ea0801bd90448d0804808001f36b7800802468c88800040800fe95bf110806e0800db71fee3c8036041458004808009850028288022100009d2b4ab4802c0802e7f0018448022080003527bf588062080692900323c8004091eb4007408006a10030d480a2080004303aa0083fc0800ab51d948883fc0814e9d000790804c6a6f98003687bcc40044080013da5a5dc8012020020006a0800359008ff48032069dd800180ac7f8001808205ab000088806a081a8b700036c800c120624000c03576c001e0800e5d005d78800c08002dd02abd080e4080007f08002c502a4f90008080686b00a208801c0a1ca00002,
  0x8000255dd800801e066a5c002002b79c002e028fc8003c080a09d002df0800c0800a9708fdd880240809a4b0032d08050028090000a080358d0021b48006080010d39063080780800883016c208170095fc000ac19b94801bc08546ad00009080560ad2ac055e0816c450000b8803c0a691000e20800463015b348044346c9c00060801a7d178268800c08196f30015e0809a3a944c004208001cf2b2bb8801208001670216848036080035502a8e8800208005c90083248006038e28009008000e31c0388806a0800bc3001d4c803608015cd1fe2888056192224000a0809bf9001068801e08000fb014c1c816a626938005a12554c001c191f7c003003b814002a080395b002328800cdb13e00066080b1d3000c2480140873fdf00014c804c080b91b00030c80a80832bb5000264805408004c105c8bc80ba11cfe80024c3cea005d0080010f080015103fa81006008024670096c0800e,
  0x1926c8002e50858400120800161080044900b71900480800c910260e880368e7dfc004a22bbc8005ed93314001203d6080030086c31f00004880140801efd001120804604620c015808080f50034c481c8bf03cc017408007094dedec807c08002ef0aa13c800808331af0000bc801608003df5409788006080028308003d1010be5004806990c003c080b27b0052148030122424003c080013308001b703573d0018080e80f00017480860800b8d6f3a30804808001250800313016301002809ef7000089e93e0005208024790040ec807a080648d0002788030120cc8004008218b7000df8801a0801003001054804009a56c008604e9c8004c04e5d001f8080360502dea0844c080510d005408825c083010012808085a9000bc080660febb400ae6cb9d80072080cd930057d48010095c18500000c800e27e6a8000c080037100e7e0800c0801b80012080524b004fc480340817e4f002844801e,
  0x80040fa5339480b40553b40004080b387000b64803c02f1240056036ab80010080002f317ce8802c044680001e08002ab024f8c80220800191adeb00808602522c0042470a700054361da80058052ff8015c08591c50001208126080138100438c806c459624018008002dd037cec82e20802395000b2880200ac0ad1000008802408000c104565080360800eb100493c80100800101091a64805c2c392400780f937c00e4080030100d08480280801afb1c302c8062080022d078c2080608bf120001e0c35540024a85b240012030cb8000a0229a40024062b140092029ab8026e0a4bf5700000c8078080022d08005950142d5001e08001750250508024057228000e08fe67b00005c80060801f7b0123808060085430b00004080960805c2f0054dc806a08000bf0c684080620800c319f8b24800a08046cf0021a8814c08008ef5645f083340800f0701c188802c080f2230001f0803c,
  0x100001f3ff7f0802a0847daf000254808a0800f43013b28803c080032900b9f0800c080a3db003a28803a08004a9055d348018c5aad4000608002bd401d48801e08008ad006edc8096080002912a980808ac7560c005c3c150400bed7e8a800140802acd0037f08028080076102e2c0801e082da430007bc8044080da59002b9480340800a67006414808430495c000c0800305ce3b5c8044105314008a021f9802100811da7001b38807803be28000a242cac001827b70c004e082af77000078804e096477700000c80200802ed30004c4801c02874c00b42e44fc001808003f50a6a9482e2080006b28fcf88116080064d00358c800c0800b4750738c805e0800bc38d5c888060080835300043880140d1ab0003c080ab070002088022887a3c003007950c00f608001f3047c2880ec080013d015eb08054080696b00c478837c0802e9706c1b08062022d2c0054080217300142c800608641890000588006,
  0x802ff5017214802a0938e80056cf65a4004008986690000fc81e8080007fcd6f04805208010a5070158805c048e50016e08005cf0af334815c07c7240028080d8bf0032ac800e1c82f000160f4ddc0068037624039c0617b4016e0f7f000010115f2000120801f49008694809c080ef6b000abc80020804bbf01b58080228da26c004e08000ef0800239013321006608070270009e4806008014cb09eafc800c055ddc001a093f68004c080019108003370109b1007e08007d300245480480ad88c00260800b29002dc8810608001bb56631c803c081794b000864806e061cb803d00ef3b8005c0815d37000aa0802808001f30ccc9080023c5f440064082387b0002c4801201c3e00032083b6bf00053c805e05cdc0003008f2e001e00801feb0358208020080035b0105a08010080006d2a33c082d202fb6400840800dc9001b5c802e744168000e080380b0096448006,
  0x698e8001806fa08002c0800de515e2a0800408001cd0ed4088056087837900005c80f40801dc5074c1c8020086c25300005c800a10539000720803173009c8480c8080120d0570dc81ba080042701510880720803acd008acc802c7491bc000c080fe8f002a1c805e081c96d0014e8802c0802149081c20808408012b900908882e821968801bc08011150ee1308136a73c7c002a0802a5f001d1080080892000024020228009408006d9009ed0806e08d507300002c804808024b500541c802208001eb05d1e0801808006a300cbd080020284b40006083d7050000a0800a0f972c003c91f7940090080033d0d3d34801208004cf02c9d080085008c00058080179b035c70809c0269e80092080013d05d4e4805a08002950bd100814a0803071061b34811208000a301bdf8801e2b96ec00f6a41d20018801fa300034081bf23000138800608032f300378c806c59ad74007807a85c000c,
  0x800641897a388036080011908004d5029b8d002c080162503cecc802a0803581001a908036083855700025c804e0800971001a3880a0b65488009c080041b02a2d08254045fb800d808b27b100002880640768900062080007f04119480340803307000dd4801261c02002180688f000be01ff740236086b9c50001b8805e08426a7000054801408123df0023cc803c0e7164004208001af30f1888030080a1530062c8806608008cb004ed480466c3f90000c088687f0000a8801ad397540054057cac00be08004a30bee008122083a58f00013c803c0560e4002e08083410047e8811c0800e09015f508184377508001e0801051055e248086080316704b7a0801c0800137017a18c02a5c9724054e08015b50270988006087180d00009480160801091195f00803608032990431dc80860800b47001d68802a08014a100440c803a08019fd0b5740800e080094d1cb37c802a08003590097d0802208055c9021c0c816a01d4980028,
  0x1309dc00700800125012edc81fa1ba9180012082fa05000584800c0acbd400460801b47002850804e26b80c00680808bfd0005fc80ee080f233001c98801408002cf1c192081d81eb070016402fab803220ef2a40008019f0400660256480082080007108000c102e11d000c0801bd100b364804e08311cf0000f0800858198000721b5e9c0016037b300068080031d03cee08018080357d0044f0809c0824463000128801075a0c800bc0945f1b000020804c0802f4104c4e88144080033700e5808092080015107c94c807008002570c34ec80cc08020ed0d1a3c800e081fac9000088803c07871000060801d95005a5c803a08e759300003080440287f800365c738c004c08000ef08006c501de5d00c2254d4000760801b6b0066fc8174c01ddc04be080be150005b0800472e7a80042744d14001e0801609056058804a08222a300097c800c1c991c003008006fd19031c803a,
  0x1202540018046b64004c080443b0186fc80480800047124224806c02ef7400060800709011ac0802c08009a30c1208801808006412232988012080042d028514801e4b7dc8000403bc70000608002a53c24cc8018312aec00240800c0b044dcc803c0803e2f00b25c801208001a324d11080ae080028100bc94803c11040c006c083178d0003fc823a035f7001d031a530004e0812341001384802a080025700e2008028adb9b000180816a5100048080ce08a78130000748220b1bd6c00200810dcb0004c48102080058109262080400801c130175e080c604e0fc001808064c700075c8044089e2070000c4805205998800da080813100112480163b0b6800b408002871b8250815808000b3080020b033801003601c934018408004cd12d284822407ce7c01740bd07400040805bc00620b6e70002808007c900c3c0803008043f90079e08048081eb7d0009f0802a08007d302469c8008,
  0x9fc82f00000c8062233590000a0d704c000c0827ae100024c801a080249b05eab0800c4489580046b1b4fc001408012b911d464804208001d300ae40801e1ad4dc0090080018d2a973c80ca0800b65008d3080180801a17021ba080180800e35005a3083f008172030011d08396038d8402165127480024199a7000201d7a900030080549d001850805211423400b408023330317f480020800ad9035ec0802a146bcc001e080014b03de70806015f3b0002a0800eb10b90e480120801eef032258800a0805261001be4802033bfec00062c9dc8001802de080024764e6000460e2974002a080163301f2c0802c0803aeb000d88807808037f301f3e8803c0801b6b062a80800ab11e0c0042080008bb9bd888008080032b0800a390047f9013802f968022e04024c0186a99d00009a08004b10a1604801208008ef0020588062d7a7040430080d15d0025448044,
  0x1e7ac001008009d903efdc80300800d2b01a04c807e3174d8004a11b154002e08008f9038088805c219530003a080009d354534826c021a9c004854462400280804109000c6c802a094177900003081ca0801639000a6480700b4bc40278407c2c0082080058f07255880cc080db8f000bd08128080021d007340804208000c509d33c802810b6fc001408056b1000a3c80124d306000a039702000200803c35000be08016080146f03498c8062080013703d4f0800495fc88005adb309c00960800e4b002ec8801a080441700143c801e0800647012c288040423198002408003472d13b08008084635b00008080400800e7d00480080600a25400182097754018a0b13a8004a08012b5035e7c80d80804bf7001ba481566c4b9803e208042d300330c806c01a5740002b0cb280076d54e0c002408000f108001f30197dd0084080011b080013d016b8500440238f40010,
  0x81167d0005b8808a0800f4d006714817a08009a90073508018080009d08000bf073fe1001408013f303e9788018080759d001aa8806a08012df00cbf480560d12b800ca092eec03f20802f0900dd50802a041b9c00ea4b3718002e2f0d5400320800f7f0ae93880103e1a98004a02163400220803a4b02ac3080140e3998001808088d3009028800a080fc40066080654b0005e8808a4574ac008008016c3000dac800a0892f1b0000f08018043ce00044188ba8002a080292100b23c8060099de1b000014805408051a1005c0c80b43f89ec03600803ae1063ecc80ca0804c0f0010e0808c08000c12a10e88018080464503dd188010080000b21a548805a0803d1f00af148098080346d06037c81360801933046cc880060871d400140802273004694804608001df7417f88096080006d03fa2c819408294bf000df4819808012292c8ae4802808001eb01287c802a19d940009c0800407008928802a08000c101674c8080,
  0x85dbf80018080b82b0005e8806008014750162d880080811b55001b6880287ee418000201a98c000a0802bfd002c10802a0800d3f0038ac804e0800c830079e0802608ccf5f00002c80040806e93000cfc8006080024b1a13c080488b67d0002635b994005e08026ef0005b8806c080085301ea5081382002200084020a48015e0440a40010080167500b3c4802c06c2fc00540b077c004c0800f2500b45480ec08006c500841c8022290f880036080a699001164802a375528021008099c70002b8809c8695b0001a026fd400040801c2b000d74814008010f102135c800608ba7eb0000288022036dd4003808127390021ac802a08348970001a08084636ec8003c0817689000220804e2a23fc005a0561100084085ffb1000058803009a208006414b9e0004e3481a4005008bbe07000014804608007ed02a91882fc0801625004160804024c8a00024,
  0xc455403320880fab00002080486e5ff00090595db0001c1407180002080073743a02c800a08032b30016e08024080245f0035e8811057b708002808191e1002028804408605fb0000a08160080098f0046e08038043e50000601f1ec006c110944002e568110009808000e5b3524080b208008592e425c803c261924000c0803aa50005dc824e0803847004ab082e2098144022608006d3058320809221b6240010080026b08002d7024e6500320800259448bf8802a0bfa5dd000004800a3460b0003203380c004c0800c610263c4801e08007370020e8800c23c1c0015c2b5dc80084ad2c80009003b7600032088f78b00007480102000005080005965a75d0026072670007805896000640a6c0801e2060964017402be8c003a0b7f48008a06027c002468df5400066af3b0003624d3a400d208000611c01408024,
  0x8079cd00ac6080540812e9f0001888018b9ace80042080862f00029c8024080a793000214800636b9b000580800bdd0054c080d40609c8001c08003298c32e080140800463004e08801e080330700bf8c800a366378006e080485500ce9c804201d3480004180000b763500802a080cee70001a48126226c200036080015112eb8c800e086ff610000f8803c090a28d000020804e0805e2b0021d48048080047fbc40dc801e0800133023ea88010082332d000948801a0807a9f000bec8012082cfcf000580803005eba0025008012792e638080b608007c301126c82885435cc00d00800bf501773c800e34d1c80028080030596ee0880500dd93800060271b4001c080337f064bfc804a0800a67042f80821a08011390a36ec800e26f9500028080137b000ea0802c0fab580112081ff1b000edc80120803a030012c0817478dd580038a9a8e8004608044db00048c800e08d6ab3000040808a08001cf08002f502bc650154,
  0x802cb7001810800a080833f00119480b608001070117508010264cf00056130ffc003a0800035263670801e080076167ef24801e08016930277c8803009a3f8007808001f752cb78805405706000181c8510002a5653ec00663359d000240d31b800d202b164078202d6e001600801d1b0106e080b6032c5c00241e15a400520804e85000b5880200fff6800100800137018858802a2398d40002027f50001c0803581087318800c080003b08000b3077a0100302404e0001203bc7c002602cb10000608198950001e480b4080069d20b2948010080403f000474805c08011d1003b448006080635f0027e88034391e3000080805c4b0003a080520800c5f0231cc80800801a8700388480d6080bd350041d080966cea54031e02d61804ce0801b730d587c8036039060008002fce00052080e40b001cbc803208170410005a8800a0551ac0032,
  0x1f6c0004e75971c006c02cfec000c080786d0071e4800a426a200020090067f000020807238fc9c00ac084bbab00003c80144f202c01840800a930058a480900c0e1c022419e70400c091b47c000a08e278005010766800be0804bb501eb34802a081a7010000a8804a0815eef0002ec8040080efe9000c3c807e090860b000048804834cb780002080033d00a21480120aeec000040826ca1000108800e0800b5702c3cc8078a38944005e1fbb10023008012b300fe3083cc0800347234c2883c008814ab00003880102130180002083983900005c804c6d72a4000208005933b9278801c080010f034680800c08012d11c64e8802a3cdaf400420a9e90002a687dec00440801aff000d548024081098b000a9480280805a2f00108c80720807381001788804a08095cf00961c800a0d0a10001208001b100981c801860bb2c001a0800fa30cc448803c,
  0x5792a4006c3ac1d406c06364c400489d124c00280aadcc00060b06e8000e01da04002809d08c001a0800e1700c898807c080ebab00021080140801dc5001078800608272570003a480060800c2f004490806a08000830be3d480200801a6b05a1ac8010080037700c9e4807e08021af025aa0800e129514000a2b41f0005a01cbfc003208039bb008678802e0abb7c004209d3c8001e0800c9d009bdc800c6093540048021b1c0126080289f000888806646fbcc005a08005090061f88030083bccb000678800c080003b06a3b08020081898b00101080640802113024c18806c08007eb0b80b082ac080201b044898824c2cafc0036e04d6d4002a6fca10001608000df1907dc80d2121a4000440231c8001201a504004608006df4928e880180805a9d004938802c22d900000a43931400140800dc9001bf480340c8514000e,
  0x802615007ba482a029c62c003608b6b8001e080215f0ac714801008000c101a4548012080008b080040f02a5890056083339b0003bc8034080296500e9ac81860800b2d00b478802a0313d4000c0800097028b0c8068080018500f9348018b3820400ba02111800400818181000378800c0800773030d50805a08018ad00c624803c08607270000848042c6ad40001e0801ee3022e8480080829cc002408170ef000374801cb6796c00449e5ad400ca0800b9b001cc8801409f57270000108060613c7000d6136284049408008dd00605c819837040c01920836107000058807c0ddcd0007a0802c8700292c80040809cd90001d4800635a8b8000c0b6d9000140d83b8002e0817aeb000714805030c01c00460800017aaee008014082b67b000148804c0cf9c000060c1fd40066080015d00bda8808c080199702c530801cb6f7d800620801b3710324c80d6080008309e028803e,
  0x19e6000080801c09000e5080de3663d40018096ddc003a069930000208056390134a4802408000bf515b94800408196e100024c80128173980032111cec0046080085d11c028808463f0000206080081506770c800605193800040335a0001a0873b8300005c8016080017b054d80808a080ae2b0003cc803e150950004808016e10036e08030080156b009100816863eed0003402b1580066080118d00dcd480e04142ec03fc080597500101c80ca81e9d0006217f5cc007c43f734002a080055d2c32e08032080aef500121c8004080454901de14802a0475e0001208005d10049448048080045d1f05cc8014080204d0020e480480801c4f1c41f4800a219960002a0800c6d00a89c803205c10800280802cb30075d8801a08857c002212cae00060080033b04b1e0800208116dd00230c802e08002e3187d40805a5c091c016a08003b30eb1688282,
  0x80afd50006fc8162080094f013278808c080536300142081141b76180022080094d00546c807808010871af40c801e0845af90002288032080188f0015d4840608f6e80134486f70012a172524000e08009054e2bc0800a33a47c000608069e50020a08006029cc400620800c73002330803c0a12cdb000008800a792b94006605017801460801e710b75d48040080015d042ffc8006080545302fee0803008022390ed18080a208004eb04c11c80502083ac000c054e54008a080179b00e47080281528e0002a34e4d40032644ba8006c100003d09e75080d6b69364008021ff7c0006265928006a02e71c02608b23ac02320298200030080034700558082ee0801a7b0019ec801208ef8000981fda70006c05a398001e08005c9010fcc80520811f6f001398809c08040670007e0803808029050034108006b3beec0054025c04002e,
  0x81afa70000fc801a080c24d0001b8802a0971cc00ac08007790511a4809e1880b000a2080092b983c9c803008006a101718c807608009fd003c00800c1c70b80042081c45100023480c8080013d08001f7013835007206e030012408005b30074e884e6080337300138c80c0082a8db00083480120812ab7003438800c08014990565e0802c141578003a418fbc004e080af570003488062098c15700001c80220800e9b0840f08014080f485006058814a0813ceb0000d48006080302900207880600800b5d331718800a0813dcf0000e4805002d43c00180805fcf00025480283b975400780813369000144800208890002820558f4004203038803120231ec01f20802b7b0311b08034080007f4ab36880180801e250019088024080017b0380108018100002b080006105d121402a080341b03afd4803c0800e7d00119480860b4728700000880400800985014b9880200819927000208800401fec00068080022300a0308036080675b00741480c4,
  0x4dd0900038080018516d44080065a832c0028080029508006b900560500120801159169ec08006125cc40014080009d080010f7f74f5003c5a95e400180fc93400700d07dc000282c900003008007e14d602080580800529002af0807a0804ab1000e9c803c082388b0005b4801e34596800220edd74008a4fa6d00062484d2400360815401000c408004080011508004bd00f88900240bd4b0001a6c20b400a008001bb048ef48080c4b584003602191000b205a3fc001e0e547000140ca91800400800101039f4882360803a63003bec8694b0655c001e0954f31000018802c0803f670025a0802208004cd00354c80380805dad002bf4801677de40000c02bf680002101fec006c080037312607c801e080080535c990802408193b50006f880a08b126800b41058a0002001a86000280800ed5009e70801e08005d13d42bc803071a2f40024,
  0x5ee5c000408024850e6c7c80500a3cc400044af4cc002a0800dff00b0b880661742dc008a08003f10047b8800e080c371003a24800608000b302657080780800287abb300801e0800377548c748022080016f01188080081d995001fc0341e802a00800a7b00d99880c008037a90008b8804a080022304b6c4805420eccc006c08087710003ac804e04b5f800180807781006758804608039e5019674804809e37f900000c801e025680006e41f234004e080202d000f6880e8080163930fd9882cc0800065043ee0801208010c1003f4c8040080057700318c804210a7180050085c1800600e1e780088080068511c718802c0b00f00004081bc730001088036526b0c00500807591001f64806c1b98ec005a08065b90005f08052081de4b0005948066080003d1c2a20800809576990000108046080290500572480ec08003cb00860c823a590d8805b60497640002ad6798004c,
  0xe10fc00020b174000f608004553facb4809a080040708d960803608ac0430000cc803602344800025ed36c006008014bd00cb84805a080181d0009b08078dabf60003c080074511f968801c02ae70020a0801ab90008ac800c0808ac700fe6483e008c0c3500001c801e080006d03a89880d2050c2c001211c1400016a2405c0080085792f0003148024089282d000034800a0800f530423a8800c40aa600014080961f00101880d25cb0fc003c08007790fdb7480129148e8005208006ad006c84802657ada8001608015050031ec80a472170c001833dbbc00d20830d5700010081c609c36c001e0c15780024080062b2e08f081264411bc012248772001ec200000b189d48813c080001f0800151143bb100e408004eb0030a880320652e40048080958f00283c800408017a500219c8038966694003a081cf370001388020080a7150003e88094080ede50003008002,
  0x3123c0060086f2fb000054803008006f110f7c480ce08ab98003491bae000aa080071f079fcc80d608039bf005a6080f608000c1227e148086262e080028232d58000808032630018588094893460015c0801349000d38802a080a8a900585c8086081df8100041882ec08ec16b00003081ec18b718001a123374000c080568f0012a4801201a0680034081374b0009c080b40807721005358809c08047a500072080480800a49003ed0800eb9a74c004208000d32241b0802808052bb0005a0801452bf9800185b1f4800300828d65000368800c0bd6d0032459f91801540800161010e60804a081f609000274806a119778001e08003ad0051b4801477bcc4004c5c65bc01a408004190327cc80cc0801981009804805c08001b708992c801e0805e57003cc880123309ac00ba0801d1b016d30802e0de33c002a0932a00014080857b0006388046081a23f000dec80b4,
  0x8003550082ec80360836dcd0006788014080137b05344086100804c21040fe08008080114500c190804801aa80002408085eb0101a880283f3e2800a4080281b07f5e08022080008308000951c1965006e082cd5500098080402d4500003e9401fc008a3c3c100058530ac000540c7d2800143800b000d876f340003a02cb74001a3ea218006c0841ce30001c0800c081485b0020688024080e0b7003b60803401a14800240800281038df08002040bdc0030608e7c00180931ad900001c8006080005908000fb033dd10016080059511699480200e97c4003a0b1f30005a215bec004e080090500a620800e7c66fc024c0801591001edc8046080024b13cc20803e2f243c01a2082aa002000826f330002e08258544e70001208b69f50000148076182820001e0804cfd0269dc807208006bb06c90080382607100016713acc002c0805e310005d48004,
  0x3ad74004605aa6800060800251080045d0087e5000608008dd32550080441eb6180034080004f0374108030215eb000024522ac006c0800bcb0092e4805a0806b230005e0802e08020c3055d048014080dca90007048082057078001a98155c007c9531b4006cafe50401fe08000df08001c1013d290318413da8040e03a0ec00d407b4f400120802a65008780800a02e74c002a08021b3001a288062071dec0010080329f00159c800eb6a748002a023df4001e5d3958002408007090bb940801e0813e010010cc8046082ba810007f8800e0226fc001008000490d5354802c747ab400060542180004034ef000720800e6b02f754809294e8f800180801247002d688046080782b012bac804a05828800249fd4f0000c08018e50b6648800c0800067174500801c080033b050988806ccb9e50003808000b51a1380803c2687a8009a,
  0x80002b1820ac806e080325907f930801e0df18400160801f0f002298800605166c001808103ed0004448056401d200004081d3cf00037880320360d400060a796800c00801253058d7880340800209856a40808cb1eb1805440817b0f0022e0810e08dd657000024805a08bf50006007f9b0001e08005f300bed48002273670001e3cd6c4008a0802b4b000e00800614437c001c38a60c006e173020001c08003fd080c2880023e2fe4002a068db0003ccbbd68007e072a4c00300824445000d2480400980f400920568b800364ef154004c2128a4002a114180006610b4ec02060800377087ed8848c0c99d0020e049c8c00447e0b8c00221e9e58002a080a2a900852c8014080210d008224804208025f70059d88028080098f0106f8803c1753e0005a08f107300003c802a096558001a,
  0x81fc870000c0800e1578bc000607e93800c699fa3c004e0c7510000c374fa800100f0e58000652cf5c000e2dc7d0003c058f880106222f540200080021d0dd5dc80d01b78e401d008049e7000e848040080008b06144c800208001cf39f2d8803cc62d70005276e234008080c564012408003a9257a3c835c588b54002e0800503003090800c0808333000258801e0824ed5000ec480800bbebc001e0817c0002a034c9c0022a886e8003c036b70002c71c0d800ac0800043b9dc008008080165502bab08064027f7800f658d37c00088136dc008e08603e30000308026d2fcd400580800409011ae480180805107000ef480b008002bd01fa2c80828c7a8002d8080016f068f90803c0b14b0d00000880fc080298f0c242082a61441fc00dc07caf40018080161b200c6480d2038898001e,
  0x8000650457b0802a01a25c00206fad1400e8077e740032080098f17ce188082050b74014a080d5c7003f9083240861d110001c8802c081bad3000c70828c082b64b0006a8808608721f70000c4801008023f304d15480740952407000014807c08001c10089ac803208297170004b88072080c12b000a9c800408276f70000e4804e0800151080018d03c00100023a657c00460e5c50007404f14800c008004eb04d0a8806c209750002a080026900fadc800a080065b6e9628800c08004e10045f0801e080149f0010748530080051b00f17c807006d97400080b712400221cb2a0002605401c002e0807c73002298800c0801c551c7be08048d6d6d000480fde0003d89268b0002c1127380076080281b03db6c802c080014b03269c801801e16400280801ca3055a94803c05c16c0002021db8000ca60160000a08011d1002e44803803fe8c00224a6718000c,
  0x800a81006fb880ac2dfa80001e08064490003e480240800b2306054c8018020d2400141700ec008e80b45800680800d7909a4788060080007f08004b101e309019e079ed404c8080c1e70003dc81c2081d9cb0000e8802e3c13d4001808005f30271d4803c01c80c0042080009d08004c10208210066078bf4000e080332f047d08804608096ef0001d4801e4a98b00032132b0c00e4085aad900004c800a10b9f0004408ddccb000028800a068484008c032014000408ba835000024805a3015c000240810d81000438801404835000dc023028000e371354001201f1d8000a080c86b00035480246ddbec00060a2870000807eee000300800871164180801c08002ab056bc88036080055d004eb480d20804c01001548800c080028d7c16a08008050c50005a0850b9100004c801009ebe5d00000c8036084c565000030801208ffac003008006bb8c3664801e,
  0x4aec14004801b3fc001208002dd0674d0801e0800b2d02c13c80720800fd3466e308030080b0cf000630801e08019ab054834803e04f2f8004c02ac6000120d1f7c001e589c80000c0829cff00007880540800a995e05c0806e10c274006c02ec54002e080008308001f72497510006080103f013c7480121180800014080021d007ef8802e08763e7000024807a09e31804da0800295048bcc804c080259f01f79480060725700042080260b0007bc804a0422c8000a1e072c00ea02a570006e0800c9d00613c804cb18904006c080064947022c81d61d6f68007e38eff4002ea24f20005408126ef0018488060818c580006080139f00e484802a0ace78000c72348000600809b35008340803c0804831023208804408001af2b5a40801808006652bbc508058080002f080015b265f21004e080006108007cf03cabd0006094f38002c08001850c5920801ebfabfc0066,
  0x8000e9b06f30803008010250038b0809601a534009a08003c701bcf08056080035f08371c842a08059e3003d5080560207c4001c0801271025bcc805c18606400220800cb3291db0805a18398400141cf7240024080348b00832c806608012b5076f008046063534005008018e5001ab4817a08001e71280e0809408e516b000018805c08000132c290080180b4830003a5d8724003e0801c4b06a52080784e5e900064080021d08006470083e900060ef664002608031430058308088080108701584080440800191080022d029679006408cddf50000308030080adff00a050800c0801475063d68801e023b8c003214efa800660806e29006bec80be089befd00003080324c823c023a080303b057368846e120cc400de08005170b6da0804e0801a7d003fbc805208001d3070260806e0801aa7076f8480340afc14006e10db40005802b110002a0802ff9001164801e080009d0ea000801e1662240030,
  0x26004006003e40c0006080094f032670801e0801147006f84802620798801c00800c61049bd8815e02894c00160800b5d07b1808330080035b012360823640b3bc0006136168009a080b93b007a4c80120e67f0005017a190009408007c30128b8803608c634001a8b8878000c080787900e4d08060080cf79000a9080100aea5000f818700000100886705000120802a080085d0923c480bc04129c006a0802d0705bec0800e0ecf6c002e080010d056268803c6ff570000e080015d080017b0f127d012604c04801fec333bc001c080222105e8e48072082b303000150815c65a46801b60800c7300407480320b97f800ae0809a61004384815a08010f30017e8804e0802359000dbc802008091610001cc8076080667d0006f080f2070904004008017e90017f480fe080694300e090801008016db0010b08056095164002803519c00182627f4001a,
  0x803d91001fe4801e10daf800300802965005348803c080062f004e2081900f99c0000201b2b40064080038f0a8f6c86ce0800cc7005b58801c0816f1f001560806c81346800080370d800f0258ff80024080094d01e4308046080790100addc80da03ac30000a062cf400120251e8002c0807e710014c0802e080009762a5ac800808000c101666c800650fcd8005412b020009a29eb0c0014084b5e90002d4801608025cf0066d8801408002e3126350805808001c903e640801eb77524009241cd2000460801d71023b7480480e1c6c033808005770620e483a0c218f4001a01a9e00028080035f028110802aac42d40054080935500020480780800c8902553c8008089a5e900007480f60802a01008af8802e04866c0086204d40004296e98c002e080448f03c5a0802a578ebc00a24e5388000e08cf8400a208048f70185388016,
  0x1beb0004c502f68006008006d3626bc8800c080003d1512008078080040706cd50802a08004c70f76a480180b418c006008030ef007464811676c660059801a970006001ce3000a892ad20000e08009490139548010c674f4002a0834f0000808008e90ac0c08054080017501932880761c4e2c003c1330bc001808023c50006b4803c051354005612f7a000c6080cd670009bc800a42354000141137e80024080335f00047080040c7608003608016b5046584804408001cf2d7774804e0800b230545c8813c08001af035dc083240818f950009a884080800cb965c868804808006ad00b058800208008bf07aa8c809c182c8400161d2d70004232fb14010e0f21300048080be5b0003c080080807f870078708042205984005a0805077000608804e080074b013ec480060800ab505c410801601ae8c00620c1ee0000c08000e9091c58802a,
  0x800ed50127f4801004740c0060033c0c000ca4af84001abcdef80034080e1cb0003c0811a0800b29002b748062c17e880016080305900108c85ee0f5640000208077ad0009bc800a080138b011a48802008019cf088138805e0800371b94cfc800e0e60900012080102500759480ac59d444001a08b92db0000208046085d91d0002c480180e90040030080002f0ea114802a08825a700003080381422800136100006d1bde0c803e080223100075880a89655b800101748b8001a0800b89b53a7480540806bff0037248076080db5500042080e610541c00782d217402048815fc044408001a308b9848034052104005a06a5d8001e080bd4f007434800605f4f0000c0805a1f00877880186a582800080810e070002d8803408001c9475830804e08007db0578f480080800277005e4c80a00800d0f4b9984802c0801c3d00598480223568c8001a0802a73001e748162,
  0xa074400be082d70002c41d03800720803ca7000a0c80280b178c001e0802aeb020bf8803e3882040016522c00002408006c50164288006081883b000264801471902400300811dad000ae480162a0bb8007e08054b300092480200ceeac005a0a1df5d00000880ac08520510003308008080014b0178a08114839e480228081d1590003988034081bd310000c08578058090000c0ae77800300810f1b0026d8800a08020c506531c80660a2f78000e16b11c004c080529d01b57c80060959e8003612b244005421831c006e080183700dcb8800408151bd0000c0803e57cc8c003a080011500d9b0807e054ce4006e0243b8004011b248008c083420001c0bdee800080804ffd028a08802806202802f05d76b8001c080158f000f308036080410b050b5c801408002dd475394800a0c4728000808027b30156588012,
  0x8072a300048c806e0221180102097a091000014805e0804b130023e880a408006b9066880800404186800920800061080008b08f6b50036080caed001f5880648fbf2000b015d6c0006a080224f00c5dc84b80ed7f4000c080011502b874802e0801c99008958804a080032b080046300f3ed0046be19e800300272e80024080cf6d000240801e080215b013af4805a0800d85574350800e30bef4008a08004a301d920802805f910000c08002c5080064d006d6904580819dff000aa8802408033ad0058c0803c2b0e080078080033700647880180b2dcc1000008807808005fb023188800a0803d1b002064800e080023b008468804808016af000a28800411dab0001838d0c0017c1691d80072083130100014c805805e86c00f20b52d0011a0cad9c00041c0794007207d010004292c544001e0226b0004224ccfc0468080364f00051c827e08005d10125208022610d1c0038,
  0x8000ef035ea4803e08025270024b88028080ac57008fe8805c04067000705ddf50002c0811a790031a880360e2bd400100800ef901b9fc802c0e080c002a0edca000e20842f2500003c81e80a85440046146dc000c2080250704918c802a2d41a800120800ae50027ac800605bf2800240808fd5004d90802407479800523b78f4001e0324a8009c081240900015080fc1d5d5800a40b6e10012a080376100357c819a0818e7d0005d88010080d06900364880f608031c301f26c80f0080074f0fa20c80380802197013eac81ae08010a300735080aa0801f75000fdc812a0801ff3004ba8808408028f7026ca080264bf34c000c0802969028474808a04a04800240803d190003e080b831f6b0005a08002a104a2bc810a08023dd006fe8800608008bd0bc00c8022041b08009008003fd00a008807a2e313c003401edec005603f850005acb314c016c,
  0x1d59400120800ce5068c20801c0800b990075a880080814a95000518805e08f2d4005a0856aa3000108803e0819d5900037c80b4080c8b700997c80e2080027702634082120810efb003494809601cb1000780800565c717808028193c50002a0800dc9012474804201fde8005608031270292f480d608001cf11a900806e0805db9014a2c801e0800283080037702f5e90034081c433000780800e9d96cc00a8086b240250089d7b100009c81704ec0ac009401f2840008080e197000c2c8004297fe4009c142e0c000e0815ba100080080a0080009706f840800647aef400500809f53006d6c804808001330c2ca48082080001708003130e80810096036dbc036e39cae8003c0800241021400806408029830897a880560801945135b5c800a08017410a945880384544f8000c08037750004708028065fa00062082c5090003ac82ec42242401e6082badb0001988030080075509703880320a5b8c0010,
  0x81b03b000fcc800201a5f0009a0800955965f348096177f30000e080384b00691c814208099af000930801a01c28c00400890f4001208059f50057d881ac20c7e000b87d8f500026080130702801c808e080166d0b6a18808c07a47001140800aab040768801c100000d080003b7492510344084db190003c8805a0b5fc4001e080010d00e7e8804208000c5035e6c80287d9664005c7267f4001c2c0e5c004e08000e925ace880720aba75300000c8042080050b73af10803e080645d00986c80160803ea100a1888186086f2ad00008483360808159001170800608cfa0100003c803e0feb480078074d580016080550d02ee9c80620237b80012cb490400040984fc0026b875300012863224000429bca400140800ec31de93480120801229057c2880e2080080f11f4248354032f64013a0db4780004aeb250001837d040003282cb14000c,
  0x52fbcc00123f99d8001e43224c004208000c108002ab0184c9008c08006c53a85808118024150009c7236a8001808008ef004a28801e080230901860c8048052134003e0801979006020818c08021b5093188802a0800ffb00b84c81fc097ee400e608014b1001370820a08041ef003a8481ae0800025080028115f901401e0809a9d00380480020820333000c40804808068870004f0800a1de70400120ff048000808053e9000398803a288144001a085f44100004080040804783003bb8801a07b07c004c08003c70fba54801e08061870019508012100003b90096c80c00802a13000e4c8078082914d0001a4809e080a0c900aea085c80664b000020782bc005e0800fb30019b080447adcb800163d6a64004e0801f99041ac080026b500c001c09b04c003c0801e25000804802a080061f0376088014080115f1099d08078418fa0010c080007108002e306802900320800cb90304f480601161f401a8,
  0x46da8015008001e71540e8807008039fb003c78819803934806ba0808dcb000dd4800e1bc1880054b9da60002e6d0794000e0800065080015b0bdd790072d4e564003c0ea3dc000ad46f2800064b1ecc002c70345c00120800af1006590800a0e61cc0062088328001802c4380010080028d2a5778802403a8c00072034074002008254170003ac802a59460800840804bad023e408042080031d00e95c803c07d6cc005408010c9009424805e0b11e001761882fc0016080008909ae1880260800d4f25c58c808809c09c0032080fe410031e880540802501001a2080fc0802881001498811413b640044a36f97c013c080199922aeec804e0819b670000a8801e5a246c00020b229800180809ebf003058806008004d509a828801c080083f0a7f7080060800fbb0635dc807208008c30e3ac08008080b70d000230802a08025b10180ac8070,
  0x8915ad00001c81022a5d500018047b40001e081574900010c804006315c00240800df34a05bc80601e9c54001e0dc8c000440685180006080127d0a4a8c8010080019928044c801205c658001e02052c005a795558000674d03c003c0ecb2c000608199f90008e8806252f99400040802f830004a4801ecab7e0003e14b214000a0804ecd001f50802418850803541b372004ee080065b09948480180cb13850000048010080033500cf84800e1071280036080a943005114801e08006fb0127708006080bb2d00188c805e080011b080024b060eb9002a0803d6f000d7480a835f3c40006080134f019128802a93aa940012081e4db000300805a085286b00032480b008000ef08001df01df0d0090080469d000bec8006080044f208ac0801c0a4898001a01eacc000608009f510f9a880126a126c002e08006470c3558802c06f8300070029d300044,
  0x802f05066c54800808013910031c480840800a99001904813c0802be7082d1c807e08007f7019830800608051d30078b480360804f490101b880060803fad00102c801e0801181006450803ec93b540030080011b08002ab06683d00402ba664000e0807991000f088016ad07b4003294c208001c01ddf000b00893121000070807e080026b0557bc8208900dbc02a89a306c0192080045d070cd0829e080ffef00032480b408024f500093c80020801df5004838800a08001af032acc800e147f28001e08003df0b342c8004080015d02ddec80c8083aae100004c80340296c400180804bb3002484800c08000e303710480181c31340078329d9c002c082b9a500083c803c570fc4000a0e505000061d424c004a08003cb5441f0801e2e806400240d4b94006a03e5f8002a080048b00782480da0801db7000af082f808000c70f6cc0816a080258d0a018483b4080253d00a0b4803a08000c1236c10800e,
  0x8018550618a0800a08001330f3f0c804a483308006ac22fa400d2080013720f1c0803e0f6ac4008808004a30d581c80500800d7944239480ac8c652c0108098918b00000c80689d750c011e0802e33010ce080140314f800540800aab74fe308054031a7800420e5e0400040824b6f0000e4805608013f900809084b60525d4021c45ea74003a080524b02218880081db0280034222c6000060800125074b14808c080109100d9248006080125f001df08006ca71640004080075700318c8006080010156c250808a080184301fb5480a2343a2800e40801d690878108036080810500525c81162e40c8009a01f32c0006082965f000078802c1180400060357a0000340802b2700814881281bb60805fa08003b390ba7c8004089c81b000024802008024d903c81480040264b4000e089c18002a055bd4001c0a65fc000c08001a50168cc80e4,
  0x828ec70000f880540808eff0002b0800c08005ad69d9a8801e42dc54002a080298f000fb8801608004eb092dfc80ae080135d050f4080200800c1100c80082620800a3139a22480200803d1b000afc806408000a701ee1c800606ffd80092082e37f0000bc8064080f8d700345c82c0146d5c02e80a8e5c00600ae85c005e08003cb2b4130800cb668980006080026b13ffec80b64565600012ac98c4001ca6d85c002008000fb0800683010bbd001c5a7d7c00725bb7080006080006d1c347c803632559000f20782ec00ae08002690105508246066814001e1af5b8001c080091d6dcb90810808002810128a0803c02c7d8004808001af03c7c880d8080003b0614b8808c08001751650d084180800edb1651e0807e0801393000f0c80060802c17001e78802a6e298c003865b744004208347210005908040a2249000060801127003d8c80540807e550002ac80200783d4001e,
  0x1e66c006c0d18a4000c0975840030315ad400aa1f5af00052080a37b0062f4801e6578d000a8080ee7300060082240800011130d08800c5eb0e00208236190004808000611e270080248448d8000e081b11f0000948054080023913f28c806a081452b0008a08072080ce7d000fe4807e08053b901104080080804a450005b081000801051003ff0800e01a52400280800755157af48032171260000a080cd150028a4804408116ab0001548022080c70d00198080920a13d730000148052294cd801380260b80056080020908002a504a895002a08007e101b608807e03623c00401a00ac00022bf0d80012117274000a459a50002a080011908005cb00fbc5000e026320008210e23400a44d185c003c08116590001248046080058100c8108308080801d00184082500571200210072c000014590f98002208241e1000d14800208090e9009250803c,
  0x8008f90468bc8034081619b0000b4804808007c3088104808008040f70065cc805a08001f7025d78805a10fc8401920801b050fd6c0803a08004270876cc806e0643700084080ada10002188016080021dbcfbbc8050080de830007648004080109d0731c48090080cf7900575480020800265024fd08022080615b00026480383e89cc004e9573a0003415625800ba021e9400124b91200054080357d055ff8802608001910911ccc378080014b03d17484204c678c00400933fdb00002480201a4a3c00404e59dc00123b36b800b617c044002e83a630001e2fdb7c00300c195c00061ec318002408005c903f660800802af10000a08000c142c384804803125400501b4c84003a077e08012e339b2c006c037b1c01860801cb50113088016080136703be5c80620801445064ee880400800d13824fe8818e08cda9f000014801c0801327000c0c8060,
  0x8191b9001618801c08000251bfe4080020c117f90000048094080035f2a1d7c801208531ad0001508038cbff8000120806011000a8480289e592c002a1d2ff800388e45180058080080f028e78805a0800469145224807208009d931e00082dc3b0748001ad3840c001e082e73f0001b88054080169f00c07080060818ba10009ec80400800a7b332544808c0814d310004e4800608011d71b1e80801208015050012ec800ac6d278010a42dd8c00f60812fd70033b880c0d45028000a08003d10171fc8012352410005a0801b411ca64c802a15b6b8004408001e719f00080ea5ab6d40028b1fad40068080026935e294808e07ca1000a20802ff504e90c803e080078d10195081003122700018080003b080027720e801000808003f10176f083a80801ee300076082088ae4f0001801dd60000609c9cc0018082d6c100087c801a0801795005e308010080049d00381080780800337006de0800e,
  0x81e3d70000d880de4317b4000c080041909f00c812808011ab00158c8034aaebb400140800133aa3bc480660b2ee80006cedb74006a0811b670008588038392a38005a08018df003fac80162827c800c80801b730008a8800a5d3f0c006c14e86c0008080872f00d9dc811a8365a8001c08581930001b0806608024b500be14803c08000e31f019484d62eebc0000c7cae48004e08020fb003e0c804208007610191d88010084f4cb000078801e1b077400260c916000060806ae7012104802208000df135b7080b60bfe3c01ec08000c7d1d344806006fd8400f621ba200018080003d056e308018078d400030019960002208133bd00033c804208000a71ccb188036080059f003e34806e08372dd00017080282e05000042080008b027ccc80120b419800420242c40030080124708e68c801208001c100843080900238b0031e0800101080016f01d365033e,
  0x80018d2635ec800608004cf00afc8806244cf44010607096800c20824965000274801c08015c50047c480da05502801720800053045bdc805c04253c00a6080026508004190152d103124236cc03c6080281307b48080080800d0343c4308036054bbc000c08010f1022ab4802408077e9000f64800c08020290194a48012c59108000a45e5d4000c08007452d7adc8042263328003c0804285000540805a0801c2b037134802008000b303e0e4804e081b22d0000b08034080abfb003e58800e0dd99c001208024bb0049288096537bfc01ce08180670001c081aa01c174001c0b93dc0042032310006203fd6c002409280c0016080048103b26880fc0807f39000900811a0800c31002f0480740c952c00720f95000004080032916ed98808c3508a00042080116300230c849c080037704908c80267fc79800282284980042080012590e88c807802ca54001e,
  0x800b5100389880360502240088080a3c700069c802602ca50002e08059e302049c80060805f470194288006080143300fbf4800e85cfc000f4080061f0074e8800e08d7c4004808120e9000cc481dec20f7000f20803c1f00275c8006118f00004e06b39c004c084101d0004d4804a08009f50202488048082358b0002f8800c083898f000070800a080715d0035f4805a08076b50036a8801a03f914004c1215540018080139d010b8480d40800b8d10cbec80640810693000924801208008f9087af8801474a250007c08017f506601883c60800dff00140480ea0804d6b00097880f808198f5000a788004d5ccc0000ebcc2c4001e0816d7b000638819e080166900d01c817408001a32a958480a8bb471c0042080c83f004030800a084690f00015c806805db540078419a94002435353c002e080040709dd88807e08002ef0a20e4800808013430ecf74802e37f4d00090080399b06c4b08006,
  0xc73314027e0800a7f520cc081740237f8007c08006070028e08036080681100564c800c080103f0041dc800cb347ec0062080020b08002b306338100180813c870001f0808808016390030c08008a8ac90003c086f13d00018880360814059002eac806608091c9001780800a0857cc500009c8038080098900206c8022243e88003825f23805ca03ee64000a080004f080007f336f61000605d99c0006607ba80024080049d48a440800c034188000c080061705e950801e08009e31a0a0c8024080215b00210c801208012710eb248809c082371900027080a40800107043858812c080059f1a7fb0819c0e3aa80002080134900110c80460939a69000018808c277790002a0ba6bdd000004802208019451d9a7880d80801b0500f0a8803808a139b00002880340810c9f0002108024080118143c938801a16919c0004ab4c5c001e169fb0000e08002330333ac8046b49cd8014c08007db0337d0806421bbf80398,
  0x3a204000a75aa1000060800db7022efc806208004e1002d40804011bec0024c080009d0750a880f80800511050cc881081cc53800b40803d0d000ec0817e080cc4100168c803208012bf0079a0802208001af08001cf05450500ea092e6801d608077030083bc80ee0800463005dc08020098b00000c0800f670b2cb88036080071300386c800608075a7005a10805808003590a89c0803e156ebc0004080d1870005ac80b408009a9006bf4801a08d334f00002080be08027ef0008c4804a0801a0300c950806401b6a8001a11b6fc005808497d5000054803e0803853019928803608105f1000c74827c090644007e086063b0001b8804608a748f00003c803c71a87c00541dbd7c020608002415b5fd080100800935080010801e4547ac0024080201b000ef48024083b71f00003c802019018400120800043c9400083be01a97c007e0802c0901f488806e0801a2d003b848036080905300d240803c08001c9b084088106,
  0x21a8400663c080800f00a9788700000881c00800407014c58800c0803ee10138f0805c0661280076080019900ebd4808408010e7414e0480c60800223059b688042a9fc44006eab7dc800220800a810307d4806c12a14c0036080006d0a06b0801a08100a500175c80ac080004708000b5a278cd004415cdcc0040080098f8668bc8026175c900016114ec400263721a800a0080118d002c5883143967f000040806641007cc880e450b080000206eaf400824377a8024e7d6dac000a080105101e648821808220310001b880462b500c0044364bac00ba080023b0800407009131004e08001cd019ea4804c92888400e6cbf2300066080038f02ebbc806c0806a69000e0c8046081e71f0011a080020803109000604800a08bc51500007880840804fbb004bc0803808006cdc49030809a0801b4f0091ec80447781d401180811d67000b7c809008024a103c72c80360800ae70668e8801a,
  0x8199030000fc801a041ad00028080002508003b3097201003202ef9c005424734c004c08036bb01d76c80620827cad000518801c78ee20000e08129d300018480041ae11c00560bcf30001c08018b300937880203fe6a8000424e49000900800d2b0909f08002092df4001e080785900e710803a01d454004ed468e00044020798012608070570056b480ac841c4401520800abd04a53080a8080892700ed8082c80e7330009e132af402f8080644301d9ac806608004c700e658801a08048ef00189480160d081800a47c625000545fefa8002e0809c4d000e348006024cc000480800755001e30807a2af0040010228e040044082578f0005bc804c080fd1900057c80600800c83069ec4802c080250700685c80540802b990a3b7c80106288fc0120080266f000624823cb04d9c005a0801c8d00d6308058349c80003808006530453b081ce,
  0x8005951d448082c6080f5170002bc802a0800295050020804c0807243000558801a24607c007201f6f000cc02d608014808007bb0e7b5882a80800905004da8800a08008dd05b374802a08023ad0025b08050da0bd0004c08012bf002478808619705c000a090fa2f000018802a2b2fcc002c160a14000c4352ec00520809d15009c30813207a2bc010e7da990005c0801669000f28812c05adc0005809bbb0005c08204110005788090070318000a0380c400360ab31800020afc9400040828379000bdc800608003cb0169e0802a0803e0f036da480144214e40024080903b00f8cc80220623e8009c26e92000ae0801fff00081c80a20867c000244eb71800080801345057da8800a01c62c001a08001c1010ca08072d8f62c049208003a908003ad0066e90304080094d047e50805c04e3c8002e06528c00180800fd300234c8024,
  0x80065b084cd88014089bc6f00005080043caab800300800d3f43d6e8801a080555b00083c80a0080026907a3048162080263f06741080080800313431840801207d2cc004808004690058fc8058031b24002a08504c50002588014572920005889991000a40800d0f05424880520800d032ecc2c8260081cc7900013c80340804c6102124c806c080c97d00080485d002baac00181b64d4001a0803bf50058c0808408768d30000f88024234eb0005a03ce5c00040fabe40020c3d4d4003c052a74000a3ebc9800060800a8506e424804403e36c002201dc10014c212a8800580803d910098b880600814813000768803e080059900d7b4801e08020fb063a1080120801b250b365c801608000ef34cb00800e080788300ada4802408043e1008e6c8054156614003a08007c3001c8080c09d4a00001a080069d64841c802a08cdc8009caa6e40000c01e6b80154,
  0x800bfb002768804c080090703471080260802f2709cecc802a0328700082080217300830480da2054f8000637cda4021603b44002080801fe70023d080500807d4d00bb10822008001910452708014080069dd03c58804666f3cc000c08007cf105b7c804e0800427005148802a0216e4001a080008901c8e081260804c9900877c821a233b20001e0801b05032de4801e080085f013458807e05dd8c003875d78400360878f000060801c8104546c80100807b010040ec80cc0800eb100330c8026082715b000080804e260bc400640800035135aec801408008719e5c3c8034086fa3d0000fc80140800f4d49571c8084080092358535c80829b260800e06a9fb803ba085736d00003480dc083879b000054826408449a500009c8056080026b5a476880ac08005fb007fe0806c08005171b5238800808059db004208800a693594007e080068506e0888074bde0c000cc5e05b800764cf7f40012,
  0x8016d9001234803a0ace3000060800607062a3c8024080de3b002f1c808c08003df05f35c80cc0ba1640004082973100090c80b41e7884003608059ed000330808a08023ef0099fc804e080033b069600805a08887fb0000cc80ae08012b9002c708020113f300004080024b0cc8e880665da32c006e0801e2b000a0080ca0806ae100060c805a431b080006080787700032480360fbac000020800a1300265480128fa208008a02fb84001c08004bd02fa24803619a160000c14b488000e080019100ef6c807e473e100010080043f29d330811c0ade78036c080291100af0080dc332a480438081e9730002588012080768b0054b4803203e050000a080548f03549c802a080218500c5588018274c38004e0cf144005602ecd000baac67cc0064a9e324001a1b1c00002a6ff124000a08000a714ce98801e08003350692f4804408002410265fc8036,
  0x57743000d0080048193d05080800800d793062f0800a080148d009c6c809c9a2774011c0d6fb400b4027a7c00227a8a40004e0800cb5032244814408002bd005cac801e0800e9b119fa083080801bef078eb080180800a3904252080828dfdd4002408006533fe3dc803602ec38022208058c7004e84802c0bcf883000004801e08008c30020508028066cc0001408001c100e438803a080079d015294803e06ebd8002825e91801c808034ff0048a8800208106c7002164804e08000e504166880360803f370482bc8078cf6b2c0004641f1c001a08c1fc9000070805889baa0000208003cbad662480c408009f5002ae4806205e810005a0801357000e14806627d2b0000c493e9801fcdb8d000080407200014a080018d00982480180808225007f0c826a0800eef3ab62880a05da72800364388dc00180686f400987dd5fc010c145ac40020,
  0x8006ad958bf480160800599003078807808c0c49000048806801cb58003664659400e806491400f00202440464086224018c339db4008201d6e80164485710001e02303c0016605358001a5368ac00400801a690e11ec802a0802605000ae08054029328000c041be0000802d9d000426224a400420d5f98003a08004079257c4805a0818fad0001208054340e48006008011590135a880a40828d0003c87522800ac0afda000860320bc019c08018d9031c2c802a50da38004408118c700334080a20508cc00e2022158008402ed10032c03c77800600850297000058804c0800bb701b4808042089273d00003c804a5dd1d8001e0806403000274801c08006cd8a21fc806004f41c0054025104007e01ac1000920800e6b0671d481500800e5709e6ec80c0055534001e,
  0x2eac400140cdcc9900000480789ef60c004008023830086f4801a0802b55002b0080040812d9100010880840823a47000210800608007611289648050085b10b0002bc80d008036cd001224807405888c00040800edb16bb948036353bc8001a080625300130c800c0800151038c5c804808008cb0077b4802a0868a95000128801c2d76e0001e41c0c4008402efd40006100010d10ee1082e4080017500b248837808001a3011b8883340803631000bd0803e082cc03000244802808003590b304c803e080267b057d488034080026b00b6408012928314007e0430200018080384b000810801208008050143ac80020800fd306f8a880160804799047dcc802490c414001807d45400560210e8000c0802c93003da0800601ed3c00368cac28003028f898003010f538001e04a53c00340801f750152ac801e088c359000078804e8c8ecc00f601d340009c0802cdb0017e88002,
  0x80097701606c8078080051b01e62c8048081d527000b14801003165c007803176400fe45d4b0003c08006cd692df881d408016eb00307082340801b2501cb98804208007cf0b5b4482a654381800460802e6f019bfc80020823e2700093880188d3c88008208d7f39000024804e08018df0119e880d808006b9030108800c3ada9000180878c830000c0809c081eb2f0009d8802a034854001e080061f201af8800808018850136288004192720003008037f7034c8080440800293006518807602883c00c870fe14009008021dd00806c827609b1bfd000010860008893b7000070800c08015c5094e5880160806e03005124800808010730048bc8004080277701d514c00608006a31f3a88800232492c0064cc9e34002a6ef718000e0e7a9c00ca270fd800260801981016124801608084650003c0801210001bb1de0448018080016799420c803e054cd0006a080023300864c80a2044bf80006,
  0x81110b0013f8801208000e924b034802408016ed0036fc805c01fc8400ae081ee4d000278805e0801021385df4801e0802b27004d40800c08009ad0016f8804408107a10017e080280806a2b000330803ca118b8010a08007eb00a0ac8082080007f69fe4080d85cd0f003f64301940012757500005008008dd9c34a0803c0a64907000008800c08060ad00025080180651e0003c082e039000338800a0837c7f00024c8098080118d002e548310b88d4401081c185c0078051bf40002080094f0044c08018cd3370001808019ab164060803c0805cbf00032880643bf160001e0a81d4001828124400020810d0f000bb081360803517018954806001f734002c08002a500eb24810208088430001a8808e0800097080013903fccd012c0808f69006e34803608363a10001c880068616b4001e07e300002c0801d1b000ce88034050dc000500d02a0000c01c4180048057b68007e,
  0x1a2cc003a049a7000360803e2f038c9480060800755101238804a08337d500012480880800119079554802608215210005a88064080038f0074a0800e45a594000c0801d5d0007f48024080046300544c826208009f73ac6e080140ca3780766086a7bd000054800e3f173000480800119027100800c108908002e72312c001e1e5790003c0801c45008808802c090f80005808060f5001d10800e0310b40028985c8c005a0800a6f0143d0800868492000120873ac004e0800a493a69a0801e080029312be9c801e0218a80004138f6000080804b0700785080720c804401b608018b908d20083480821a790012b080d2080194900c61c80e8080094f003774803801d4ac008e0f61b0000c023508001e022c44001e0804645000660805a0801b73002ab480e60d1aa0001c4e7d28006c506c7000360a28340038770164005e,
  0x8004270bb368800e022d74000c08096fb00ae8c806047d04c0028019adc006e4cc6d8003405f400000873e97000b208021e50039248038080599900056c8030089bee100002c801e06c28000640814507000378805a0f336c00080827f4d000104805a0805c09025e408066048244000c08bf25d00001c801c080253d01a45480020ba92000180807895004a5080060800b65005c54804e23261800de7f9abc0012080008b08232880d008000250b1fa8804a08000bf06cde48036080af75000188802a083dce5000604803008005bf00a6b4800408031a900324c80320800d2b00adf8815a6bff7c02300800e7100c6bc808e1cd1a8006c0801c4b084de080d2080240b00c54c8234082f2a500081c824e01c3a800f60801fe10241f4800c08bde4006c08367990000a48028083a6f30000e480482383a400200801511000ddc801c080003b0562d4800e02f678000a026d3c0008,
  0x50094001808008ad002b44802a0800115c3caf8804e080cae500027c807a080191b002468800a66867c0012081189d002f70802a2800003ad721c8018899c04000805c72c001607b4b00054021eb80098080285101ffb8801e11883400468a4cb00044080f7510001788046c3261c002a0807a690008e8802c089fb53000070801208007cf01562c80f605332000f6085e7a100002c80780800b894b3e5c82d60804b1f00462880a2080480b029fbc80e4080017b08001df0456dd00640801b4f003c3c803608000e303bc58806c4ac1c0000c4e8b3800500800053109628801008000c708001cf118b1901ac23baf0017208011d701184480020800a6f0b5f1880700800851d399f8805008003550059788030d219780034080026b00702080260407540016878d480050085ecd9000058802843db980030093eb80030081836d000228802a027c5400a20800c0b69ace0839602711401b6,
  0x8120df00168080a44c54e800242ac0100018088efdb000040802208006df0026948086080018d0194f080340801021011d18803c080042d0118b080b008c5f000cc080a5df0055a880c40840300008066a000024080cfef007498809608022f70016ac803cc8e324009a43d9a0000c193ea8001e082f8930004ec813a019a180088080202913a088839808000e306c2c883dc081d8e7001560803606120c0014406d3c00100803f7d0004a4800208003010800527008ae9000c155c9000300800d8108773080280401a0005001d600006608012fd06a2f4801008005d5020c34801a1ddaa0004052cda0001e027f0c000c0800ac104eb4c8066080366b00054080c0080017b08001d30540c1000608005c9022074800c080281f0009848002080016f0f26f8810c105780002608016250059248030080025fca168c82ee08fc0e30000388004080059300321084da08155dd002e44807408079b100ec54807c,
  0x208174004008001afba030c806e870f20011e5f672407520800a3d0ef5008082080244d019074807e08000c108001a514850100140208b8001207502c003a080009508000a719e241006c4ecc18003208a43400180800257013f94804e1abfa8001e0ee6c40016331650009e08001c10b3bdc801808018a70028ac800a080810d000750803608036af001e8480141f1264001605b7700018052f200024080d7ad001e7880149d0b70002a371bcc000a10ef480026027d6c003a08aa6dd00004880060804e8501a1fc8032640c7800940dca1000aa089453d00001c819c0edd5c0120080c4cf001b3c81fe4fec180492082e83b0000fc8002037340009042e920000c080c9b5000398806c080035ba2f4f08052080227f012ffc80682db1740022080425b003258802008033b902a968800c04c5a000760800b1b00486c803208021590360b08028,
  0xd7a3bc002202c1c00050080a4ff007d20805a0803a2700077c8040225c0c006608000290c6ea08176080582d00036480fc2a89ec01d4029efc003608002510add98806a058f2c0032081bc77001930802201bdbc0012080060d037398800c080238f0203d080480800943007860801a08000b301e85c817e451290001e215a3c001403317c002e0800397046c50809c0801e0b001698808c080e8070001a0819e0809c9d000b6c8136101208000608000ad02175c800608393bf0001e0800c08028d501471880080800d0f063e48802a08b132f000074804e0811b0d000668803c08000a3035110804655970405d601ba98010ac1523c00161101d800320801b3b110d44803c12ee94003a0800cbb04ee588032200bac0052b4bd00000602baf40056080baf1003e38803609cfac00062ff3b00010080134f043710801e2c6e7400a80800f7f010d648074,
  0x8001fd092bbc801e0218b800269afad4000c08022b701cafc808417d6740034119afc005a27bee00018080538f00c8d0803c0526f8017c08f0800034080094f13c33884c212600c00360800c9116d92880d20804b3100039c803008006071a9d0c8054080c7750004a4801808014cb229ddc80380367e4005e080e639007020800608034d3025b24806205de500064bb6f3800a8080005302f50880a8051b280074595000009c0713180054321da0001e085628b00013480100801bf7000d5c800e0341d8000a075b7c0012b705100008080009591cc6080a2080d8bf00730484ae080570b0003c0800c0800dcd00d21880960823a710000cc80260800445012250801c080a3730031c880181e07c801a65d205c008205371800e6083c6fb000094804608103e10004208042080158f000ce481762229b0007c08003d707be88800e2488fc000c,
  0x8e18b900002c811e0803b5903f7c8806608009f709f7ec8308084c94000603c040006408016550024d8801a0971e400f40886a400248eb87c001e0801bd9136fc8802601d78c002a0674f800463b17bc008c15f4dc000a08001e7080038f035e8103e00801fa5000a40803a178af4004a028658004608053230060fc80260615a0000c080148d0218c8804609ac1c100000c80383f4274001212960800040801d690047a0802a080033d00498c801a080023b48fff88046083b6ed00003c807a0549c8001e0803653028e2c8066576e90015a080032b02018481b00805029001e0c81fa0818a870003b8831274260c008a1df090005a05c434004c08225d90001bc803c080006d03201c802aafda480090211c0800500802831000a588064080ac390037b08014493948007e07b23c005e02bcb000440800a8b02f498808e02c4e40024,
  0x22bf54001e0800b800065aa3a4001a1a37c8005a0801d7d05fc8c8330a4b58c001c080022300c30c801808007b5003f9c807e0814f95000180807420cc38008218e34c002601a2b800b202bb9c010e0801d7b0dea0880660801d2100b01c8024080022d08b92c804208005513890d0801808018eb00c000801e0800a3d9e28b4801e054888000e5cc8dc0006082292d0003a0809008d23d3000040813c08000a7019f3880e008002e7036728800a02ad7400620808963000230803c25929802e2080106903b2dc807201ba7000a808006531255c0814e0800175080038b01b4bd02ba080037316bef0801c447618001208001e70800377008335002008016b5004bdc800a08000354f38008008046f700004295218000c01c350007408001bb080025f02f4b900400849a09000108805a080269b00195c8114067944001e0a6ef000480800083080015104c8c100503afe200046080045d07dd9c8098,
  0x1393f8003206dbbc00360801f39005d3880180802f57001a08800c100010002e0810f030025448108080146b013d4c816e15bf58007a3c839c001e08012b90c687881480800727009d08803e162d24004835719c02764df57000d808192130000a08046080026bba8fc4806e0800ad900ad98811a0804969006a24804204708000340712c8003c2837a00048714630002a13bc84008a08d7e07000018801e080403f007b6c803808039fb00acc480228a76f80006a2614400b0080413b00f7248010856704000c366174005a08004430439208026080058f005ce4808e080025109f19880bc0800f5b1e5c80814e06f42c003808032150009c4801608001bb9a132880306fe98801f4080008910220080de0886cf300007c8048b3ecfc01b608d0c31000068803008000b507da288004080008304eea0800609171c0066080ebb7001a88800808b979d0000288142,
  0x8040bd0218a080028cda7c00180afd740052178428000c11adb000660803d9d000a2c803c13506c0054080253101a73c802a081012d001d108002113f84001c08017d50cc45c8012ce4210005408007c3214758802408246b500012081500801849048c00830808000612587d081a8080011b015d20802c08096a10061e8803608620c0010080035b98db6480ce2bc3a00058a3305001982d1a4000180800167042b10801234866c003008013c3002d3c805c0802629000cdc80100c891c005004d344003c7dbef40018095f0c002e952bf000d2080124700126c80ce724010006a08491f900003c80328f2b68002a080163d254494805a03fe90007693ed9c02060784780282bebcd4014208000970610b080600800b2d002310810e0ae1d400863f792800102cd22800fe3dda1c000a0800d21002d188048,
  0x2d87c001a080033d44978080180f2110001c08016250b2db8815201ab840084080064100b2fc800a080006b651dc8802c08000e901ee00c0720d063400840800161080037103109d0018041954001c080c7cf000b34804e16afd0015608001eb24215482f408002570077ac801aa9cfa800061bbe94004008024d707cfa480aa08001f308005cb00bd5900280405180008080692f0002c8801c08000c70800281025711002016b77000fc0802d49012ff880100800c31030048802637469c002a0805abb00c3c8816208136f100056c807208004a3081670829a58de540072083e1a90001d8800a21b76c000c01db8c00482ff40c000808004ff04987c80a208009590030c880c408004071255808068045a70004c409a58001408001cf0141d0805e0800853014f0480660864de70000d880c60859bc90001d4802a023ec80042080033501064480c80803e570005b481b6c64388006a59271c008a,
  0x8005ab0054fc8320080a3ff00235c8072231c28003676c9b400480800e8f14bb8c821672f590000408001f7171dc8805acd6b24008a0800c5b51c660832008000fb0267a08034020808000c08000f11fc620802c56a0980010100023300ee38801ad9e98c003a3abc000014a9c5c80070035e0801040800115546190801808001cd37d740800aa6da3c01f4221624006c02a4fc01aa03e308000a0800ce501c284802c080188f000b9c824a06361800600800a49004d888012,
]

theorem S0 : RSFrame.seg 52065455000000 52065455998210 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510004114100005515001140101145010514154100544155555140055545501145115555145155145144155545155044145141145151545055051145145545145545545015054154145545141445114545145541055115545145105555145155545155155551155145554155554155555545555514555555455155104541554555555515555555555555155545155515554555555545515155515155554554555115145555555555555555555555154155545555155155555555555555154554545515555555544554545555115505555555555555555555515555544555555554515555145545554555555555555545555555555555555555555555555555555555155555555555555555555555555555515545555555555155555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065454991808 0x0 D0 7722 = true := by decide +kernel

theorem F : RSFrame.finOK 52065455000000 52065456000000 52065455998210 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510004114100005515001140101145010514154100544155555140055545501145115555145155145144155545155044145141145151545055051145145545145545545015054154145545141445114545145541055115545145105555145155545155155551155145554155554155555545555514555555455155104541554555555515555555555555155545155515554555555545515155515155554554555115145555555555555555555555154155545555155155555555555555154554545515555555544554545555115505555555555555555555515555544555555554515555145545554555555555555545555555555555555555555555555555555555155555555555555555555555555555515545555555555155555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065455 * 1000000 ≤ n → n < 52065456 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065455000000 52065454991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065455 <= b) (hhi : b < 52065456) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065455 52065456 RSData.cov b hb hlo hhi
