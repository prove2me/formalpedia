-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065463
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:21.746619+00:00
-- url     : https://prove2.me/submissions/43e5cb6b-8aa2-44ab-95a1-628880d8371f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065463. Every even n in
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
  0x808e250015108006148a44002419e31c006c0800185113bdc80340ddbbc000e0804291022760803008001bb01a6c080167f27140026738fb8002a0af8c4002408464030003d4801e174ad000401a9130006218ce5c00ac0800bc300b814804208000251ade70805a0807d4500e22c804e0800359066f00807e5459f402360802ba9003bd885ca22ddc4000a080207702c490802008037a3002c3080ae08123eb0013b48024080454100c764801808011a7266c3c802e080014b018480801e08013eb36819c80360823ffb0000a8800c5dffc0008c099368006408039ef04aa608026080077352c3f4802e0800241048b8880900ca3380060081e0a900181880241ca6100062080827b000704800a0800265080028102cb69007408003b9009c508010025ad00036080201d0392dc801408140930002ec807c8111340036073bd8009c0c39000020080842300514080cac60aa415da,
  0x80011b0108f880060800b110060048016085da0002a0811e93001314806c078d8c006e07d858002e256ac4002a01ccc800a2c7596c0020080357d0008b480240d1114001e08002a508002bd00dde1001e0f3764003c0806c0500341c80b82702ac01320801d41029ce880320ddb1c00a8036dc4013208003fb003f8080220828def0000e480720aee580050080019112d8f8801e08020b1046fac843e30620000ba37fc6400763313e00066982404004a08e4c000b8a6233000122874540078bcc49c0068324184000428cfa400a426187400123f9b480004d780500018080998500174080420520740096080214f0007b0807408e5580082049df40072080065500a5c0801ab4b2ac00c6080008b49670080be0834b710000e4841408028810021cc80e4080057707344c803008003370068648032,
  0x80015d080041900d54d0030027e0c000a08002f5074b088012080013d02b02c805c7706b4007c08006fb007e9c808005539c0010080194506699c80060811baf0004c880420857dc006c080468d000bdc8146163a80014a08016b500539c81480a41cc035a080d32b0036d8803c1648b000302073900038089b600012080051596c25c803c0800f07200b7c803c6d4b540046080393d000540818801fb10007e06eb540004080026b01671c802c3b27240036ab34d800ca0bb86c01460800827013c1880220810c8700171c80ae080d94f00496880aa0801025000fa4807208f50510000108010080d06f000270801a080092f002e1c804008001e702af5480240fb94c026a0803e1d010500815e3a3b2c000a05d8d00080080038b007b70802a11e034000c080440b0056e480b23fb9a00008081cfbd0005f08016080052700bb5c811408005990b8d34821e08009e30097408054,
  0x8086f5000db48090080612d00cacc80525a5cd0012208022750044d482ca0800f59000f58804c08023f301e3c08072168c9c004e407ac003f0080022d432420803208003b301219c80123c09c8001808003370796e8802e3b8d7c00ae8da7d0005608098290003a48070080be5b00021c803e09e9e8f0000088006080058180d59c808808002d700f9cc800e0800977081110800608018b9031ba4801c08030fb0091448008301c040066033a1000c00813eef002590802808002bd013d4081040815d370007788010815cb80032579784005e1fd3e800560801421123644808a1881b802ca080fb2f00013c82fa028d5000d650e1f401d608002bd006548804c0800061830dc080749a75b8009696e43400768e11c0000c0801de10882488002a24c04002e0288a80018080003ba8841880565128c400100a6bfb100000c80a803270c004808003df00bdb48008,
  0x796bc00360801525141d688008049b58002e8eb51c00ba0800779b09b9881080800337020658802408131950001b080080806cb300a1c0806a081545100054c800c08004437ebdb480120800469049950802008090af0007d080300819db3000f10803c3927f8004608058ab000e1c8006081b54d000900801806a0b000200803d21030a70805408057230094d8835208757c00188b2684002c08003e50353b480600c5eb400be4c668000364ff4940038ae18ec00180805213020c3c802a039ce0000a085cacd00006c800608000a30267008078080008b02b6b080a20affbc01e601b90002c0055b80004c07ed68001416c940000c0829e27000578801e0f6734000a0803af3006b58800e5aeb34001e0800355007000801008003fb777ea0806e08023d5000c948028080013d080051100c865000c13fbe400300800b51025cec800808078e50135bc802a6d71080072,
  0x800cb561b564802a08005652b6a58802608383a7000044804c08001d304dd24802a08033830005a0802a4ddccc006e06d250000a0800137080020901bad5006208000b50494a8805e080b6830034ec80080c8204009402ab340192753e40000205dadc001e0816ef5001300804008001c921df80803c08002d73564d8825a08bfd1d000014838e085ed1500007880500c5828001608001250217a48014ac523c0012038c20004e080033d066e0c800403687c00120a408800b40fa4100044031118001e08016090010dc800c080006d08002870d98dd000c12f0f400520800e7159be788276080082335162480080801f390037cc806c08001df00cbfc800a144510004a62fb3c012a0800fd31b121880da080b3c500b374800c0823a8f0008cc80647aaccc006008015d700a74c803c08007555dc15c801a0222e80166080074b04a2bc835c088fadd00003480ba289ff000643c68b8002a,
  0x1d45a400520801241071628802c0828dff0001108088080010f0d6c20803c08000e3080048b01eb290024695fa0001201a8a40002080006d2b8478802207617c007801c314004eab10680030080046908007090038b90072078144009ea3508800120801e13018a4c80ae08003d701287882760806a690003dc81ea08032590439c880440985fb9000020803a0800c2f329a9c80b40800be113545c808a02451000020800f53004204801808004cd011c0c80061a2ed00052043bb400a80800061080009d07146d01d6081c055000190816c36244800c208028df002b94802208023030019b080246f8c880054080033708c4c080260800581008c3c802811e89c000c03bd0c001a080109104ea78800a3d7c3402a808008e900493c80d2080042506f010813202075c0060271eec000a089dc31000078800202693c011e0801a8000e0801cc90766fc80780802cff0b052482f4080665b004cc4807c,
  0x80085d03108c80182ef5b4007408001f710dffc80464bbb980060083d7ef000048800e8928040024080673700c734802e08000590800115046de90014080008b08000ad075171003a0804327000714800e080eb6f005740818408025f7001d888188073c2801140800071021500808e08697ab00021c802a2b9fb001e808007cfaebb408022080044922d5d4802688c310006a076bcc0006cb4ab0000e9ccb14007c424aac00c624dfb00014080092b037e3881c208198fd00058c81da0977d970000108040044c1000240ea6180006a32b0400900a75c3900000c803807eff400042d9f0c00549dbdd4005a58da78007458e6e000180800167631c10802235d27c00960800137080a008002080faed000164800a07bd9800083d6498017201ba74009c080049d00d794828a230c48001608010510060cc806621f690005008060ad00077082b2,
  0x203f4001a1483b800040f2fa000060814e0d00092480d208019db01d97080f8081badb000100838a0a2bec0010a0bc8400120aa3b8003e08806e1000064801e0313d000403c93f0001808043f9001ec080020805539002f6c80224a18b800620724f40364031074005cbc5bac003408000a308001f30175bd009221e6480034081297f0000c08026585fd400540802e7902823480220800bf53ef8f880540805fe30016e08006160fec000608aa017000018801e0322d4002c75648400de08357a10004888016091d1c002a08118fd000108801a36982c002208000d3080012514e98100ba5a2544036e9fa8b0001828e40000100846600020080030509aba0813e4aee4c0060080543700f37c800412eab400a4a327f4016e080fadf0008f881000803c710006d881a0551c980004023d300054af27c80096,
  0xb14818002c595d50002e0801127006ad480ae080098f002718808402109000c69495fc01c208001cf0240608200080819b001b2080220808699008bbc80182f81ac000c0b1744001a57ce20002a080763f000484803c19b88c0060088092900001c804608000a303f9d8807293ce040020087a1c700010c802801dea4001a080013db1f9e0801e080c1c3008f8480361f8208004e11129c001004850402a85ff90c01bc0816d3f00020c80960819e8b000628801e0800115080011900e5cd0042791de800e208001a50109d4801e24b0e80096081c5790017048012a34d1800600813171000378803c302e800380081c591000080809a0800751bbce9c8056080143b1aea208042080001f08000e315e08d002826fcdc000c03bfdc00020800ceb004a30801c7bd308003c080019976bc00804e0215ac00540815b0b00264c8092080007f103df8803a081352f003e4c8024,
  0x1e65402de0801369002df8801c07197000381f3180000a084923100009c8006080262701c320803608008f900849c80140808eb1003574805404941400fa080062b0114f0821008247150002d080680879e1d000040800a0805747000cb4800808067e5000f2c80c401a39402120804be900047080a628e66c008c11ac5c003c08002e704bafc80360801d1b005a98807006c408008003ecf8001684f2c400180803a5b000a5c804a0800a61004868807e6fe7d400903ddcfc027c08bd14022663aa5800440b1c50001002c0d000360800e212355248008080027708002cf026f0d000408293d10001bc80060c6fc0000e081930f000484802e0801bc51af388808a01f944001a39040000c60803fbf03e12c811a080042520e24082b80802d71000b90806642adcc001c0807cdb001734803602cee0004e08a3ef50000848020086d2a10000348010080102b002f1c804e,
  0x80043f05a4a080180804c0102b5b0802e0800dc901c1dc806605abb800aa080363b02a92c827005375c000608051f50009388016ae3a5c00120801c5506ca98804e08000830aaf3480d408011d700652c801c0fe85c00360e9d300020085b00f000110802e08df33f00003c810208000671cf35082e8947ca0023001da400060080090736a400801008025f90031e0801e08010c902af3c800e08516fb0000f8803c0821cc10002b080ca0800b2d52a814800842a6fc00040806a6700153c803008022b7028cbc822a08a4fa70000d0803c01a048000a01d0ac001e046db801203b7a0800620800a6701eb5480120800713045940802a0801a89001964805a485a58005e36474c001a61eab800acdab3500006081789100068480600805afd01545c8086080069d038948814408001e708001f701913101ea080066507b06c81dc0802ba9013f0c80a6c53778007408031c70299f080ea1a6d34004c,
  0x709e0001206d044003c047514026c090dfc00180d987400100809a9100adc48014751e8c000a08022630436e08096069b6400026d23100054039bf8003a85fddc002008011e70a4104803a3b5f2000a808000472348d0c03208016250a95c480047e894c00180a9ddc002a100045d030660806e080130d0d8004802208000c102c7c0807e09ae0c03a2080560b0016808168082f5e1000870804a022f6c005808064ab005b8c803e0c679000045f551800180847c800080800b1b007b9880b4080184d0053c0801c4f582802a2080401b00112c80420840fa90000408040080006b071640812e15626c00360bbca800420808a41003d6c8058080015176a9f4814c45694401aa817b58016c03000000360816e050009548066d437a80044080bafd0002c080107ee9a000a40804f67026c4880220800139080015b0735cd001a,
  0x33ab0401fe080002f08000d304f329008a1e5f1400226d50f0001a08f854000408013c300117c80080b54240012080107910e8c08028080055d002df080bc0ed688006602c81c00040a9d3400305367fc007808001bb021e64806c0800cbb02079c82523b8b78013e10ce3c01a408001196c12b4810e08001010800175087ee900980800529011678800a0803865015bc4808c0cba7c002e08008c30434408054080083f007428801a0807eb900295480c608013670e4b08800608009eb0016c48028034cbc0060a7880c00180806713000324803801a98c00e4280cfc00dc3656f4000208002510c212880182ed488007801d788015c04bf4000480810b550008f0805a04f25c002e0800049036f60805a05b5540008083ca400220b8c380084081231f000570801a080427300076c80be08002590187e080a808011c50c04b081d0475eb00328,
  0x80004f040fec80444a8a3c018a0800943022338800c7fa46000e6088f71d00011c802e084bee1000348802008024790c476880dc0806343000540807a0d65f40040080826f0003cc80420801085012be880120802ec30253bc800801e7e40030179e6403040801c2b00279c806c295b5400a208006f74240508008029b0000060d727c027c056aa402880cb24e3000004804c080230300203480aed0aec8000cc78c60001208003f50c507c802a080084107a238802603229c01500801b47063c3480420813c910008988004af62f000360a2cfc00480a12d400120802221014670802408002ab0d9d58802604f42400824669380050904948004808025d904d6a8809a036d7402dc0e6b2c00800803f7d01b82c80060813faf001390800a12ae540006048d50008a1f2564023493120c003e077c9800cc0800949368de080ae,
  0x80658d021774807e0dae080032076b74001e082243f0000c8806c0800935014480803403d6f8001408004c700c8f0807606a8b400c00809737000a14800815a18c002e08001eb0582a8803008000b5080058f0169f900120803a630004ec81e208007c346ef70834608003df00c8dc805c034ed400100812b23000e1c80060800f4f119460806e0801c99009adc802411e324003c91abcc00ac08032ad00e49c80980bb90b300000481f8566b9400f46571bc00b60800c112b8b1880403c9ac800140a0630000a0207e4005a0816d71000678801a078fa4000676b6c8005e0560dc00300800e6b735174801e01af100066081c8430001448050080803f0011ec8108080387d000b3c83de07f5380046081fd030002f481aa01aa48006208031f700b35c8024c1973c007081801c001e0800617251430804a17039c00360c0290008808005cf0976e08006,
  0x8029d500a088805808000890250f8802a57740400128aa200003608000ef479754807e249bb800aaa27f24003a03765000200d4cb000b20800c5f00543c814037f2c4015a49f4e80032081112900187c804e17b2f8010c0800f4d0db060801e75c18c00b60acf7800c61cfbec00b815263401be04f9c0006c057598000c0c0df000d2080c221005cbc803c092653500001480040801d87106524803c080374f0004a4805608001f3014f7880641edd400080080003508000df0babc100041febe801b6080036d006b94806607ab80006236b08c00480800b6f01efec806c0802c2f03352c804e0819e0d0005688022080084109255c802a01afa000380d4210011a66d594006019264c00be080285d000840800e081833d0006dc805a0d1c3000ca09c4ec000602175004620800f5304f05c8002022388000a,
  0x8017e90187bc816808000b304fb6c80a823c10c0014761c54004638d330004a080184d004e4480180fca4c00780800ceb050a4c8082099828001e02430c0032af25d8003422a0100026d655a40034080035f080044f005ba5008c03af3400c003c454010e0560c8004e0801c4502c3e4800a04567800a8080cb0300244880b608114710000dc803601baf001320800d21143d7c8198076e3401060802db30096f080980802e19002660824a0801f67000b4c8024081dc5f00183c8018080018508002f5035425001e4bea48003c08097d900066080c849f03000e8080202700078080cc5c5a2800d80800b510c2ad880182e3788001408a5013000020801240141c001c080a2d10007bc802601c298004615807c02ac0800083154374800208049b5001250803011c7b0008408009a906b2b880780809eb30086a881980802b8d0c9cf8824c08001910a0eb08084,
  0x829380002a7224e4001208002dd080043f007d29403c08024af002df080180ee9e00024080356f028a2881e26648d400105c9ae400de04954800180800af3006228801402182000120be60c9000004807809b2f400120820d250007a88054080016746e8c080ba020684002805562c03e665a67002f80823b730009c0810e08002ab3fa5b4802a7af85000680803701044a8080460801115026eec801208012c102f3d080085e7cc0001c08031c7001698805c01eeb0002a0801f990023a481f60c3030000e0801c2d06ad8c805a08018b300f2c08010081b475000f6080060730140014080038f08004eb00d0fd003c080259700105480289707ac00367a6ce8001e81c3cc006e080044504d1a080940800ffb00454880f81248c8014e0d5e640326020620000c08000ad08001b70d59e9003a0471e400a208077f9003ff0801408008db02def8807608ebfc00fc,
  0x76da000800800c0700a1e080ea79135c00460801ead161c40803c03f1f800e408000256afc8080300d25a0001808009894fe5d080364d5a3400a208095390030c080b4080065309346880020801837028fe4804e0804faf00e998800a5a47f40018080029302240480440bb19c0070080980b006eac8024080001d0800071089c4d01f808009e30d80fc801808002cf01b4bc801a080340f0024108028080102153f76080120833fa10000fc80c8080051715436480480cf31c037e080d62d007360805408003973bde78801e12b2e40016080007fb244f080542e88e80060080010d01d778803208062d5000694802808010a30ecb1480080816f4000c0800223026344802e068970006608798070000cc80ec0802a01000fec8048082ba0500017c80b24bf018004a76b4cc015c080d7ad004a24805e08000890800347025f5100a80597c000c6727a7c00022abe90000c0809fa3000188803a5fd9240012,
  0x801c8d004fd880640ad610001203ba3c000c0829b0f00021c8044081fbc0004080119b00234c804ed13148003e0cfa84001608001993a33808014080624b003c38800a0824019000b9480540316ec00980800097a59fc480180d0784002203e868002a01f02c000c0386ac001a08314690001a8804c080045dcb2ec0803008335210004208014080f485003118825608192d3000c6c842c096054024e080224f0288f88034080011501d1f08018377100001214de3400140802fdb03aa6c803401a33400124666c80020448e6800120806b9301be24802e073968002401fce00078112d1000440806449009ef880520e7e4c00380ee8f400780801edd03a96c806608009eb01f05881920800dd3001264822c3068940018547ca4003608012af0063c0801a080002b0b0294818c405e84017403807401020800a6107db188034,
  0x3ca5c00a201b1980014080011b0ecbd0807c08044bf00145880380800c412802f880300800d2d00b1b8803643fe6400300a7b34001e0800053080008305960100a0ac83c0000c2b2dc8007ad204dc0060080365303a55c8102080397900a130814e080d8e90029ac81282c10bc006409320400b4080d721000bc482ee01ff0802e845e92800027f26c400608198cc007c06996c001212e688000c998f1000140a76c05000008801e080011908001bb032705008207d2680012080ae4d004a7c8012019c800098919850001c01de98002c2431c00030049be0001e436744001008023dd03d764807a08008270093d0817408001cd2b0118801608016f70dcd1c803ca7e314003c13a15400544ef9cc003808041f3003e84803cbbbe14001c08059b3004b8480bc09dc2e10000148732825f080264bcb8a00024,
  0x10c2fc000c080012500c54c80304b3ccc0080082dccd00017c801c3b2d94001808022e1034ee480a8080061100675c81b08bbf6c001e081abcf0016508002080008b16301c801808011fb116c2480e80800dc7004f7480360827013000240801808000650800269024ff100360b3274002a06291000320be864300000480360801d21000d0080220ee80c009e042b80002803bb50003e9ce824007e0801b911264b882aa080018d0125ac804808000df080010d0190bd007a08001611c6de0800620dadc00b208002230529b0803808030000180802627010330800a081b343000234800c08358a50002948050080023305909c8072080138701a2a080580802b3302f2508092081bbf900130c852c0816fff0021b48006081a16d0004c880f00ee6c800140802ac50006a0800c08000b55eae4880161988340116081aba9001db080b2080431f00249c803e0802ce30342b0800c08116a1000748801c0801ef7020940802001dc0000e2,
  0x8d674b00002480b4080110500222c800e08001df0877008084152458007c08001c12721008038080046909fd308084182d2801d209b2ccb00000c81f401c024002e08022250008a080060ad034008c021f3401b609ca275000010805e08221ef0005ac804849a93400188aedcc000c49bdbc001e1bfe40006c0801ab11fa448803c08014590428708020d55b10004e0800e5900173c8046080285b00de48800208017bf0cd1cc80040819dff0002dc801403ed1c00223e4cf0000c08155b90010688050c4bc88001e0826623000244814a08004250fb2e8819e080044507a8c48154094aa4300000c80b00800c618ece5c801e0800a67030e0880040800313056700806808013f900e410803408007370ed0a8802a080440b000eac803e08006a3261938800408001019b601080b6493c0c00640827e27000ce4840a080006d080062b035bb900f60825349000334804ea836200048080050b00cad080400832da3000150808a,
  0x80107b0158648024080202700a89c80c60800061080006bc7135900660801b9100171c800e080883d00d9a0800c0803d0d014fc8801c08027a7000930802a080378d02bfd4804802a00c00660801f67004aa08026081e8ff0001c4803408003050800709004cd5009202b9a8040eb7a594019e31a410016808000a7112be080ba079afc005208003c71956188068071558005408132a10000d080a004c71000321b3f4c0046764a60000c0800b2d00aa2880120800cb908966480180de414000c080017b080042d00df75006c080690100126c802408001c9188cf4800608f8df1000030803042abf0000c08001f300a608810a0641cc001c08025970141e481b207b71800c408006ad00ad40805607034c000a080718300ae0083d808017a5002910800c0800595264fa8800c0802149021ea080123964bc00080cc4bd9000004802a0800ae5012ea8803c021160002a0800f6701333c8084221c8c005e08004cd0073388042,
  0x8045610003dc806c08009fd0620d4816808021f100114480b20335280006aee81400180800a1306d92c8006100004303a6208026ab0bfc00120803029001130800a0217140008042afc0066080697101c70080a8080e657000850804607aa8404469e14a800340800dd359a21082880800e710022e0801a3801a400180ff814003a094cc8000c08050b700045080781374c00014086528004608b7c4002045fcd4008808011a502ef2c8032870e38001e08005fb004934808412c16400102738f4013a0d91000016080004f13f1f4802c080052700520c80100808285000cb48056084b419000050800ca66b380046080fff1002f34805c0802ba5000d6c84d408004550222048082027b2801ee46a24c0004080179f0761ac8014080fd850028ac803608ffae7000010803a3d3d1c00501113a4001c6425ac012e1d21a80076,
  0x8001cf080027706e91d0054722c1c000c08003f102457c801e08026dd0b7a9880020800115080028d03ed450046080045d013668801208024dd039e7c80180801ad7113124801a0804111002120800c0801b7f00c248806608009230025f4840e0812173000fe08486080050300aa8c8030080264b00064c800a0801445361c20800c046a28000e204d3c00642384ac004a08004d50d21d0807008001251e3750804424acd8000a08036e300b13c800c08005e7006edc800e0305e0000a0802f270637d480240804c15001be48066111d3800020809d970003c4803627f848004209c7c1b00001c81a2081b6010000c0800c092230b000048806c0c1410005a0801bef00b2748006189f900036769e9c00780809bb700177c8020080314b0014e4801e080655f0218388670363018005ab1faa4001aa402f0002e38a36c004e0804601018138802a08028db0021cc80546ab02400500b57e40018081cb9b001804803c,
  0x8011e7070398800e02f2dc000a08003c71f3f98804e03e544000e0803dbb00752080103780c0000203599c002874b5840030080f99d0015cc80e608002ef009c4080460800d2127d65c8110080d2fb00077c8454079cd402fa2e4478005c088c40004e232cb4004666e628009c1507e0006e0849e7700004480280802a25068634800e218ca8007606afa4000e080028d04249080180800e4b0150a0800448cdc80002d0258400f608002b3122ed8801e08226b700008c803c129904004028e1bc003c399c6c0074118ce4001608003df051558803c0800d8b4914f0800206437c03240802b8d050954866c080303b0005e480066f0580000635dae4004008043cf00224480061f3968001a08220090002bc80ae0843ae10001a88022088e4c3000024800c05544c003c08000350d52dc808a0801fb5005e5080720d9dac000c,
  0x80021d01a480802e0803e33002b74802478093c00181636d4000608008530f7860804408008e908fc98802e0801147369654800e026ea00064080fc950005b88006080f0d30016d48014080c22f002474802208058f10013e0801208259150001a4803c08004c7006b9480180802b310115ec80260804417003308804c0814017001530801a08037a9000de4812a0804aed01c06882220ad22c0504082fd890000548012291a0800f8154868000678d85c003c14452c004c17c9c4000c08002e302b6a4803008025cd064e24800e082bdb1000058800690b10400940556ec0006080149f006d6880242a4950006e080133700206c800c0803a5b000574808a08003f1005cf880460800c5f13590c814c8121ec01ea252990000808002f501838084a408008f9005d0880180863c7100009880e407b34000340801615001b78803c0aa5200066a9161c00140802467007994807808083cb00d9dc809a,
  0xa7860000655493c0042080023b0c84b080480800c310013008078621fd001423033e402c62a9800012c080022d083848803c80b3f00090080001f3cc410c1ba103bb4001e080038b3ded20802a66732c003c08003d70a99148026080013d02dfc88070690e580044147da0024408004430035e8802a0ac049700000c805a08005090032d080084a5c4000221c7f7c00080804261000544802e0439b00006086a0ff000084806c0a6a79900000c80b60b09c00036081e8590019e480160800089080037106619900480803055027bb88012080078d007bfc805c85077400480800d3f1d4d4c84920315e8041a080094900262c802201b09000240801d410ce59880a401aa80000408000b502e398802a736b54001808001df008574801e08035c303edd8800c2bd9a0001e5d2d84002a075a5000080800c730032008046083d93f00003c805acb73c00020,
  0x8214bb0003a08036295e4c002a041960000c11b6780010840c780002151e7c00480801e1708bcac8030079b94002a053c2000760802275001464803207d23001cc057dc80104a53890007c08023c90802f880500810c8d0008788040023ec8003208c758900001c800a08017d5001e60807a1251ec00520e1108006e103144000c41435c0006dabda8000c084515d00049081d8080015b3c114080120cbf64001a08071db007ef880184b9a780058345af804326c011400ae08006a102f1d8836c0801e95006c90800e0274f40004080032908003b300498d00260802383000a00801e080034704fcf48030080243d025f84802a0801e4f00c530800c0804e8b005b48800a080005375a6ec801202ae40000c080205f004cf8811a41ebe400a808522400de1ef1f80026adb7140030080412101cd54803009ff34001e,
  0x1f00b8004008005090261a88012119dcc0032060f20003a3ab90c003e07e2b000d80802db3013a0080b40800f0b02ef48806a28aa2400c6687318003c1365c000f00a806001e8080006d0800191051d11000a0ac0bc006e4fe3e000460803a1f0076d480860dca3800940800d8d4bcba0802601fe8c002808000df390b34808a0807c93000450802a40133400023bf88800ca0804d2f03225c8014080b8390014a4807208002810782988046080071f012d8c80decb8590009e080275f06c44c806008057e5005d4c80640806c8f0020ac837a080f3050016b880220805461030d7480a20828ccf0002d080b603f4dc00241d27e4000a081d8e70000a8836096a518004208225050000cc80660800011080008b1de909005019e9e800a208000b5107dc480b20817f21000c30802607fed4002808017bf0098f480380242540028080203303765c80783fda4c0032,
  0x8026dd0043a0803096dd000030080002f08000470a40610040b6c8e0004a35ca3403220801e2500160880cc08318dd000270802c07d158004205a9a400040802e010010bc80020800595a4756880120800b8d00226480823ed06001a02dcd60015a08207af00056480120928cff000018805a08028210dfc5c8024083e82100009c8284080234500617c8024081a9a7001cc4806002f47c00780208dc0046460500004a0f250c000604132000160804f4902cebc80420800d8500d710805a08113ab00372c8002080078d348c08803a080a9c003c08009d9227fdc81d60805245000620808208006fb002dcc80ea08047bf02fb38817008000950323488106080017505ae94802a08003b90268388056080040f038f2c8016089df7f0000908050080130702461080520808ce90022bc8038092ab1700001480bea134c0001408052c90002f8835408002c508c350800a0811d650000cc804808021f5073cec8006080606b017340808c,
  0x806ac9000ec080c42637480012080e00300096c80b49188c4000e0ac6f0002a0863dc30000f4800a080032b0159d880360800167023e1481ce08018b30023a081520ed91c00de0801c55045ec081ba7638e4002001bd24001c365c4c009e080d2c70021e881300800359062e98802c08039bf0005e080a0023760014002a2e000a2080006112749c8046080003d03f750801e080026904f074803e0b1ae8009489dff0000e1f6354001e9e74580022080588d00048c8018080007fae9f24808a0647d0003e08032090147648226942c18014c099230016c080ca5b005b08800e081b179000434801c080170f066c2480440806d3f00d7e4800a02605800423208bc02ae080004f0d4d2881ce081604b00010c806401c89c0006080015d53959880840800679d8ccf08020368830003c1d0428002a1679b40028081e9670000e4801e0813fbd002688808c,
  0x67194003e080130d347470825046adf000840800d81004ab880122b02fc00240800e5900a29c8050080002b08000a71c013d004c02190c00c208027ef001640804008001eb007d408006726e6400180e064c002005417c005e04999800b4789720005a4836b4002a082016d000ac88012080326b073314805a0800751002c40800edb46ac008a08fc5bd00005080461f83e4002cd6f1d4017808021350007bc8224080336b000a04808208008bd4f9a10816e2000ac002c08eeec003c0627bc004c080963b0003cc80bc02b1a4001058ddcc00383017140040080041933a5fc8074156a040004083245900015c80380801d7d13283c804008048130036cc80d208000ef080041b01e061011c0845a2b0004488190047aa8003008d2e8000801cd98000c0802197000dc0801e08004c1547fcc80820800a8500618080c80a39d0000c9d9198000c,
  0x80356f081578819c0b919000180800cc70124e0802441e7b800902cc508009e080019908001cf0c248d002e036de0000c08022a3034878804a022e64008a037ca00028081bd000622150fc00120802ff9013e8880240801ff3075be0806c03e998019605bbcc001e2978a00002081264900094c80180804681000454803c0a4c0c009653b8b800120803bd7016acc800c0801a2f000cec804c08000490320dc800e08016ed0b7b1881e40d227000383789a004c808004c1011290807808001a500ad6080282141d0004808000c10acbc0800809c307500001080360806e0301153480640bcae4006208174bb002968802208017f500de0c8006043008001e0bb1340104c3a12c003412d44c00261a293000183f6940001c08019cf19e97880380800b6f00159882be0802359078bcc800a0801273016c38803c080001f648b10806c0833e5d0000a88096,
  0x80060d080078b002cb90042089044b00003c802c0800d0102f2cc8306083f8a70003a0823e08039830079ec800608003ad08003d101285902481abf28000a7ffac4002a0800517007c208204080021d00a0c8800e0803aeb03b57c808209a86db000018800e0800a9900296c805e080022308002dd01abe100260803c4f0024f48054080027700e9548004180001f1b978c802c081127f001894801208008f900525880ae1159b40024099e9b900001480401c1acc00124748a0004e11439c04a60836a801d408003cb0265f080180c1360002a080010d3f951480580806371000dec80060803c71002190801e5f1ccc00e608034630589e880a20803d2d0012d48220a8d65c008608150b50004a8807c0820a95001140800c0800fb3015c788014080229d00590080369be174008e08001011af1a88008080119b06da98803408007ed9f330080260804ac5012cbc8034125304004a028a18003c080062f004dc08024046b68014208010910057fc8236,
  0x5047800380801933030a4880c6081785100293c813608002c51601a080a41b86c8006623f32c003a9c4f98006e0800cfb082d4485520801df9089708819e09974df00001c80182b585c006618bc60003c080565f013c5880100802fd1001158802a08005ad002c1c800c05654400062915d000300805551009d50801e08016bd2ba004805408000590800139048bc50084080089b03e8d4801802c79c006e0806b95004b8880c401c7d00062445d9c00280800623027d74800c080524b00063c80e008003130981ec806608087b300d1d8808e039054003085328400c8080017f115c4c82920800e5701e13881ce6a6f44014c08032b70014d4813608001f3008e68809ea2ce8400701eb6640038080039702c05c806a082ee67000198800808017c9006ad8801604203c007408002bd00f26c800a0800151019d70802633f6340084080050913973c8036080085f00adb0804208019b5000d848022,
  0x436cf000460802b6f00b784803c0805d950077c4805408000ef021294800e04d57800de03cd0c0022b46588002c0801d630178f080041434d8001208063e9000834806e024c98002a081c7330000a48010713304007a60d100001c7b6af80024023e800006065c340066080139f00ac988026080019901e58c8406054510000c33bcb800087570d800903cc2a8004608003e500414c801e0800cb500f240804e06ff8400f8080d99f00033481ea019e60006c08f149f000018815809bb02d0000088016080e537005c648038044e94000a0804a8f001068800c9c4a70000616f194002a080033b018150805c080914f0001d8802a0802d4d0006c48076080025762a49880023a2f94001cd1e0a4001a01ff48000c04a6f000583a8f00003678ec640096080005308001c9047bc900e40801c0900096080680381700064,
  0x31503400420809bbd006970802208023630a8bdc8006361740006008006bb3ead80800e1e50d4005e031bd8000c019dd0008a0800137080015104e05500200800d8500343480a808002e30077b4801647634004a408044a1042cd88008080064d026548806c545410000c08002cf022ee8800c437aa0003c0801fa5075688802e44de4c0372080377f028578800803d198003c08000897bc5e08096037094003451ed84000e0544f0002428b7480034034d400002041074000a082f3e30007c880a8207a68002a0801b3b002a9c80140800641081dc4802408006bb00265c80640800bc30032dc802a0802e6f0983588038228388004c040f50015008002dd0078f0800e0803cf7007bf480960a26f8d000008817a080652f00050c800a08001b12de28087b0080055d0d8360800e08006df0049b4802e0d9f08003277306c000a080004308000710982b1001808090430024008038,
  0x803c71002c6c80100800239033f3c804225b9f0000808061910059e0803008041bd00488080a208002510d7a348066081a19700077081964bf654001853d36c00382cc20c00dc55e9fc005008016692c851c819e5468f001800355f00222080007f08001c902ae5d0114315a9c004001f95c000608009e34fcc98801208017e9034e6c801e094d3b5000018806008002f9067d5880500804db10064e881080bdfe80010088108f0000488006040d94007aa22248000a08038c9003024809e08101bd00566880ac0803bd1008280801a61b964006a08074b1000c4880180815f97000198802a7b39b403aa0f84a000281382d00042080157d06009c802c40192c000cafcd1400280801bf7011ea4801403154c004e0fc6280028080242902a6a8803c08003df8bd28080360df61400801219ac01fc08001b7080045501488d0180032b8c00da080002b080021d23edf9002a,
  0x82d5990003e0800c0385b800341f3e600042066b4c00480800ab50051cc800c8a5f4c0006c2a528000c08052bb0213908026632a3401000800b1101077c803001f0d4000c0238ec0006080002b4617c0804a099954d00001c801c3f2cf4006e08004a901a7688028080022308ff2880120803e4101f11c805003ce9c00b808045490144cc804e08001a3012828800caed0e0006008009f7193f20801e0801529085854802a080013da2e1908026083ea0500008c8064876b1c000c123264001e084415f00004880aab82c7c010695bd88000608000c7106e54803e024940015008005d501436081f6080648d003b4c80fc02424c0114080127925541482825217f0001408000e31579a8803c39ca10002a080035f00c2cc802e104ac0000208014590010048156093b900060316090006608000bf03e2c4801c0804bbb00660c80de1f4550003e,
  0x80003b05136080547e8148000608000d308004bd03440500de080017b5441d0813208e7dc001a0dfb68009cd22da0001e34d35c0016789738008c080004908006fb046ca1002e09e3e8300000c8020080136d07849c803c0800175042824819eaff390003039383000ac08124070001f88068080bee700024881f8080044f27330880160827b750000fc80380bc6ec0034080166f008b1480200826875000b0c800a0b7240003c02c418001e08b0a4009c08381950000b481880807303007c5483ea8e7710000408026ad027f18801e08381d700042c80180a03a4001a082bc0d000478808208003f5043d4c80320803a5b0057e080880803e11001c5080120823a0b0002c480240819b0d0000e48042b209e000060800925004614802608075b5000788800408000590b0580802a2440ec008608000fb7ff1e080360b7d627000004806408001bb009b34803c26853c007a08000350512808366ba9ed404aa,
  0xee56c005a0802cad035370805008011473431308064080033742cd388084080059f03d1a0804204c374002a0802da9018078800c0800fad001650809208e17e10000148018085217b000044802819f4dc001416d8e400dc054f5400e00800b5d001564805203a0980036099834001e0e292001ee183dc4007c080778100143480aa0a83a7700000880283c0138009e01994c012a080017501d118812e7b802c00ae044d20012001bce00118084d8b1000030802a02c25c001408006c50f25dc803ac76680004408020ef0087c8800a080017f0417e480b6080a29b00d73880a608249d100096c8014350e9c002a0808fc9000410801c080024b00808880180801e8f045648806c080365301c6b0800e0fe734009a63462000a2080810d002d3c80b6056dd001b401e49800143d24a000400819f03001aa0820608000b5080016121785d024608023c50d14388094,
  0x2edd001b86b01e000040805077002358800c0800e5914b380801e08001df009f5480240800017080040f12bed5007a022eb8018408000bf5d39008180080005308000590330010314080d58b000b3880280266e8002008002d7031378801e08003e500520c8004094300900000c8002080046900370080a80800cb31d4830807c080cdfd0002e88002091cfc00cc0800e7d513e2c80163d0950003008086c3001050803608175eb00153c80260800f5b003c28801808a22390000e88012080cff1006db483cc0c18909000004802408006fb005fb480d20800a6113f600801e08012fd3d91a4800408148010001d48036064cb0004208002770144848012082ad790007c880020800ed500e0bc806a0802bcd01f9508012162cb400d23ffa380200084968028c080008b0b2b3080a8149e20000c08069d300862880149b10a0000a0831cd5000354801a0e7cb8002a081c135000adc804805294c00c408001fd18aaf482120b3386f0000088022,
  0x800dbd0051988046080153704d60480180586d4001e08350450004508024080d1690003d8800c0800577019f50803608005810800971002ab50012080029315f9c080b60fdaa4000a028ec0004215543c003008023c5000eac80540800f4703228c805a0800239013f80802474ef68000c0813c1b0001e0808a02490c002008006cd0439048018081663f000754802208966cb000018808c080127100ee4080340800199080035f0371b9002c0800779467d80805e04f974021e0800d8700a8e8835e094821100000c800608006f1043a40800608077c5001f44801a0b6a80001822b6d00076d8e88c002a083f0e500009081be9b0dd400d60802875002e38808008cac0d00005880240801a6902fa208060080fe2f000160805808026dd00b370807e0272340042080d235000390800e0854c25000034807008274c90005dc80680297ec007c08000ad080051701d45501400800c6d00ca3c80100817b870001d4803809133bf00001480de08002f54646e08088,
  0x8015910518c080f49052080048ca456800f0080ed110015188036069c24001aae23380036080232907562c805e04d2e0000e09d75c002e0518280038080007101f4d880be2431d402f46412d4006c0800b5151f8948410080dfc7004634802a273d7800520521f4003243bc80002a080508301c7a480240835f0300058c809a03d8f000500326500012022cfc001c0805e690006548062080010703df1080360464e4003a495cf000020907e8b00002c803c2497fc000a08008c3001980808aa7f814000e0199900042080019900c10c802a0806fbf000268801006e8380042080015d011b8c800e321148002226e2cc003008058ab006a2c801e0800e0902d078802008005a715a408801203497c00fc0802b7b007e4c806a0839cc1000738808c03337001da0881625000094801c56becc05c608b22710000688078,
  0x3fdd94000e2c939800249d8470004608021f5042b04808c0801c330048a480240acb8c0028080480700e37c80b40801d21000e948032080142f00ede88022080926b003fb48078083c8e900036c81d02074dc00a608000b30668b8833e080013908001cf03366502a015a34c000a0805c7700160880a20800943003d1480440804e19021d7c80120328d80054025340017209a61d700000c8066254cd000563372dc0052a818c0000c1093f8005003714800403471d8002405d24000060804423021e94805a080032900528081580d55f002040f831800040287400062c59d14002e5f556000840801c2d07d118800c7b558000960800fb3024e7c810408002e700a31c829a108b6801da38f9fc000628faf80070080009708003370aeb290002174b54004c0800b11005664800e080143b004340802e0ef634000c55ac1c0086,
  0x801e07004760806a0f4e84012e05e910022608c084500009c80780800293058f44808c08000675a287c800c0478fc000a08001af38a390803c4a95f801e0125bf801a43e28f00026080132d14d04c80280802d3b0038c4801a0800e57002aa08052080014b00fbf4801e1aff4000bc6835d80042b59f6c00180c3f34000608002870682d880783344f800128e363c0058080266904106480686c4bf4019634a6e8002c0800043116d70803608f2cc00060841c750001a880100809df10008e8803208004fd00d78c80169374b80066082f6db0001748050076ccc007603beb000744a5348074e080c06d000684801e08024670021f08038128d40001e01b13c00280312e4002c024d340010cd59540042081858006e08001a5083af48012080ba5f0008188006d54c840028b9e62c003001dbec0024,
  0x80010d011510800a08000d302cf94809e080741b006c40800a03132c0056080061f007900805215005402f01a213c00461006b0003e3e365c00360ae238004c249bd000382fa800001803ee10004208000610aae9c8016080101f005520800c08005db10a41880140801ea10015208018080263b0aaf908054080175d00311880b46fd4e002c80852ff700033082181253e0000ad710cc00a40395cc006017e2740004a75a4c0062080ad53004c58801008000c714701880a4080067902651080280807c000841aecc800180800edb21c048802a081c50d0003fc81407fc48402100846a590002cc8016d758480012080010708002bd052eb5005011c7dc00ea67235000ee081e149000b0480480966a2300000c80480801d1b000c24801808023a7003f9c80ba0808495001b90800608000970266c48026049168006608003df01866480184f72b4001e,
  0x3e66ec0016080595d0015a880200847873000148800a49a07c00ba080031d1f7250803273d9bc001e08000c7088db08096080189b0b179c8022637440002404927800f208078bf003154800ac8df0002f6080653901e4c480160800a1f02aa38809e1be2fc00402c966402de9c00b000b8115e00000608000a308000b507caf5001a08016af000f40807c73f0380002080040710313c80123a2c2000a0080010f08003d7032ca1011a08c60400a444369c01ae0803983001038800808bd24d000038805208048470005048036a3a2f8002a02ae040030080079d05be24800e0420f801eca4d04000c60800dff00e3ec8082080817d000390802602af4401261da81800466d49c400360296a0000e06445c0016080020908002f500d219003608082f900114c803e080013d01469080660800551006c44804c02474403480f03b401b05285640086,
  0x8005ad3cfe24801e08120df001bf880160821e290004d480620808189000b1880a008017771055b8803e080012505462c806a020ec8055a3936dc009a0800dd300aad0800208007eb006c1c80760801c55002fa0801e2a4bb4001e12a4e8009e2df1cc0046080021d16e720802cc0633800060800e710018c480301ac9840048080040953564c80040283ec000648e838004803c1c800d8034728003c04c2000036623c04002a17fc40009e0801e8907aaa480e408000df02cfec80580802ae300093c808608006a300998085700808771000d60804004f4a00018175d1000440c7268003047f1c800f020a208003608001a500e5dc808a06984800460807d7700bd9c801e0bf9a000f80800f0d03a37080220803f3d000ffc800608e860003c10ea380018aa3bc8000c0802f7d003d20803008d7800042092514005c,
  0x812ca3000e6080164fc9d4000608004bd04786880180879a80030d5b8f800442d8fb000820a3194000e0800d8d04df5080a00a38f000200718d0007e92890c00b8080f38b0003e480680c57a405e209aa80300001080e408009f70f04288016080474b0158f4800803aa74001008086cf0003b4800c08021f1033a2c800cc04bfc005c080268f05d22c801e080028300c80880040803a31001aa0803c080128f004b18801ab3200c001c080af7f00624c80320801381182948820e08001f78375f4803845c03400900803167016964807005f064002a0800851001cc88026080376101a8c4816c0b9e1400f808264d700061481de0802d6500061880180198d8001acbd3ec005262aea0003808003a94b5cf08078421b4000be81c17402760a25e8001a0800665002dac804e08011ab064f8880300805f3b0080988030097b38000a01a4840020,
  0x49eebc000c36d87400100800773008a0c801e083fd37000528821008047a5001ff8804a04633c060c06f1e4002a08c0c7700003880760802755057d14801208c248f00001880140806fe30031f08016080266505fc1c8050821c0c0054250f0c003602ea50000c5ea858000a636bf40080080cb9f00522480040b5a64001a03c15800341000013c08be080980801517004870801607992c000802babc00160819b67001cc8802439ef400048289e9000243c9f4800540800c610057c0802a0a08b40006080012527b82080020825cb700074c80600a55d4002a0802db3001798800c080220300f3b080420814c39001d5c8106080138b0e7ea081760806a4b003e2c8358023ab4025a08019310020f081ba0885e370000cc8044192b4400460302b800620808c0b000424801601fa88002a6e361c001a0811fe30025d08048a21dc00030,
  0x27ca44003e08004a302c0d8809412573000360806253000fe4800608010a30d3878802c08002dd09dbe0802ac1eb14001208002511690788034080041957dd40806e0800de500c494807843e7e4010c07c8fc0114080008b080049301b7bd0002083450b000050802a0800b5d0d71c480ca0844a47000408801808062210008b8804a03881c0010080123103954c8086080da71000278808227faa400c0179a2400080800557250ab4858c10fc74000808031a90006048082bd481800841329300012080021d00e0c4c0260800709005f20803cac43c800040509a0006e0806fcd00031c8012082f65d00082080ae08004430131a4805a0802ee70015b0800604809400120800dab73df60803608078dd0004e4802a02cea000122138fc00120214580028080135d339bb8801408003fb0082a0800a1739640032081282d000118800c0806187002a50801e0238dc001008001a500d4ac802c,
  0x72f068002a056c9c004c08289ff000dd48020086c9a1000044802e0801e710140708050b01a90000c0800cf1002878808a087ebb900007c810808017e90079e4826e08006530034c88126080cd150063fc80560800679007f40819601a2d4000c0803c5301530c80b40fea54006e3e07e8000609eaf4001808009e331599480e4081040b00026c801e640ca8005885021800d8080a577000c188090080011b0f50588066080c7f9000e4c807808005650995ac809808015b50f60dc8028d334c4001a0bc88800780806b590014088430243c18002a080136d0282cc801a080db55000e3080240ebd08000608008e10051a48036080dc85000df080460832bc00540a671c00cc03b30400aa0800aa929afb082c404ddc800900801e6d0031e88010064578001807e858001e0a8bd4f00000c800608005514384b0800e0802813000b5c8012ab3610003a080044300371480e4,
  0x818c71001c0880380806bbd001208802e987ccc00f00801273003e1c807a085675b00003881fe06131c013207d82802f208005119b9a84800c0800ae7007524805008049e500899c802208004e10069d88036080696500063c824201be18008a0801d530012dc802402677c002e080042700f96080b40836fc100025880080b22799000008800a0800f4d15a2b480188b49dc002028314401ea7f263000120808ecf00e3f480200804325007d4480429d09b8000408683090000608008080041b3f0d70804624609c03fc0801aad00d0ec80623d6fa8000408005a70d620084980896cf50000f080080801c090055c0802a08003b3045f74801c08000a7080059f02ae1d002c087bae100007c8046080a60300081080240800359025068801408077f9001ba0800c397808003c90a1f00018080629f01fe20800a08035b700798c80e40803b11006d44806608d4be1000018801a380a040004080413502da7480080bf23c005a,
  0x800c6d01377080321fbee4000a08005ad2156288032086e5790001e48070080403100104480800802479005a2c805a080dd390001608288658d300342080230b001d2c80ea08153a700068880d80812c1300044880f6080130d002d8c80de7d96600016080c1450003b4807e0804c210151088014047950000a08009fd008ebc802a080042500478880120804ad5000dd480780800b6501c14c80142c0eac007c0808353006444801208000356ff2d08008080089bc8bcc0805209cc54004808006ad06d14c80140800dab00d49c800a5823f000720e80a4000c080332b000c6c80c60311e800b010f3e801a46fa7e0010c0800043080023b14cc29000c110610000608001b708002330a7cc500e0080ef27002adc806a03543000145544e8033c7c7890005420b8e800280385f800060669b4002a034e180026080229103373c80160801fb5007620808c080046319458880700238f80060,
  0x8002cf00d9048064079d64008a0800449006600805c01ef680004080c9190009c080060806a7500072c8072193ef0000c0985080012080d64300033c805408028ed002c7c8546080005903c7e080380ef09001540800dc700c3d8801e08005cb07a304800c4e546c00c025a154015608009772677c88032428a1c00ae0807d7500fc6880cc080574701705080a2080096b081814803608974000106cb220000808000a708001a302b0310012a71a0c002a61f958007608001330800277051aa5000e085b1db00017080dc8e55b8008608001670a3c84850e080213501f9b0807403203800a00805a1700076881ce1cd34c002a118f08000208013f3001f6c802408097b7001f0480040800a1f94608c802c1136b4001808000c10ac22c80c608000fb03d090802a25ad1c00dc080ab9d00018c809c3903fc002a080025f04a718801202b1340006080005308003290872b90068460d780004,
  0x8000e908003d701ab39002a093c2400480c1ddc000208001f35bcc408006054f4c0004080035b4090a48060083639b00030c802ad48f38000c080136d007200803c0204780012909684004e2bb2b8006e0802849006c5c801e0807fb5004b50802808013f300db60801ec8e2cc001e080c455000348800c080044f0800455004e31005a080010108001e710aea5006001e3cc000208007bb0587c8800c025b40007e08040df014f54803c2bd2dc004002244c0044544e940160080244301452c85ba09e908b00001081e07943b000f01de130002e14ef8c00540800737089934800e080017f08002f502b011007008a04cb00009080ba08016ed004524800e08052b10014e0801e080da3f003b8480460945763000018800608009554ec654804e187a7000380802947009b8080100c40e0002008000b3080085101e3a1001c3d948800300819a1b00040880420bef5c0006039dc8000880baf80006,
  0x852ec500019c807803cb740046080205f000a088036abecdc00780801a3f04a304800e3c790003d27e65e40004636fe400620808c890001d0804e0800ceb00966480700800067023a9c808a1a5e0000aa08475ab00008c80220804ab100121880301a28480060080050901c308800ecb97d4001ed96850000c09bb55b000008802e01a25c009608002391c24b0813a080ff2f00046c8496080759d0003f0807e080032b016554800e080068500e1f88052093800500003c8062099b3cb00001080160801345005ab4806625dda800081e1ce800702b1238003008005814fada8801402d8c0002a080011504de94804602aba000ce08027af055c3480223c1200001e08116510000cc80241466c4001a0814e49001ac88004080769f0002408024080002b08000bf2d67390050d65a28007c08001990ae1e080a41df13800fc08013af021be087441d2d08004c0de300006c,
  0x802f4b01ec30800e08017e100369480540801bd701e5bc800c168d8400720800ed500229080d20cbdac010e0f5e30007c7b74e802120807e2b00147480c40815ba1000d7480aa08018c705d6c881200800e8f5228c880101c31e8006808161e70028b880c0080642b008b5880580800f7f09ead880e608019a300394c8094080a6c1008d54802608681b5000038807208007c300eb4c800a080026901df408030adc460001e08010210069b48026024e08002e088fff300006c80d8a181dc019e0804c8d000ab0834414bf1800280824c83000348800c08223cd0011a0801e0800b6f08e0ec8020213f1c0010080e59300209480e6019a78012460d8900260b432f0000a0807883000384807208000e3033b8880120807c930020ac80147baf1c00120888111000118800c2508d00048041ae00006080016f080074b010cfd0058080002507d43c81d60741b800245fad9000c40205f8013a,
  0x64264002e080012508002510cb80900020803e050384dc80580800029086d54800e0eaef8002408003d7579ac0800aac7bbc00ec08098090022b4800a08004cfb7e4c08030083575b0004e0803829ee50000606ce5c001c0a1ccbb00000c806608000d30266a0803c48db7800386166d80004080371b0015f0800650076c00721aac0000300208200080af622000162e1e14006c06570c00a40667fc012644d0380010099708000e1c318c002807ffa400600800fad012c0c807233d1e800ba0801ebb019eb4825ea9576803360f246c003215c328008e9704340032698cd8003608004b100c58c804602e9200018050f70001e0806e89000e04809e08019b1208078809a08003adb884ec8078083b2c9000594800e0801475022e088018080112d0cb60880c4081b400090080ae13006ba0806e021664003a,
  0x2ea31c04940800f0b008aa48028080059f01140c80140276a400280800d137b66e480aa556ca0011408e7380048254848004c08003a9b8b39080960801da7001d7c80021374a0001c0800067153e28800e080a6990025dc80be068d90006e1e8b0400b208000892483d08084087209d000048801a0c9ecc00ea03da8000a60801c8d00090c805a08000ad06ca80805408044230046688242080006508003370cfea500f4048e340038d1b2bc01fc319e5400f20800071499b20c070080001f08001511ae2c100bc0800223080024100a7a90018080c7ff00045880c4019b90003608017e9011fc481081e984c000c08042dd002ae4802c16a3a4004c12375c006202b588009c406db0007808038cf00196080180889621000110801679de5c000c08000bf0f9dec80484e0f9c00bc3e881c0070323e14028a080408701a8f083fa080411100705c80d80804963005b44802c,
  0x537f1000040801ae3001ed881fa080773500a0f484b00800ffb002df4801e5d2ee8000c0800d1332a8c0800c4152e8004c654030001e08162ef00018c801a5f7d6000285fb470006017a750000c0801cf30f514880da08008e97ae054801605ecc8007808037ab051f4880140800d870954808070aefc6000ba02358c002c01f7a400a808002ef6dc6dc801e0ffab800ca080375d000a4480600a689c003c08000c103bc7c80f008004e110d5748428183074009a08075fb000cd880de08001af0921e4802a01eb88000c082d86f000090800e08068690002fc800c01c17400180e375c008a633608007e080b7c1008e6480dc068bbc002c2029240016765540004e08025cd01f92c801e0801639006408802008001f307fe08807655c9ec01320806f53000498806e125af40036020db0007e08113b7003a1c81ba0800377a8c96080de,
  0x8080770002a080620810661000284811a1e555800040800101611220805ada8b84000c71a4bc00266cf89800ac080001f1cb8d0801e080061101be7c803c780f3c002a3830e800084455e8009a0470c400125434800012035fac001e3d7160000808009594a03b0802e080118d020d0c800e084692b000128807c08000670f76e0806c080062b0800815002e69003c05e290004a13b2b4002e082e9a90005a080540801073001398817c2a8bc001f07a4ea006060252b4002a082ae39000180800e01dc5c002410b9440060be675c000c0d8ae4001ed44f08004e0805345000bcc802a0800aab008978804c49d580001e062e8c0006080b1dd0004688018b55be8002008004d52601888028903eb8000e0801d9f00e92480640aca32f00000c809e080022300b00880a80800b9b058b3880a2080060d0815fc8042080c1010001c08168,
  0x803bad0531e481e60a4688005613996c001e08000a703bbf0800c0809ac7004eb8802a080e3510007dc806a0800b230dc23080682fcaa000220800a310177e4805c13d9a4001c08324170000e48036080078d30a2c080061020540078126aa4010a08008e955d170816c0672480038077d2800180336c800180800cf778035880580800eb90d83d8808c082e1050001408250084f6001c808038570511508096a967f40098080012508004c7027ca5016c06026401820810237001ec880340801ddb001bf080120800cb94605b4803008016750061a4803808002810113d48030080107b00205480420803745007c78804220f36c002e08019c7057fa88054080050304d310804a080138100dc9481dab6e13800c60802a6d00170c841402a79400ae0858580028b49168003c09067e90000308036118b840048042a7400120801d89008a90803808f7d9f000020808e2232240072,
  0x121b24003c0271bc0068080a6ab00031c803c8b9ae4001606eaf0002601b334002a1a0950000a9613ec005c9715ac0118080020916511481ec93110404a60800f530512908018788da00004080660100cf18806c55e24000022a6d6c00420908d800481ee99800160801ab108823c8024085c83d000084802c07658c003c0499b4000611dce8007ed55c4400e2080090500e8088018060c18005608010bb0c0a94807c0801b9d0045e480aa081b671000b30807c0811a13000738812283a22c005e381048004e068e5c000e080153d009f4080ee0800b29004fbc8006bd2268000c08008ad014640801408011d1001798801606bc64003802f65402f201c2a80294af03b0001e0e256c0102a9173000020cabf4003c080038f0503e4800a08002410952208050080644f00cb80802e,
  0x82bc750000f8801c0bfcd0003008048310487b08002081500b000a248006080010108001b10ce001003c03da38000a37c6bc000e08041f9014248803c08007575373a082641b5c0802081548d802040802d0708520080f20804c67002144825628a37000982837c0000608088030011a4801e0240c80064080181d0399f080b00801db700b210804682e3cc0030048c0c00200802573000d9c8018080189d02dd6c800a08004a30635a080180c12300020080061701b290801ec240a4004608b4b800240803ffd001fe0801408003b9713e28803a0e3d6c0092ab7220032402c46801cc08076b700d4408074bf51d8000608f4c970000148022080194500cb5880420801a1701cd048030082f1cb0000848188080169700fb54801803a774001024dbb400300a53e400240805903001bb4808008003fd0056fc80ca040db8001e080009d0ef244813e08024f50017d0802a,
  0x4cd5140006038ad800240e9d60002c0801b83179ee880361de594001269660800040801d39002d90810405c4c800040800e8725e120800e08149cf000854804e0803a5b014b188016044a24005a331c980002080012501b91c80e4082f4bb000a0c8028b0913c007808002b317c37c802a0800a6f033588800e081c60f00065c803c95829400d20ef2d000c4080431f03df98827c080035f021930800e4c85a400241623440012363368004622ce0c015608000b50d629081f80abe4003a2080468d00e73c8018082791f000354802cac90ac004c0802185000e04803808018070014d480360858ca3000080803606f6c4001e0800c5b010df88042399494002a72920000a0080059906b940804a0800b290022348024080020b00da5c804601eac8002c0818707000100803008027c5079420801008003b9105d80805008001b7011ce0808408000891e24b88018,
  0x2b9a8c001e3124d00030056690000a08001990fa02c801e09366001b00808e7f00054081280800d013c3610810608031d500324c82d8082040d00085c8004803334001a0800a399711e880700bf80800066d7f34000c08040f702e11c800208013ed0bb130811e08015650029dc802c1016bc00ac0801693099dd4803008075910057fc803804d0d40054022b1c001e080694301b8b08024080025f1ed0a8800a031404002c304bbc00960801fe70071508046032a24033c0800557019f8c8026597820003608112f900164c804607f75800500805d31017ba8802e092b2c0002080004708003cb036bc9002a032c84002e538f98000c29c8e0002601f57400045c8cec000208005030a31a8803c08004a9195c508042029e3c00123b5a18004005227800e60800a49011dac812a05011802a8228f080190082656d000f788372,
  0x161e140068047ccc02440d2e64035667eb300034080167510c1e880ce0803d9100170c804608019cf0738c0803e14e84c00660a184e90000088054a88150002201f6740012080d117000168803c4c329000260808e9100181c80700800935002bd4801e0804b7703bf8880780800dc73892f8802c913e400046a3ca1c001e08001850569b8805008001b702c31880720802033020b2480900812c8f0003dc80b2080005308001f7338011000e08035bf015364806429972401220d63e804e603dbec00d67b6ed0001e080050900a8cc800c08002bd0a24ec804e0801a03076aa08006024f3c001803015c00a2174960004204ef0c00c00804121011e448012080041b006018800893fc58002408004e100e4a08010080013301f2c08054080232f000888801a2e2cdc0226046a280012080e54b0001ec80200800cf14a5e3480120800067027d70800c08053950008988036,
  0x81d0110000f8804208278b9000c04802a080155f01c160803a08000ef0d614c8014080314b00093480a611a7c8006e4b7424006408063eb002acc804413c384009cad165c03b808042e3004524823a08337790006908002082c2390003ec80481f3dfc00360812db7000e50805e2a7c74001a08001c11f4680801e08cc18500002c804834c574001e080063d793358801e1b088c003a0930fb100001883300806b890013c880380802e930068388070341bf800a80800c5f00ddb8805425ffe0002c08020690009c8806abad0a40006019fc80002080025f01c5948012077240005e08022030110ac804408003f108905c805a025ee8006005391800a6080006d03e9c4805a0305880086222bb40036b7ca3000120337fc00d208172810004d880180806139002588804c08001391b990080500800259027a608096037fb4003cb2e3dc0030080a6cd00203c80c4,
  0x802395008670801a080077301916c801e1ecd4005dc20355800a008005d1003d3880cc43dd90005008ba14b0000b08016027ccc00181c158c00300684b40030080195b00f294800c080074b00627c80068fe59000d4141dd800280801e950036d8803c049b6000322555bc001811654c00120801697001768803c3f1e1000164e8094001e080025fb5c4b880ba08003c70087b48048080161b0072e482ba088bd1b000050802886628001700849fe10003a080600800b5d0015a0843e0802b3f00ee348190bbb624004e1c7b980006143064001a0805ad300417880283ec088000e3c22f4003a723978001a8f7124002e08079b1000b58801804ccc800485dd4280068802fb80018080395b00285880820c6864016208002b30432f0803c0800071080013737bfd9002608005e731101480580c3c54007e1701000044,
  0x80004f392bf0805e08072a3006cb4801e080a9430036788018080a7450030a880660800287a8c5dc802c08005c90f700480240805ed90016e480168ecf50004880670000300855a3f00012080301908c00140080017f00d84080d001f020000e08004e103116c80525dc720000e5167b4002a0800ec30055f080360802185081e6c804c08131ed0004748054156cfc001823d7bc00a20813e370004b0806272893c00160196e0006612c50400260800ce30114b8861c080010721cf30804e0801d35000d8c803e083f367000248805e09b4b4007808f6781000054801a080b4c7000308802208009770e29bc803e080083305a488800401f6b00006080028301d22c803607c818002c08056f300710080be080460902b9ec802a080078d0248108014080357101a2488040029f58003608008f90d676480f60d0fb000440f0d2800b20891840012050d600050080006103ec808028,
  0x800bcb00e940808cb1d73800be20598c0042020988003203980c002a055c3000b4d3d6780034080015103d7a0800c080e7fb0017b8801e091074000803356c005808003a1005604827e22a7d00084371518000413080005f67e0e8c00040800c2f04d3c4800e080fd0d0004f08060c506b0000a7eb1e4003c8cfff400602961840044053b9400220807b5f002da8811019c018001e65dddc001c0bfab40020080002f05cc2c8040080004f08004fd03198d000e0a23919000008806a0804285000354807e09c0c5d0000188024080a7c900cf30809e08001752d53cc800a08000c10800199267cc1003c0800b5d078198800c0800dfd0089d0800e0805a5b0006ac801cb4341400e60802db3002ef080280803ebf0042c0802a081073f000234805001f6cc012c72028c068a0891a00004080138708fbc880060a5a33f00000c801e08012710674108020,
  0x2ee180026080856f0150d4802e78beb000540e4558002098102800be07d5ec00060e31c000800c2bc001f8081d3930000d0813c0d4178002a0284c4006c0804643000774805c02fe5400fa610800014c0848d2b0001d88016092853d00000c80ae2b87e0000c080009dc49de8800ebb0cdc005e080006b071cd080c2080560f001d5480caadce98019e1ce3e4004208000dfc9b11880c2080ac4f003ddc80b40835b6d000184801e08000714da61080242560d8007602a7d400024e7aa800060808fab000adc804e08001fd080025f007af10100080058f8d52b083de080e22b00024c80120803cdd0008d08096080669500eb448020125974007847b264003a05fa600012a39a1c00980800a8b5c93fc800a080358f000858802008003596f06e88024039df0009013d6f0009c08001330909988016080348100081c8014080366104a8ac8082,
  0x800313078d8c8074080178d00427c831808016b526731481b6080187f0088b88012084c0b1000314810802b234003c34a5b40012080153d03d5688016019bfc0008056af4004009b52c004e27fae00014080001f0a2ba8800a123f9c00020800139cf0e6080760800d3f04311c8024080986f009bac800c086b8f700003c808a080010d055f808048086715f0000f08062b01de401240802dd30004ec8306080416503a06880c608090c10002ac848003123c002606be00004e080011502964480180227e4003c01a0d40018056da400160803b39000960806e81f6640028080005904e714800208013eb0049d080340801d9f016338801e4b5634009e03c5b0006a0805b67004eb48038080282101127c812002237c0034080d53100032480564b6248002ac0e72c000a0800f2500f03080aa1152bc00100801d391c0bcc8024080018d08006cd00fb65000e0a33d80010,
  0x4ad3c001a080cd57000d48806608000e50800463015bb50124ac611c0078023a24004427e81c004e063920002808001bb28ec90803003003000200fa9100126431a2c002e0801079015c488026031e0400400800cb900f51c80380800373057e3c81f8080108500219484de08000b508002a508af6100020277f400160891943000030803210e6ec00a00800119087234805cb4a904002458c3fc001608006bb1007a0801208052ff02f1fc804e04446000542e81f80024080245f001470802c02dc98002ec445d4000208e2b7d00002880160803feb02f4fc806e0858f030000d0808202d48c0116080735b006040801808790870001108024056b58000a08007cf002f948050080026b01d68c80400800b290c2784805a06e220019e08211030002dc80d20800829004500802c0803199020f4880460ef88c00083adaf4001834906c0072080215b01ef588196,
  0x800b1b095514802c080016700d9dc803a04be88005040bfc800042248500018080ac1b00b280800e072f5c001e7023e8006c0d0070004808006a1251cc080480be5d0000a080017f012c6c804a54b5b8008e314e440122a31c1800ac14205001a0080380b0011f0810801ef80000c08016a900227880ba0720ec000408002f9069fe4809c08000fb18d0bc802694f7680322b0f61c00362e7118000e081d12f001594807e0320600064022c98001aaff0dc001c08013c303f1d4801808001c1008244806e5db4e00016080187d00257480540818dcf00152480ae08006d90350d080440800175080074f00c239005a0478c4001e05f52800285c7df8004a2a7564043c09c594000c023f640032080170f004e20804602277c0026087ea7b000038800a0803db5036a8c8006401568001e08022910e712c8078,
  0x80279d001d24802a0800ae522504080580800bfb0b2e3080180801ef70151e0800608002cf0ff5dc80c61f3f08020c0d45f0000601d1c40006196b88001808bfb33000038802e0804f6700401480305e25ac01c805819402a20800565008218805808000e908001cd013f39000208012fd00121c80128fb880004601da9c026a65e1a000b608009a302428480281cb63c00aa08028d507ab70812408001d3040a58801a0800d0309f4c480060623780022379be4002c080013915c614801c08007570149c4801408018711c366c80780529cc00340801915005d54806c5277cc0014080121f00274c80040800259da26d4801a077d58007c0805fcf00330080800800679248800804838e330030604b274020208001e7033420821e0800bfb834184823858f644007a08009ad0160c080043ea9d8000c381120000c080033b0c4b78804408000ef338b0080220815ddf00296480cc,
  0x800971677a248024085916d000054807208147d1001bd880a2080151f03471c842e08000ad05571880041403100068130280001613b51c00140804ded001204801e080ea6d000a10801c1af088001e703b0c001e08902150000c080260823e570002bc8022081a561001c50805023c5f00024080003b080020b0ae129001c080024b0105f080ccbb4208001a1774dc01e044d64c00d648184800d4048e300046bff1fc001208069970003008026246184002808000e508003d102f905002abc8290000608058c70003b480020800ed100e6008064bdac68002005f0d8006429b590001a16f514000a4f3c68007a0800cfb01192c835e083ffa30000d880120800fb509b58c8002080092b002cf0803a01cfd4006e0be640023e08004e100edb4815c01acdc00440b037400300607c400100b244c0014080074f015254800608000b5027bf0801e,
  0x80082700ce7c8018051f3c0036022968002a23733c00026000002835d30c00608005a7002cd480244b7acc002e583b30007808019b100a6e080140800a7b00fa28800c383fe00006b77de4003c4522dc000a13138800500800a67004b88801601c0d4002c0802443000c2c8012d548400042ac5d34005a0800e9b0aa678819c0c5a3001d6080005308003b302b305000a08000e503273080de08006a101b1a481e208005db0237b081140800f310f183882da864714005c2173e400120800107081448802202a1bc0012080dff1006930801e21204c0074229bd4003608006850255a080100800665113340803208fe6401429cd3f8017c08007c3071de0802a4f8d040048089006100001c807c38d2640014081cf5b00034c8190080092b0020dc8068086d0850000bc804229c3d8000401c320000c080011908006f100e959000e08037a90397b48004,
  0x2f7250007601ded4001408029a1026f0c8094080229f0023ac800cad1204000809ac1c00105a4cbc004208001a335257880865c1db4001c080238300e5148032080086900688080660845c4d0001ac804218295000ac0ef8c80132080637100063c800e08009f503bb4880120818cc50001cc816008098dd00057c812008327d70004ec802a113ca0030e93f3d401e4080044f007af4806e060ee0000c080143300db38802a04a9cc001e0800ed502a568802808247af000108802616943c003c0801ddb00b11c801e05f438003408000131317c0808aa667c4000c0801f0d04d70c809e255878005408134bf0021b080820806f4d00027c80ae403e30004a080ed5b000e5481246a6ac4001a0800af315acc080ea0393bc01c608001a3080035b00b8e1002a08012d1001eb4800e3aef7001de054594043801f16400260220d8002a03b93c0058,
  0x1b906c0020084795d00003480d60802ecd000930802a01e7440050080085100f6f4800a0aaf28001808bcf800447114f0008408a88c90000b880c4080089b0023a084ce08003a12d60cc84f813821c0026069ed8001e16f544005a080549102cb78803c08642f70000a0800408000d3023a48800e0800df30091cc800608101ff000a90802257ae3c001420b76c0054080518902c83c800a08009f732bbd880440e2400001c0800f25004b4880601091e800120a9a9400200311e40030080103d000e3c803a0800059034cb080140805d3d009718806c05c110001e080af4300202c8016b643d800021701940060089b4cb0000f48066080439302a2d8822007a3e8002c04504000b4080d280160080006b068cb880a408001fd0ee0d082e20801ee300163c80120805e6900048880407a2f68007e0801c3305625c80c60242a00146bfea540012,
  0x170f0c000a5e920000121b479400025e8aa8005408021dd011a108010080006d08002e70555f10008cc11000084c6f1d800221ff74c00060804ec10254b8807aae4ba400a00800f4d0ca76480de0800355025308806008004490217c8803618d02c001a080024b0cdb6880580800d01002a48800208032b7000ba4801e08099bf007be88030049be8007c2d57f0001434a048004208082f10002d480280821ecf00008480720b0970002a08006fb0059f480c608001bb68c79080120800989015144808c755b0c001e0802fab02834881920800b29096c2c85dc611bac01f216e248001e86ed2c00227f0848004208001010800419011db5000808041f9000a24804001dafc003208c846b000020804606fa140024080541300a89c805408013070a0df4800c4eb9040038321cd4005208001eb028458802608b2f0f0000148016032d00006c028fc80066,
  0x800509197850830e03395c00c408040a30315e4803c1dd5dc007a08299350002808064082e525000ac8808c0267a0000c292718002a1137c400600800b6f8ef79c803408036370028bc809e080016f00acd081b008023dd0af390830408066f5000888802c291070003c08000fb00e318802e080602f001aac800608005cf1dd990808a2195dc00e6123fb002dc0802add01e2f88082149a9c000c0800595023b1480ba08002930193f8801e080faed000414801403025c00a0080014b14b3bc803208106c7000100808208009c72f607c80020802d43002eb8801c032040001e0c071400320948a0011a8329940064080016f0194c480a23abd2000f2080035f00442480121d5d48000a080194900bd5480300362f4000c1c833c00567b65e00114081c03d0000f880040801bef00129080960800c615c1dec812808151190004ac829e033738044c0a79200006,
  0x9aa88c034a4800002b95fb4c040724080002c0804879002c7880a008000ad08000b33bdf19001a039d840058080ca4b00069c81b002f424002c0801df9001abc8016080002908000970b54a14048060b10001a12ae34005214dd68003e2154c4000ac4f458003808c909700003881ea081600f0000fc80fc081df1b0004ec803e080006d04f3108006080d60f002324800c0215fc0016080142100a26080920805aef002fb480ba73c408003c01dcb0001008071d1000c30802a0c0444008401b57c01dca508fc008439fdf402560800a211a0838829cc3c7f00034d6e318002a6f8cac002008054e900452c80060800d1f016be8805402674000641d7078001e0a64df900000c801a0800067375028803a080006b035454805c0362cc0058080af7500230480020804f67003638807808021410007a8806413443000260804723006c7480c408642bb0001ec8006,
  0x8039b300159880368ef294002a0804a81000c08881a094c72b000024805608023ad029888802208006a127a014800e08002e330d5e8806a080e663004404801a0800347016120800a07f8b4000e0a2a90006008ec1000180d1bc00022b03f940056033df0002208016eb00bc7c80c233fc38001c64d4300068082c8510000808022080cf890053dc801e080110b0036008006080317300204c80803a8dcc004801f81c0036081f64f0002c8801e080075700223c808208034bb0769688032cd98c4001608093e50061f880c202455c0054062ac4009a080092b4293188164600000288bc3ac04006648000b608001af01cabc83b40957cd900001c80d2080a65d0002d88034080042768f220800608001eb0800259057a45001e08007c3044778800c080023906ec4080d20805b1f0008f480320d8538004202302400460f37f80014080f937000100801e6de6a4011408006df008b648004,
  0x80dd35003b94801a8a82780046088bffd00006c850438e32c00200801613036664801e08178a30002a88052082e75900075c807a080002b08000ad0af3f1005a1c7e340006080071f0225b0806614ee04002a08004ff026470802e080052900f6cc8032032ff000280801fe1058f20800e57ba1c0010cf399c0026080041b3d0d188046080281f030fcc811408003552781e4821c69f864004207c4e800080800a930d0e388072aae88c001c0a1694007806a554001e0802773000a5080d4082ef3f000628807801f3480060080028d0125f880ba080043f12097c80540800b4700b114803405dffc022a08012cd05be20804c0800a673d43e8802c02c890001008001b11bb6108026080db67005a1c805e080569b00edd880e4b47f800096080009d01719c8020080060702151480120813d1d000230808e02f49c001e080081555ae688002080035b505414800408017b3007f5c80480801d7102b41c804a,
  0x80006d1fbd64802a08403b1000238804604d6dc001e08001df08004fd008731005008009eb0095f0801eb611b4009408003710196a480140808d9b0054748348669a54028c04f6bc001a0800f4f001d78807e0c302c002804c9bc0012080244d01a8c8801a172574001608004930082c880080803d1b00a9788054080f5fb0009e08060318ca000ea2085f401fe0800683020f5080160804e2b000ad480361a75580014083caf9000110801e08008e900a8ec804c062b1400240800b7b0214448036080582d001908809608000c7080031d01842d003002c4e400b097996c024008019810127ac818a0801f75165f7880ea0808d010093fc803008003cb080045d009c55003008001c14abc2c80207463b400040813b2900141c806808178c900064c803c0809841003ff48106107598003e650a7401f008001f708007c3007d1d005072bb940024022d0c0018501f94005e041c880006080794b00768c8078,
  0x13dcf00012019f64010c56d8dc01d608002230136b8819205c5e4002a4b26b000fc232388010808013bb00bcc881c2083ddf300041c802e2035380024090600002657fb2c002a08006f70060e0800ac8bcd4001208002a1111a0880961ad054003c0801ca30098f4805408dc9bd00002480a2b7dd2800444a21b000600851895000310817e0803659002ea48054cf2a0c0008082c9f500098c80ac08009f700498c82ea06eb90008408000c10edc58808a0800c07019b7c8004084096f00024c801e08042850072908018927ae00036080122b02694c832608e0dc500006881180800329c79e48805604b87400061d6b40005808028c1047670800c0801cb70116e8803008021dd090f48801a080038f0140548024080230b002c9c8028080160703e9f4819e137850001a3d453c000408005e7004fd480060e4f4800e0080013d615ce880300800283009c28804e,
  0x8016070014f8802e4dd9cc004a08000e5015238804613731c004808128d70009b4804e03b040004e145f8c00660806791008dd880f825a2d8004808026350037d8802808002810408488050080023b04b26881f20800347005f3c801634aef8001e0801b370062c4800626cc7000181e67e000320890b400780860efb000044810c0860a7900012c8054086b4350000248014080b327001184802408009c700c5e4802808003fd1958348008080d537004f54802a0802dc7000668803a080014b02b89c80361c6ed800980fb4e8005403eef000660812a400280800d1f00774c837808039a7008bbc83120798c0004e3419f4003e0800359004228801c0800bb711e83080380849800006080026b007f0c803a79fb0000140801a0305a268801c080052f003de08066123564003c08004257362248038071f9c002ab7e1e800341fe09000260801b650092cc802a,
  0x800c0b00f4a4808008001b100b504837c08270401f40277fc006a0800a39006318800e0c892c001c0804f7b002c4c800e76c918001c080170f02124080063f971400320800ab5010610809605e174005e080090500ef58814694685c0010080085f0314c48006100ef0003eba214400060801ea103eb28802e14d36c0078080033505718c8044370184001c080a9bb0024cc80c808123730001048138080914500121483469051f0005008003c70066d0802a080139f0022e4801c08008e9003ffc8012050940008608000b3080015b13f03d00580803a5b067b248062b206c0021c6d1eb800c0080017517bee8812608008290625b4804e048e60004c1f95d8003c0808c53000210801e01d16c00200800989570ea4807001c6d40012080085d0087f08066cfe28c0008695dac005208091000325e627c001c0803ec3005f6481f80a467c018e,
  0x65bcc00820804a89040b308192080081501458c846808024a10007a4802a08003cb00ead8801408010732047c080ac08000c701ca8880e6181dbc002a09c128005a022f84001008005cb1c785c801808038c901113c80aa08027170026908018166dc000108027a000320ca5a270000048018080105106512c802a047f68001218f31400ba0800a932852608058317bb0003e08e891500002c80889c02ac00360bfd78002608025cd004ff4801c10000293828cc80b6c92ba800340800167194ca082360a6e14010e08005e70d7ca8821003017802be0800449009fec80940800b6f00690c8032080a43b0080508016080823f0004ec801808805c0008080127105a2848076080074544e78880c8080283d002cd8800408b50000720800b9b0dbe048078080169f00525c804a0d2c280046923f1c000c080139300341480080807957002c6c800a3e08b000120806c2b006b1c8048,
  0x45e720000c130bb8003c080261502bc908054078518013608034010029dc81920800ac1012e58802a0804c2d017a3c808c08146f500061c80240c63740046abd18800e603107c002e164550001a1583bc00dc15c87c006208015972665c0800c082b7ad0001b8803c08000f1080011b0140f1001ca66c08004a08095b900157480060807d390009b880a27489340118080046900e1b484140208bc002c0d0d9c000411a9fc00c8107eb4003006a1e402b2080163308bc18801608000e372546c80621d6ed8008e0800f2500233480960acd10002ab2ec3c00800803037000c5c8028544adc000c7f1f94004a08001df02728080100801511049320804a0b68840034080086902c84480080b8bbc000408046d5018a14806e08026270022d0804808014cb2cd0208172080b8a500042c800e0800133018860800c08017d50327088016080be2100096c8074,
  0x843363000294806208037010038d880043e064000501101a0003c36c95800fa08051e3001b0c808a10356001200800d8501362080e6037f9c001002a8c4006e21b4b800a60812db7001f2c803c0800d79007044800e08011f5001288800608000f104969c809005c01400220804337000d0883da080059904c10c801c0811a55000144801a0802eb1005728800608fffe50000348036b1d5d0009a0817f4b000444805601c270008208047cb000bdc8318080341b00120c804a0ccec800be1001ac0054043a34009c0800f29014b14801e0227d0001201b4ec008a0800e1d001158801408024050b045080c017d01000161bd14c001402410c001808106bd00023c80480820485000eec81ae080094902ec208192080062307454481aa08003b900a6c88098084698000cace1600030081b0000be0d46ac007201bba00056080694300454c802a,
  0x2b998001e251ab4004a03a9d8004c997f80005a0801f0d00081c80b4081cbfd001a1c84140803d1f00a64480fe917840003a032c1c0044080023308002dd036db500240834bc00240be58c0232d7bad000800802a8b0005f0806c033f0800540495d0003c7b7ec8000c9bac4000b4080065b0acda8801208052eb00736c810208006411c7c30801c11ede800180804d8d0003a8803008000e304bbb88014081780d00014080160815511000414800c080430f02f7b4804a1dda78000c080005308001d302aa310028081d8000ae08002e700dd1c82b808008bf0034bc8036080051702b4b885a608000a308003b30691a5006e08005510046a0801e0800c5f0262dc802a08002a101a470803a0800e210571d480180867c25000024801a08b605f0000288034abe1f00182082c09b00013480180800ad903c5a4802a080aa3500cde8800a06b6dc006c0455ac0062080564b007378800c0801675149000803a,
  0x66016c019c43d064011a4c02a801460800bb9012194801809120400300804a23018a24800c371ac4000a08051a7000f60803c080041bb08d28809e080016f01cf348018321fdc00d601ad30000c080085900f70880020808b91002194800c01ed1c005a3857c8050a3f733c0004022ee4007e028b30003808002dd0182e0802270e924006008003019933248080141c1c001e0488200022082e15f00036c80da7e38f800160800883011fac800c0808ba90002c4803808133730006a4802a9c3e60012a6bf79c00960800ec3011760801e080052f0116ac80660801ec5000af880ce03b5dc00540809793000194800c080495503d4bc802204e0a8003608006a11d604c800c0d46040006080040f00787880960afa64010234d328010e949e0c003e0800727a3a3e08018379a90002834c9e0002608027af001f948016,
  0xb1cf0c0006080049d097bd8806e083bf1100007c8082080103921e598801e15197400660800071a541a0803e5a7c04000c04819c00e4080631d0007c4802808050fb006c24809c08003590a12bc81c40481ac00a8027cc40034080044f09531c8018085ada900015c802c2a86d40016092b08001208024cd00dfbc80560800d1f008258801c0872c91000180801203215400c63e13f001ce0800b3f0050dc82b40807883002804820808088850011ac803808036530149a4809c080264b03e59c801c080092bc07e2480129cf6a8000e01e6dc00a6036330000e15cbb40036516ce8005a080073703d21c80d6080109d0020b8802606ecbc00540804fa502392c806a024ea000ae0817aa3000d8c80d835d57c00480888d75000054802a081c9870003f08026592eec00e208013d900696080740197680108080325d03cef8822c0805b6700033080ba08001f303fad48044,
  0x5921f40012038910001e080a29100105c8006080015b351eb880060a0b42f00000c8006042630000e0800295005a2c800a019ce0008c080118d02a6b88030080a5a9000a18807008012b329d7388026083ffb500032c803408013f9257454804208028d90a749081560822e3b0003b4834a080201b07261080dc7fcc38000e09232c008e08001011be22080207a5060000ac23c3401be11abb00322080210d002904805a080026bcac5d880320219940022080e995005670801a18b30c0048052dec003403f36c001e0c1c6800380801cf90552f8803408007798d3b7080980f5e400024080029501d5888028080285b0017e880360801f9d039dbc8018080d343005964800c08009c700a80c802c0800a570493e4804e68f50000e408a224500002883de05a71c017a0376e800164edf2c002a0853c0b0001f8800c09255000060462e4003e0437a8000a,
  0x801a5116419480400afbb4001e0801a93001098802c080011b8e9b1080060800329039dc4802e08063b3005f288030116118000c089fd6d0000f080a408006a1a87dc880761a871c00da087b32900011881e00811407001d3880cc08017f514cc3080760800b230317948104c99b6c00060990931000010805e080065502eb24807e08035bf00bef88048080022d452fb88162082e82b00011482760804d9502881880380804e7900098880180c2b480010201048002c067fa0001808010fd0246108016100003b08000890947dd003008046cf02e164802408244bb00008480b0a9ee6c0030db25fc01060831aa50000f0804a2e055c027c080265300bd7482940921a8700001480160804219041250802030c590005e08008ef0be14c802a08000530baea08008080b79500aab08024080038b36b1f88058022de8004208000c5a2f18c802a0800035423d80805a08071ef00029481e80f3dc401426132a800500810ca30001188022,
  0x1779ec006c0491fc0004080687100149480301672a4003208003971405a0801808002bd0ec9b0807e0a6b1c003c080038f1544ec80dec11c00000c39f608059208007458139cc80020813747000c40800a1ae8b4007a0803d1f00ae288028223ab8002403d4a0006e10af5400220800a3dacaa00802c0803ec5000c38804201c39c000a0ab99000382cf920003a80e254005a12c73803240c24f000123000003674364801e305070004407ec080072080afa30016c4806008039bf02c9e480100800883097014801208051f5000c6080980800e8704f210804c0800b1100949880120800f25000f6c8002081447f001450801e69763401d42cf9b4027c948754021c08ea16d000044800a095be6f00001880ae0db1ec01ee0800481080075100355100945f05c80032020ef4007c837c9c000e7b4070000a02c8ec005c,
  0x8004b10173ac806c080001d1bb2748026297e0800549b3ea001300816ab900018081c4080397900395880a2080876b000c34802850394c0038080035f00bf8c81180817eff000f24802c3e4db4003a0800727217668803208003a90fa0648028080009d080033b0203dd004e080028385b5b8800c038e50001e08013df027f2480548a905400d829d204000c0d09140030794eec01260814ccf00010880a44bc59002f81de80000b401e108001a0800107080033700d89500220800481080067f0071a1001a080503500752c81302d61d401c80805c750043d4819e0801f8506c9c08066080adf9002724800208012fd008b30802a06a46c006c080016701a6fc801608187af000948806233c35c001cda06c4004a0929e330000388030080103f003c88803c08015651132108046080020b401ebc801208013ff21d680802c08187390005d880b4080022300bb4080281ab11000780da58001b80ba1100006,
  0x800b5d00222c8026082362d000d90827c0801b9d13eda88414080080f002450804608005ab002ba4800c087450d00018c800e08011a70064908028080098f0084c0802004c900003608004eb05886480b8080099b00636c8042089e89100006080cc08018ad005fe88042080015d0d0374801e08023bf05f5f8806008009350137b880a40802fdd006440803a083ea4000c029c040018080357b001bb4800c0800a9f0534e4808c0801223000c4481481f9c7400ba3d82100176082bcd30000a4810e08000bf08000d315e429022008030df002b08807e1defec000e080582d0004308016349b84004408136ab0016cc800c08006df01728481121b6900015e1aa95c0040080027700f0cc805025dc0c003a20d87000360254dc006207a48000bab5757c0034080033501e744801e080177b003a98804808039eb001f98803205942c0082083b6e9000270806204b6a400d2080078b00557882ac2256b00082,
  0x60c40801ca080177b1629a4806003ef8400c6080138709447882b80800d6900bc18800ad36b24004837259400021baaf000580a71c0000c080b9030030a880240866a970001208038080037300553080940805399002868802608b2ba9000014831e0268c0007c2129e800500800f590285588048080254f0023d8801c0803ba700042080060804091000da480180801d7500602480382cce0c006408004eb0ccfcc802a32a5280134043ed000ea255a9c0052171b88001e0804043001d04801e04a7c00006081843100012c823447696400d20800d0f00f918801e06030c001a040ad8004e9b195c0028080cd3f004854802c0c01dc00060801367005878807008012d1014c58812c080013d08001b10df6b100d4080009708001f3038cf9019c0e26b0002461e3d8000808119050008c8803c78a480004208024c5079b7c80040803e0f00b64c80500c55c3f000004804c,
  0xa6709d00000880162a720c0008896ddc001208002d712e4b880040820821000bd08036080093534ab8c803e080025f073f28800a168384000c05a50400300801f6701278c804408148550004fc8004096d2c00260800049080005915aae1008e080038f01ce9c8008180fc4003c0b0c0c005e0800287078540803c06829800f60803b1b0003fc813e08020b90127e0805001e4400040034740000808037f1011d50806c08007e10299a8800c0803cd1000640851c44156801900801855030d08804a08007c90800943002265003a16c5600014043c880040080da770013f880e64d01940012084d3e70000388006080da05002ad480221f7508003035e9680002080025f0908a480940c7a4c00021f96780082080006502d36c803c064a34006c0800fd3002ea480a208000e50ae270809801b560010c9adcb80012108984000c105684009e3a90d00154,
  0x555394001c08001bb00e58c80f6778680001408038b70005f8800c086a52f000140803a097b73300000c80564424e00060083861d000320803cd9acd8000a080d81100030c80300e7ef4003ec5ea18013e0812a5100092c807808025bd0b18cc815a0811da70042a8819e080111516f8cc80fc08001cfbda1dc8008080570500029c807e08032ad06a6d880060c4b1c00a80c296c007c080023b006d8c81e01f7544023a0807bf100b1f0807413db5800221c8e340002080914f0009a080280802527009f308014080110b0019a8806011d3e8003c127550002a083158900020c800a080229d033eb8808a080068500a5b48014080338300cc74809408217e700024c800e081a97b000658803c05bb700034092628006e03c43c000608292c300028083ac2e240800320800397046604805e01ab9800322b39e404ba0801b310008d0818c43a9b8001e08000138698a4c002,
  0x851c1d00007880800805a13000a1881da118bd4011802d51c004434d80c007608000530800097427b01001a904504000a08691b50001f8805408000d308001672541f10002080139d0397c480361b3260007c080124710f848803e080214f0049ac819008e403700003c800802f84c002409a0fc00b808001a557bb5c8090148434002601a8d800dc06fea0035c08000ef2238c88262087dd490000b480ae8c9778001ec3c084000e080332f014bd0807c024f7800d8a78db8000e02782c00060a6d2000240807cf70003f880420800827001bbc804e02b618000a67608c00540800679002214809208007f70022e88052080001d080019944bbb5002a08000df6c16208122305f440030080846500062c800c080a3490004b48136083c1970003a884264bad7c0036080097700480080b0074da00036080cd81001b2c807261a29000e806468000060800097026bec8068,
  0x3f562000287b5c7001e60800ed55d62f481748cac0c002a08e5d80030102648003e1022740090082527d000124800a2946a80014c29f300040080061f25eed08060080d96d00021081c808001b1018e408158081b4f7000290804001bc30032a81d3d40014c1e23c002405a044000c3b1c1c00180812d6f000ac4804608022390029288074080032b0057d08120091df00088080233308ed40829008a6fe70000a0802808012b3121bf0803604f044007201d700001eaac76c000e08774a3000088800c03a67000be08004a300c0fc8008101cbc001e08002d71c8368801215177400ee0832e310004f8802a08002338d291c804a080006102d8e0801e24130c00b808107d10037d480320e8270026e08095e30070bc814c084e6430002148064081cd1500008481a00800f59002b4c804008006479ac1dc802a083d073000180800817d6b0010c,
  0x6d821001d6080038f230834800408008bd33db6c802c081d0230012f4803c0708ac06a00fac2c0146080cd49002620802a0800047080019107571d002a1bd95800040449700006080217d0018fc8006bbec48003608001cddaaedc800808006f10090dc801e0803463000c20800c0815f23000b08801c08189f50001b08078d1d4200014080139300b318801e08015970023bc8006174050000a07bce4003e0800de501fd608070080188500318080320800af10024dc811eaeba6000a4028a9800480802be701ffd88040248bf800560803e41051e6c810001c3a400b608003a100f79085b2117ac400960807ef1001720809643824400de841ce8002e080aa35002a54802a080f3c10016f8800c0804c0d03c93080081e86600034029b3800120237e400189b1a5c00360813d8001e0848cbb000354800c4300bc00440b8f54005a0801feb0008c88024,
  0x83c2c001015cad4001e08000e5231ea0800c0801c73006228802a0800bc300392480440873fd500014c80240804025000ee480f619ec88007c26b5c0002c036f5800e40800425003b6080a83d88f00024024e98003c0800ae523c9b0800a080610f016aac801e08005e74fc440803649b66c001e0de948001e74d24c00364a595000148261c8003008d0eb30000288004375720000e01dda400289b82840056080009738df5881ea0a473c03ba02ac00027008014991f21e0804e044dcc005c0e4ac400b417065c001e05c048004c0800d0f016f5080382371a0007202a464000a08009430bb428800c0800e872cbb90800e203a440046022bd80080049d98003a080006d5dc47480141cd93c000a443748005c125900003a080863f004c2c806e0c91d0001e0aa6cc0082,
  0x2a528035c1f00f0006a041c1c00da0802405014af881421ea71c011022759c00b408030b90004ac80f608000a702255080a20b550400520800a99970fc88188c28f18007e080078b01276480340eb4940020019a84001eca52980004080018508005c90147f1001e080136700c84c800e080285b0434f88016080074500320480060718e0003008637570000c0800c08002b3093468800e08007bb072ecc80540675bc02aa08001150674d081ac3aa87803b80800463080058100b1a9005c08033b902a4d0804c0801ab902a138802408055b70028b080120829b3d00009c800291b488001204251400060e1238000a0a7a8400540804a890158048020080457f00122c80a6080566b01d1f080c60802db50a7e44803208020a103ab20801e7b9b8c009a0800c610bded0808c08002810be38880fa0a48ec00322ec940023204a73c00cc080442300fda483388321cc000c,
  0x80560b01b954847c0800de518bb9c80602e7d5c01f2080733d000ad8800c051da0001015c840003ea3c0ac007e0800a755c700880040800fa30a4340808a0800bcf01ac34802a1c654800840800b0303f8d0803608005d1021ccc802a1800013322170805a7404b4001409608950000148058d3b624002408000a308000ad03d95d000608002872386b08020045e30001e0d6f340010080044f014094803e4b818800465cb764000e080f35b00029080dc081d55d00055881760817f35001ce4811208085ff0004c885000804bcb002228800c032890002e080010106606c802a081d3650002a080262d6b440022069ab0001a2522540012c80e18007e4e4004000a08001390ac39880720cde6c000e08036bb034748800a0802f4100195c804e082cd55000078802a1ec29400d851f24c0020080549d001edc80640800623014ba4800c08032cb00afa4803208074150002f08034,
  0x4ae40004e2c7dc4000c08000c7080013905c525003a0806cf5002418802001e818001c080114701842080260801871135a948036081d02f0000b8801608040b7016d1c804211ef6800c8080006b080013702c949005208023270d071c801403b64400240801c3300ade480164e9fa8001e08020b10e282480360823eeb0000c080140800029080004907a0d9002408013eb008b1080280800257035700805ca52d3800a0080004708001d30729790020080e56d0003b882740801b6b005ca08390125040043806cd500008c22b4000240a5a58000a89361c0002080064d5fbd60800a2c379c002006c1e4001208023830013d8800423b2600068097e6510000108004089fb6b00004880083a08680028080095504d0588078118938000e024a340024080194504973c8064080021d0283d4804a3327880114080069d0fb3b0800a2969f4000c14ab1c000208125d10001a081b408223d900106880d2,
  0x4b87780122080042d003d5480d601e31800546b7840005006c4a0000408029210d4ad8801eafb63c001295cfb8001e08007790122dc806201d428001e289414002408097a50004b480b8125ed4009608018b3148d58800c057a8000080801bd100383080420800fe90037e4806408032b302b92c802c083d381000184811231b648035a1659cc015cab315c0164041f740040081a6090017f4807e0800851007ab8804a047d640006080157f00177880300801b25030a28801c06a2c0000c5eddd8000208000a7080011b058de5001c1b58a4004408230c00220800119019f208092024bbc00d2080109300dd68800408005110122d080740edb48019c08001a323e05080480806571001260804a8768bc001e0953b00736396f3c00cc0812ff5003984803608005810250e0803010608000020bd0a4000608107db0004908018,
  0x80026900919080107710f000c0080b4dd0001508132128a9c002a040d58000e23d74c008a0817e800dc080158302ded08236937924041211f58000021ad5e4004e08001cf22e16080040800dab001de88050080dc6f000d58802808006f73faab8801208023a7022ddc80440800ac1053e9480760c603000500800e57004bd081501c93d00046046aac0044080c119001e4c8012080391d071138802204c7dc0068080143304599480340ad91c003c080074f0095c4802a08001eb03267080da55aa14001808002e308885c804c080033d0d4094803c08001a34f33148044080096b024b3c80222bc8f000786ff660009e080582700134c80cca699b406a2080050b01dc98801c08000e508000f1310bf100180247e0002c08004270d67f880180907a8001c0800959017520811ada0094000808041f9011d64801c01fe9c002a0802c570033908032085b8cb0002bc800a,
  0x8012b900ade8801808003a1003df880063960fc0078036d44002608001190800161059951000a080238f072144800c080002f080008b26eecd006e0800469009ad880a80b0318000408000b5144690803c71ee78016a083b8910002a480a04db4ac004a080ae4d003e908004080fe090013c8805a0801445071e74803c02451c007e080176320b860801e080223906933c801a080048b02ced0804207cbdc00121dfa68009a03966c0014057c640030092d4c002208224e900013880ce052d1402a601b8600480a7e220001801a7b000a6081f7ab0006cc800c08047bf02f19c80aa0805671005a88801c01fa40005c080457d000358803a3b2f2c00541673c40044034054006a42d050003679f8e40014178624004c0800c1100612c80480801fa500102c801408003b900c9f4803ab5fe48003c080aae9001140800e080397901d1f4801026cdcc001a,
  0x8026dd002850805c20c13800300c8cf8005e08032ed02fa3c805608011a1015950805211d7d4001408002b37599ac802808007f704d24484860800067042a6880260801583004ad4800a42c348000608001af01ac9480560840421000230805e6a6674013e0826ab9000288838401d7f000380832f390001a080040b61180062ae653c000436327c000809b4bc000c080207d0aa7d4800608005cf00e2b8803c080006d04f7e0801602948400141e3d4c002e08005bf4990b080a41e1168011e5df2c4006808078e500596c8024080025703759480284b957c00020800295bb3280802a05d1540006086fd5500002080365a545c009c38f68c00480807f4b0001f480360a7980000a080003b08000473896650060080c0bb0092f4800e080599f00f89080e208004ff058b2480f2082a4c1000088800a08069df0054fc8092100001f29933081f8084aff300004083cc080050300b9688010,
  0x8006a1466a3480740800283017e9480dc08001c101d39480020c2c30001608108df0001ec8018b9e46400540eab3400b6060e20003c03dcb8001c4491300012080774b0032dc806e08016c3008ed080580801b4f006000801a08001cf02c8248240082214d0009ec8282080cc1d000428826417b780001e10cb4400900809f8f00070c802e08001c103bfb8803008fa34b00001880560afb44001008fe707000024810408135c500025c803c07decc001ca64e8c002a080127d00e31080060473c4001208054df012c608024080035b08003f100abd9004e116d3c0048080042500c29480ae08003c730de908090553530006602d2dc0026081313b0024c880482d506801a429f980039639f3740024a88da4002209187cf00004880120801e4d131a3c80123292800006080006114ce44803008000a744aa448092a45fd000340309a80014080bfe30013608028,
  0x20adc4002e080ac150014b8803e080025f06a0cc804e083d05b000040800a450e64002a080018507c12880020e638c001008001eb008904803801f2bc0148080177b0a11fc80c008007eb00a164806808016af0059bc801008001250800373023bed0042080007156acc080260837a1d00005c800ad66260002c080015d080033b018aa9000a08048310029ac8044086c9290000648030a757bc000608001b1045e00804e04e5140010193e9c00c208009350045408010484b6000ba0800b11150f0c8096194d00000e0808963000704822208041090016a0852cc9496800b60800aed01cbec8018adeed40022080c4a50033a880360800cfb023d3c803008041590185c4800c0800af310e5c48056076588006a1418040018076b6c00560951380040035e68000608004070218dc80240bf96400200819d650000ec8078080077306fa2480300800b5100a1cc804824cf8c005a35f7800106,
  0x819063000a2880180de278003608000e9390adc80640215dc004a080100f0299308070080010f080025906d3b101ac080a17500c30881de080084176ed14817608056890013f0803009555f7000010801608b2033000024809c0801d4b02db04802070cf9400640801bc50043a4803e14f3380082c1e7bc004a3086b0005208002a576229483143b068400c008007f70111ac801625c2480066080098925a0c4801a08f42c5000028801cd8a38000360aaf7c0078082e16b00011481aa080004908000c70415b1008c0a9d480084080281b001270800a08038c90313bc801404360c01da7f2040006c083e839000068801202123c009a0802135121230809c08169f1001c98800c080154300534080602572800020080026b080061100d341004e080281f0018948054080c1490046f4801c082a4fd00012c801208014cb074b208086085a6f500002c8166968fe8025a05467c00460409f80434080010d5b2d608036,
  0x21294004409a1a55000014802808013eb003354801808012b3091a1c80180801bd90064ec8042080041907da48804e0800dc900176480620800b57008d68801c0de2d00006b7518400602a10d402240ce3b400ba08020e3011b78801202a4fc0028042bdc00023f8dd0004e05f0a4002e080786d00ee68801e080180707f7348054770544001206a95000180806d9301e6008006080085d0124bc801203add000960806f7d01f0148024080892700156c80e6081c52900013080c6072274003008410ef0000dc838e08006ad609d9880de1ac754021c080029311e13481b60800b473d6788804476ebe00048080055109c4f0800a081a4a7000f3c808a08002ef0501d8803208006a1037394800c08001fdcfae0480720835177000058806c0805cc9000a10801c0800641023e3880180c71b80018160b78003214c854003408000532ba82c80180bd2c400084221640012,
  0x80195b13ba008304081752b0022f881ce0e4c0c004401d914005a08001cf010c60808a06b38c000c080028d05e424804c44a1bc002c0800f59026fec800c0806cf500025c8030080116f000d4c801634c4a000a808129470007b08060081afe30001b083f82fede000301cd600001c5c8398001e02ced4005008a3d9b00008c807608024af000c008068080f1070006108012080010f02a29c801c051d440002766790001808010930019608042118ab4006608000c7019750801017c2b0003627c024004202f640016408003e50101d880c6048ff40198080121f00a0b48084164ac400460805a770081788006080080f1047b4804808001b108006170163150018080334100678c802408000d36e652c8020d50094005a02cf200046080026508002f9006e1d01e8036b3c021c02e7840198917ffc00ac35280c001808028bd0397148090081f0930001ec8018,
  0x5b52d0000c08002ef023fb880320800a63017524801e080d8110032188028215e9800440800083023440812c080a2130003688516080044500df6c81bc03a0e4002e08f02fb000018803c04485000120800c7304f20c809e080163d225bf08030080a6f1005d508040080003d05f3d0800208025ab00c2d4802e080015b00cf30800808001e700a9c08022031d7c002408009eb005994803c08025f7008e8c804208000890238f8804208005e700e66481040a33cc01fe080080502ae90806603b96c007e080068301da08803c080c06d0002b0805e082600f00039c8020083af210000a4804c08016af044fac80c60826f35000570800605a18c00260804c73000a4880dc080158f02004083e603dc34000c023cd40012cb1b78006408000975f433080480af4a000086f24d000042011c80018056418002a08104b300120c80304d53ec006e153668000a22745400380817ee1000b448042,
  0x815e590002ac800c080112d00858c800e080474b0068c8801e08029d5047674806a0800bc31f6f68809e85efdc00301ad254000a0800737108d08801e0383c400a23196f80080086df8003abe6ca401880804e5f0017fc80cc081251d000874813002e9bc011008042e302669c818a0803bd10015a8810e08065a500411c810a0d8b0801480800fb3002c2880c008000a708000c7028ed9005a453d8c002c08033350007fc802e08003fd2bf3e0800e08000a301e7c4801caa8e3c002428fd4c000208002dd194b00800c01f208004c083c97100009080860800c0700f364803001b27400181208d40130022314028e0fab4800ce080902500c4b4823452a474015a03af80021e01d36c003a0800119080024b08d03100180874cd1000060802a0c642c0032080de7d0017088040080025704a3b8805402c7c000080804f7b00ff508028085fd910001e0801e3fe094002a,
  0x809f530052b880fa2cf3ac021e080232f001718807814ecd800226772d400200820dc0034167fdc041c7c2164000684df2800a0080020b09e3b8808c4e0110009a08021490013d4802408000ef08002410d71cd00180803d1f06033c8012a512000026080006708003f1054bb5001c3ec1fc002008152a50015f480a022e78c00260800d0301ee9080240804bf1002db88018080028108003d70122a9005e7c1de4002408018eb0b43e48014095a7c00545bd03c000649ebc8008209e7f1900000c804208349000320817cb700010c8154019b9c017c03b71401c208007cd00fbc8809c08016b5009830806408005b301abf880026b8edc00a8080fbb7001dec81a208037f7009f3081fa080224f000cdc80240800fef2b495480542c1d4c00a64c3380002c5b48d8002e080007f045eac8032080115f01ef28801e26d25c003a73fa88001e0800c9107b5948108,
  0x8838f70000e880ba08022e5005864807608005511e12a8804208026d500186c806008007d30a34f480300808a5f00f93c818c080089f024174803e0800301d86cb0804695cbbc004407be8c00dc64523402e40807507000dcc805e0804c0700a2c080b6088548900001c81aa020080000a11fdb4005003398c001611dba00050080002507e8008012080543701084c80cc08000d3a9093c805a5b11b001fc08016070171a8803c080657d0224a080200800647004ca0806002102000cc08000df2f3308802e0803daf012f84803008009e3007344802a0fff78007808059450003488036080f3050026dc840e08001c900fc00801e22a06400320803341075fe08058080030510a310806808005b31a06e08004020cb8008608033a3003e0c8042248918002e08001eb08001fd023c7d00084fbd1c001e080421f0035608096831064005808011ef155f7c813a08018430191f0804c087297700016880144da0d0000c,
  0x8019310086b88006080061701b7d4800e05b24000a62d051c002408000970560f4801808006851323e48014080242900074c80fa607c200042080006708000ef100735006c08018d1184794803c08176810019ec800608051df000900800808007eb00a250800a0804db3037e84800208003b33feb888076080043f0221f4802a08d0b61000048807801cba8002411b3e0003c080521f00f34880900eae58000635b1dc04feb80bc0007e080118308bb5481c8080a7fb0008ac806208001190371f0801008020110189308024049368003e0803b53027b54801207c1c8003ccfc0b0000a08001af0182f4807a0800685728c78808a08016eb14ed6c800a056f40000c080130d009af8808008009f70b4cf8801e19c1840048080628300559480d20ae298b0000088106b2cc74001a01d8a80004080789501971080fe149f5c004208039ef00a33080a808134050000e081aa080358104e694804c080860f0035f48086,
  0x4c7a7c004608ddcd7000060812601dbbc02120800827ca1b7080700800b9b008d90802a045324000608001510bdf90807208005d541918480e62ff4800064056e38002a122574000608000b3050d4881920800de5082dc4801407363c001220f4b8003408001cf00a680801401ae58001e94a56c00062ba990003cb8a158002210000672d5f0480123f3630003201fd24000c169f6c003c080041b0083d480880c9654003260093800cc0802e790049f0827c3dc67803a20806b9f00056c80ca0448e0000c4a9c580044080085329cd40807c37fd88001e0f58a400060800071061f8080300802803015de0802007a26000164f287c00062dc22800181d2d5800140800bb78297b080160806943006eac80f6096ac8002a02979c0006180ac800140801a0305abf08010080003519e4508054,
  0x80027700868080040800be946b7f88062080176300f8d4801e080095f00291880121469840024d54934010208013432aa0e880060823e2700010c8028080183703dadc862406983400de05c5c8007408023950077c08060646100009a02aec40002080005308000c7043b990018184738001e08fa4c004c1d5344006e097e1bd000028805a080074b28283c80160592f80002344ccc005a06cf10001e080232900633480460800083080029502e63900120800a930a9b9c80620806a370012208048032930002e0800fd90393e4805a08015c1254d0080de03ea6c00e6088fcf900002882700809b930017d8802e08004cf39c114806236d438021625379c015cc661b400b808000530f6fb4809e0cb0f8001208044090003d480280802a6504d634804e0801e07021d38802a080baa30010a4804e08016ed1ae8a8801e48f024002408009057f20848134080011b6d2cbc8042ad2a980006,
  0x8008533e9c10809c0878af7000048805c0806ebf008c00809008096a1001160810808032ad0035f0828e952e0401aa92a560001006a140001214badc002a1c5b58006c08002930065d0803e08063410018bc800401d6940002a576e800162f816400060804553042510802c08012bf00b21880280801c090037f88030080699700061880260800d2d01c7cc8028100002f06d584802c0800fbb0af10c802815a1dc0048020de400140800a758ae7bc81de08000fb0178b0862470b438002c08022bd00c910802a080078d11b0348082080051701e9d880540800d81089730800608020770041dc80442dd3e400049762540042199e900048080015b080028305f821005c08000d3177f58803008000ad06a3d88028080062f0110588014037910004e080281b0907dc8022081bf130008108008114fe000220801a510046bc80bc8705d4001e0800e8f236af880d89e724800160804ded03f4448026,
  0x8fb281000034800c080402b0020ec807608040a30020e8833e08004e115bb7c804e8ce9c000160801a89000dbc800c0800b510b86ec801e08015cd054cc0802408003470900d880180803d7b03985880600800cf7078618802c46df50001008028db0008708068080556301ea40801c080599f006f48810408000b5080028309b0810264165038004c0800a31954de08108080037108c6d081c8333d8000200298c0001c080269b098058802c12bbd000182ce28000c40804b0b000dc8801804d868003808000a30e8858805a08013f9002a64806008069b5003b9c81fc0800d5500acd4801e0630f00092080227f0009ac80601983f400840658b40010080602f020e74837408043f9004274809408004c1558ffc80803ae41c000408152a1001584805c0800089080016f038e550010083497900021c805c0211e400c608007274fb19082340340d8001c080146b01b090804e0800db73a5f0c80660800ce30ee96880300807741005988800c,
  0xbb24400b208000e5014e98800c026fd000a4080034708003fd0051290010088ce810000488054084be2d0000608032027adc008408000e5017c3c800a082238b0001e080a8080337900363080f2532d0c0384080187d040e3480041794fc004208099e500070880200804e4f005e2880947390b00048080016f02262080060803437083a0c806606f01800360800eb923facc801e1a7d20001e0800f5b086ab4800805f27c0012080040f009dd080160630fc0024080159b019fd4812646d0100254085ef2500023880cc0f6af0002a0812efb00133c80220803b53001e18802a08007cd01cc14803c0f43bc007a082e62d00006880ca080297508e7dc80240800815597edc803c08000350f33cc801208004c1017fa08054510be8001a080009d08000df634e8d004008003df009c6c8008c3a3fc007013d4e400c810426402640805a4d00101c800429ed1c001e82819801a61b18040048,
  0x80061f0040bc805c081cbdf00033480c00804969003814800a081fbeb0013f880240800aab014c70802c35d728004c1a3940010a0862c2f00002c800608025bd00122080a208037a9003524807608152b700339080c80222e0007c0814917000978803ca9e9f000a809fd2000120806c8f0095c4802a080022d027d6880240c31200014080c7cf000358801802aad80012168dac00d202ddc00090080658f0007a0861236b64400701ac9940018080134f045b7c8006d5462000480349500026101abc00667d1548005a080586d000c74801608002c5008538806808001cd544e38827008007c96016a88028080064102f928800c080170903744080541cb738003c0803cdd0007e08002290d74000a34c1280066113a0c00020806ee3000248807e080405d000c1c8040081d5db000534805a08000470cf67880a408008f561334083240d3b28002408015170057108042,
  0x8097dc000c0bdde4009602f120001c2a43f8000e080b40d0006d4800a08040eb0009788026036574001208004492796988024083a279000380801e08020a106173c803c36393400cc0d3b04017e080050301c368833c035dc00090080269f010aa08188080080f033f5080f4084b65b0002b8800c08000350b4e10802c01eb9800580800f7f02d6a8802a02b8b4003608e55df000018800c080060709669080800916161000010806a80319c020603bd10001e080050902589480060801ee3000e08800a080098903e58c801a07e8c0007e08024df0203b480300804fff000c8c800a0800053080006502b83100202eab30000c0287180042080d20d000bec81080800269006f948094080052f00936c81800801bc5000fcc80c24d85e803400800a611034e880120965c400182dfb4c00480800a390024b480380800959041b04808e55d028000808167890001188012d039840028,
  0xb137c0214080d7a70015cc8122243e48004602c9ac000e08002ef539f5080760abfb4002a080033b0250b0810a081ab43001144802205af180086023614002e036c3001c80824f890001e0805404cb4800ae12dca40138be9344001414ca44005e0e8de8000ec348640042080597b00087880280800fa3026e98806811e0d8000c080038b5974f0800408024b5017ad88044174320009c0800fa1039428817408004e1025d00825008002330083a080f0080021d0800565007c81001a0851b4009601a1a0009c08000530800641047a09406c01e4d00016d586c400360814dcd0000d8800e08197bd00041c806008a912100001c80100809b77002ff481680800d1f5b8c6c81d00fdb04004604a280000c023b68002c5f42b000d808029e302c420800408009fd0033788054d33cb0003c3929b8006e08556400040801d4b0046d48038,
  0xb61b10018e0800139018f44800a081073f00012080243f256800609df3c800200c525800c60801a23000d3480c0122c0c022e0800f4d008cf0808208017f500dc1480200c79cc002e085b2c70000308014189b68003408000e5011d00804408010f3103a1882a0080529d00084880ae029a4c00b208006a1005148800609bd7a100000c801ec31fb0006008000950778b081500801a690b80b080c239a57400120800e57051b6880160816f9f0000fc80260800251009d70801e0806817006b2c8028081589f0025d480f008011a1012b3481e8080de6d0010cc81c002202c00240a66d4002608000534295e0801c08007db11e158800c3a2ed0005c0abf0803d00802e7f080688803c0db9c0002a094884003216b158006c6de6b0010e023dac0102080023335c17080040375a800480802e79002448803c08017270013808012080050300399c806e03dd80007e,
  0x8001371934b0800a0800115080028d00e70d00cc0801c27017934804808009f70e034c80080821fc10000c4802e04bb8800681780e800ee080952100030c803e087ac000c40800c9508ef3880a20800529009d44802c08039dd00202480a8080702700679c801208006df23caf8800a64a064000802eb340004081434b000714801e080006508000bf0ee441006e0800f6b0021f48012362cc00036086cae50000348040080090504740c80660801669247ea882100800805002a788402087048900002480ba080023302cb508014080d7b30002a880360fd8440006080c5ef00523080b2080022d02382c800e08038570052908030035e300012448d3c0066080977f000c8080d68d7224001208001fd063ff0801a0469ac0046080004f080021d2874310006080382100237c8068080134900425c8048c04e8c00c624d688003c07d980002208007f7006b64803e058dc00042043bac001e08000b508001750acd01017e0803059000954817a,
  0x800b9b00561480541000053218264801e035ef0000c047618005e08087a900042c80182546ac0012029ec8008c28cb700066080252700186480840806731006d64810e8e1260005e021c24044c083902500016c801e4dc5f000640749e8006808013690066c8802e0226ec02960800b2d0097908028080051504c0e0805c080763d01bae8801c08833990000f08020758210000a080059502ee24801e081a1730016e0812c03e088000c025f500104159238005e08780770000848036054c00002608003470047a4803055f2ac00a201c07000225ac3e40042036a38001e5681dc0008080d6e1000a2480be0800049031f8081920803feb00a44c80120807aed0185e8801a0926fcd000044801e2eb8f800120800185147b44803c0213740042959a08055c08001c102c1f08062050e54002402710c009c0855ca5000154804e,
  0x80599901f31c81a457fe240016080008b045ba080c60805383012c24801e0807d770085f880020808353000f8c801c0802ac501c2248006080090511cd908012222fe4008c08024f7002984829a080085f22c5a080400af1a000440a9e9800340800ddb2c2c50800c080040f0076f8804202178c00180804a0f008b5c800e0800581041d2880cc0805c390246708156081ab7900059c8054a56854003625f0f000121fe2bc007c0802c35001494801e08000490e0d18801e02c0ac008a5f56380006081c771001d1c80421e3288001208001cf7e4404810a67df0002220298b400060849f5d0000508028280aa0000e59826400884798d4002a13d0a0001e6aad54003031176c040823fd6c016a0800137018320801e2b6e14000408103a30012e4802a080003b08000d308df19005a089e1670000b480f8295b4c005207b48000182388f0000e,
  0x80062f0a9de08004859f98002402a810006608004b100b2d4801e0802beb007c388072071424002c0b82ec000c08db99100001480b2228cf0002008055ed00091080400800a970358b0801e220374000e0dda98001e071c9c00d208043a50119d880825c6d2403624eb75000b88d882001be0801c730114bc8022080f79100012080320272e4001e8acc40004c080025f00e988802c0a13f000a6d4cd840044cc82b400120800a4902708880e403835000228d59ac0006080002f08004c70b85c1402a08000c708000df09fe3500f005a30c00260874c0017e080857b00065480140804eb500e02480341176e4003e0831279000098802846288800420ab50401c4083c1c900025482c4028dd4022e0825fb1000098804874a6f8001c21e070005008001019d8d90802e08385b100048c805a0802737003300803ca9dd18013a,
  0x8000df012f78801a0800059382e4480047685c40006080357b000870801805b3e0000e4c4cec00400258cc00120802383126060803009e8800002086b64007608010c90038d0800c2233c8006c08029d5030ea08330080064d0041408056080085f0934cc80220803103006e1080ea080155f00bb8c828e05cbe000020800edb0022cc8024031bdc000c0b050c003401bc6c0092080335f0023f080282c68200014084508003608021410080148006080094f8eaf8080160801727192b64804406a4b40072226558022203442c006608012b30027e880280802519006df8804808008c30272e88042080001f08002a10994bd008c084b18500008c8066080243d001070801c08004a908005110057a900081719680060759628035808181f9000438800e0f965c00a808050c90004dc82be08002f900af70804608007f7008cc48072083d80d0001808002080521b02240c8028080b37d00030c8026,
  0x8001af0c2470803c034b9800c60a8644000a08019ab019818800e7f210c00baa42648002801af88005c0800a39026f208028021b10004a77f20c0006100002968f150802208003c700455480140803e63005ccc81e4080008b08001eb0359ad015e0a6b4002d00800425009320813c08006fb0253f880cc0805111034050815608001b1080041901b9cd004e02bf380138080055101ed9880840800337afd910803c080276d0010f8800878a438005a080062f00760c8018cdc28c004e0801a890017c880304ad5f8000464a760004e04965c003807039c007c08973c0044082396b00024480fc0802c77004fdc8390080033b0a08dc802e06d5600284080696b0004e881da057dcc00aec6aaf8005208778c00240800b030c132c8012083df2d000228807a0490340016053508000808007ed0088b8802208003b921270c805a723b10001e08038d502cafc801e,
  0x36329400120800bcf010de88006080a10b000a44805601d870000a267b4c0006029e50003e5d559c00ac085b51f00009c8026080008908000ad28f3f1002408510bf0000588084a9376003f4048c48034408000df5968f0805a08011590037348006080023b4251b0804e01a4d4001c0802eb100378c80b6036770001008006f10f67b0803cb0ef380014080132d003cb0802e07680c0026080060d00371880e205b9d4000208006fd031d8080be0806647003cb480500801591004dbc801e225d5800300812d910014d88016080028105553c804e0811fe30006008050080015101012080100800a6fd6fd40800e080069d00796c80dc3b0f0403ba08e239900004880b608368090004fc822c026e4401800800503014ebc805a081d9cb000180807808057c5007110802cce7998008408000c1080010d06ec31007c9a318800140800133041ad0802408000ad08001a503d92900160800a3d0083348006089100d0000308020,
  0x80caed001b6c806606ca38018c080022d650d9080149674c8003c02731000783bfe000004080395b0020e880260835c930003d48046080001708000c71960e10030092dc001c411ac38008e08002230369e480560806109002fb0808808020290125a08104026a0801680b117800ee0800593017d9c810a0819117000188827608001d3066f1480060800335249ca08028080349d00b010801484df18000a3b058c001a080021d0c3fa08028080059f029c70801e08039a1000d5c81520815d4900017080280800251214e608002080013701acfc826e08008f517b0808044085ddfd00002880040800101058ad08248b25d60005e0802485021edc8042735a2000600800a5700afe0806e03313c031008166c10005c480920800bdd3110c08028080061f9a13d0804a42e504000c08164a10015f4800a080092b11b6b0801408168490000c88016080067f0b900480060772b000b0096a30010805bba0006a,
  0x8001670296ec800a11e80000120883bc00bc08016c30028dc8036141fe8001e0867ff90001c4807c78213c005c08093e50036748148080eacb0001ec809c5ba274000e080018d080061700c71901da080477100733482560800ac10016f88014087fea10000a080584e1f50002a080055700a80c801e080008309bfa0801e08005b3033c84804802a024002605bd380022080030500a2cc802c081d84b0000a480820802ccb002ef880b0061fe8014a0517c40178080003d21a8cc8012080016101722080380822cd300007080820800cbb0aaea480ae08001370231f0809008018350042f0808a0800e1d0016bc806e080007f26c8c0801e0b84d4002a0811c3b001150804c411a98000611937c0170080050b00406c834808227ff0009bc80dc0a0548f00000c81ac0819e1d00026c800a0800b990e57b880187f23d8000808045c7000fb88042080a855000214800c04e0d4007c1aea7c006c080028d008f04806c,
  0x8004ff067b60800e08728b100004c802808042190030cc8032080247f001e708012080b76d006904803c2e1a04030008020890d8acc81800801a6b034f7c80420813f55000190802209d734001e75cff0003608000530aeef4800e081f421000178801e0ad8b4006417f66401340339dc02c404b96400700825f15000654800e01c91800b80815d930029e88090080051b00a248807837c4e800a209deb4100000c80080811c17000a24801c0800c95017cdc80120807b3b0010c8800c05f9100036029d6c00240de15c000e08017630012a080420800e6b00b284801e2bf160003408017a5000b28803c14700000383659500040080bb6100045080f0081d3dd00111080a84cc02003e08450e0001e08004bd00311c801002e0d400029a6640010251cfdc039408008bf071cf48012c74910006c080045d01eac88020080307900ea9880280800a1f13e0a8807a,
  0x44d44003a08007bb3d8750806608017f500282c802608143690003b8800c14e1c000fa049dac002408001c90087b4811a08006410104d080202e1d7000f4080163909f34880420c605400084aa364004608003b3037098800c8d5d3000fe080ada5000a84826408067cd00080c80c016a6cc03c6c43be0002408000c5080011b0198b9006a18dbfc00540358bc0042080328d001c988008082a6d700047880063236a400461fc1d000240802bcd05d138800e080c383006a9c800a08000c70d49588012080229d000bdc8006c0010800200800c9d00c3c8802a53c074001c4f833c001e020580002a1d891400960ab30000783f8df0003008002573734d08072af96d4006c62bbfc030c0572ac0200080032b133f0480280fea6c0090456e64000207f198000a0800511007134802a080006104c200800c0279180024,
  0x800fe900ecd880242677900078080005305b000803408002a515f888801e08006495cecd4800c093a54300000c80260800fd3283b88810e081557d00303481260a04cc100001082100801c27014d1080d00800805002fd0808a73b2f400cc022404005c2abe7c00b2b98428007e08019db0092ac81be1ab270001c080571f018f4881740801a2f0015f0806210cc1c003001fb44001e08001610194b080120800869005aec8016080006108002d70459c100127cf2b4001809c746100000c80300800eb711c31c8054b6e1ac0128080d4e7002c748084792be4050a0837f07000268804808673c9000098807e080155f00a424813eaf2d70006639efa4006404f524000c08574c001a04e7300028056dc0000c3cb1a800482e0e48000669ab6c00540197f400420d3ce0001408028bb02cd6880700800e7d290fb8806c080015b00c600803c0272280092,
  0x801e49006a1c80700514ec0042080d823003390800204f00c00300ed2ec00520800095080015d01ba6900b63d47f4001808464400420b50b67000008802221855c001803bf9400060805707008e388024080dbb90033008072080039702967c81b0080016f033a2c802c0800595109724801c412e24001e081d377000570800c0802ac50014588014420530000a0ea2ac0018083421d0000cc800e4843f003000809581001a90818a6307d40092080062f006dd8806c080018d023fc080064860dc002208000c1080010706bf7100cc08003e5bf57b8801a7cbfd400280800259080026500edcd00b408108950014ac80740800e170029848186080337300699880fa080c7f900617480ae07e4f800de08210b30007bc80365af300005008004b11b54a0814e089d43f00006c80f603bef801e80800fbb003308809408000c5839820801e080016103f08480083d7794002a08061b5000dc08018927af0006c,
  0x4d77c009c084712900024480460809271001fe080184c7d30003c080020b1e5da880961ccd4c007e081080500069080262844dc0016080092308c89880140811c9b003070803434e16800320800a3d023e54804808008510041d4802410ab1c025c0211d4026a08015371023c0841c0820db50005d8800a1e95f4000e0800e5d09d2e8804816f058007008018ad0a8dc8806208001d3012034802a15deb0002e02589c00140802c0900121c804808023ef035624800c08025e1000a94802e08028d501438880180802ecd0005888014080d979000a70804662b44c00260800c7700c878803a08033cb017904805a0809c3500051081100800d030505f080042e1e380060080830b005208803e01d6e4008803105c0056080c691002b108018027c20003457bef8004e19d25c000c288b4c00a433d5dc01f011466c03aa0800a4902e0d88042081f07f0000c48198,
  0x8020fb0029c480f64416f004640803445006938823e0810c1f004fbc8084080011b059484800c73998c000608000a30443a080320217240034080a7930004ec80441b4fac002208007ed0030d8800608633f5000024802008008dd006874803c02caec002a77ced00030082295100037080180675a0005a455d7400721419380022080033b75009c8030080909b0016bc80487f71cc00260802e3f0390f880a2020554004e316f280016080022d05844c81b8d4c98c001e080059f00df90807e08016130183f485a42e1d84006003668400140800eb1006e8480be20e9980002080637d0033a4800a0802a4f014370808608025b102dfec80400806d25007efc803c0801efd0973a4801a98d8a800409d76880066080003b4a804480020826d610000988058381fa800a20800b9303eb1480ce0800ef906fbc880be9ada9c00980804e4f0051a4803c053ee40018,
  0x8032c9000888806c189e1000300808eff000c3080c2080014b00b7a480a8080444b001f9c802e08000130fa980802c08012790251a880063ac75c00840814099000244809a5c6ee0003008004cd0de1808020080af6d0001c0800408018b9003d3880240800c0b11f730800e9d74c4006a08003ad036900803204bca40054080357d048f5c800c08008f901129c80780802e39029fcc8070a9a9dc001408019db01f0fc80d00801c19001a7c860e02ff08015c083ebbd0000b08034080033b0c57d8805408004450128a080440272d800600800e3b001e5880340800d015585708026507a040088a08b04004e0800551096a38800c080024b0b7d20801e080025712d4c480ba5f7210001836dd40008c080206512863880400802da10111a8807a082657900079480a20802fab02ef10805a08070cf01909c802e0a53600018080038f017010800608002c509393c800e080896300f8a8805807000800bc081192f0003a081d2,
  0x8231c5000aec84940807e7900212c800a16b1f80008026698000a08005cf003324802a166530003605073c007e,
]

theorem S0 : RSFrame.seg 52065463000000 52065463997062 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004114514511505455154555155545554554515554515555555555515514454515555555555554545505145515554514554515514555515154514515515554555515515554554555515554555515555555555555554555555515554554514554515155555545515515554155555555555555555555555555555514555555555555555555555555555555555155555554555555555555555515555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065462991808 0x0 D0 7554 = true := by decide +kernel

theorem F : RSFrame.finOK 52065463000000 52065464000000 52065463997062 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004114514511505455154555155545554554515554515555555555515514454515555555555554545505145515554514554515514555515154514515515554555515515554554555515554555515555555555555554555555515554554514554515155555545515515554155555555555555555555555555555514555555555555555555555555555555555155555554555555555555555515555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065463 * 1000000 ≤ n → n < 52065464 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065463000000 52065462991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065463 <= b) (hhi : b < 52065464) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065463 52065464 RSData.cov b hb hlo hhi
