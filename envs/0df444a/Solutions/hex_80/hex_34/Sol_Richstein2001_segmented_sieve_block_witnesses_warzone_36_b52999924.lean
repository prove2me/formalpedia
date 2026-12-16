-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999924
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:16:50.835484+00:00
-- url     : https://prove2.me/submissions/14c4caa7-d7d9-41b9-995d-72ea4ab0580b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999924. Every even n in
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
  0x595ef800300257c8008a081663700026c808208001a301563080ae47a27c003c080004f08000ef0bb86d006280f5d8002a0c9c940012080004f080006b04a541000a0af83c0008078794001c0c864c008447e71c00260805d4700457080040977095000018802008006c525a4e8806a09e6c400ae0801cb70b3a4880861ecd9c01bc083b6cb00039480e8043e3c00e604d858004c080275f045060802a3e5d4c001208008ad08008e100232901ce080130d000e9480742d6e840160081692b0003fc831408023950019e4801008081bb00df1480803c1d140046093f6a300003080080800683006040803a080701f002a0c8024083e81f000414802c02480c002a228ff8001c080463901a76080560621dc004209d85000123dbde4005208082f900b92880540808800036098694005a0802e0103e1608098087370001208a23f100002c80de080017b08002f505c531162c,
  0x8030cb056cc8801036e868000e2478340076b66010000801a9000016080008998f22c80a804499401f8080100f0055a48038080041b34a04480120800ef902590080180800dab004910805a1de00400120856a170000c8806402e950005c1cb028005a41c1bc06ae080093501661880c0a1ee68003a0800b4700141c803225739000280800f17544bc0801e23a8940006080088300a87880663e2e84000c09102d50000548012080075153bbf08014081516100048880220800083040674801a048df000120800b7b15caf480dc1eac5c0042080c7ff00045080f00800335037710803008003a124ed908078080009722cec0805cb0591800606b7bc8008e080005308000595d9c6d007a01cb68000a0cff0c00748861d4001608005a7807ed08008082780001611643c010a025b40004c08042970028f882ba0fde5c00fa04bcc0023c,
  0x7d7aa800300811ba50041a8800440101000320804fb7030394800a573a08004210775400180ddf1c00060800f7f01f18880360811ae5000b1c80660800f6b001f2080681ac1500010087019f00015080a40801afb15fc68804008008e90144488048080027708002a50427f900ec0800167041b4081800813fb700044080580800a9700fd508006080438b0080c480603c237c013e217f3800de08003730a10648006135d80002c080074f0039c880300800f2500315880a6080ae9d0082bc80f208004fd00a528806418fc9000f8460ea0004c084fe8f0002e8800e13ee2c00060800d2d00e5a080820afe54010808e7dc012e087e2090000508084461bd802ec087f7630000f0811a0800f070033e48020342e8c00180909db900002c8006080c181002d20804011a2a000240801db301de6880144ed3f001a8080015d377a6081bc0818cfb0001c8801ac1fc54005a080130d0027808024,
  0x820b970002a8806c08006c50de5c0804c081f787001008800607eaa400121fff98003808005ad0ae2f8815a080105115435c81043d5e3c031008023ad00444c803830625400123bd68800ae0829ef300007c801e08003d1015f808088080015108004c1012c91003c133cf80054080eee1003ff0808408000530396d8833026e698000279b0c4003a056130001e093538300003c80188e6164002ca05634005a08050a1014c7880900800455003b48802a0323240018b54f6c005a1d9c6000b40808ddf002338800a0800a994f2f2480023877a0007c2b309800ce69161c00360803db50393e08028027d50006c37a2c8001259e764003210be90051602f0ec02fa0800a9304cc3080460838ac1000084801a038bd0004620000076e3304c0120801069001da08036080348106c7a480120806c19001b30803007b510004808009a90306608014,
  0x80c2930001fc801c0805eb7000474801e080006b0477c0804e08036f700075c808608002c501955881d4d621d00220080058f002e50808a1f8f54000208031450008d8801008009070212288014081e3ef00019080a80801c4b00250080ae080e983001364815a0800a67096b1080181335c000321c7fd400a64acbb0007a073294025c02a05400060888d8002a0b4d7400140801cb50052ac804cbaab0c00380800f070076c48042a555f000840807aa10007e8800a097b88900000c80480809caf0003b4802605b348042015a9580156080277f00d96c8082080004908000532e18c90048080187d0bc208807e09c2f40018081b2a5000ad480300802fa504df948068082090f0006ec80040802ce90780e4802a022ce0003208015370016e480b22587680114432f9001a4163d880086592e7c00241fcbf40042020ad00022266eec0018080125f03fabc8002,
  0x806b0f005aa480be230358000838477800c4583c5000383179800118551bb0006e2551040166617fe80020080094f001ca880540587c0000ab2c74c00780979ea500000c800c080005908004191054150108080484700510c802c4fe2440048289024016c08001cf571104815808022e1000a4c805acacfd0017208165ef001c4480a20806fe9000438800c68883000320845fef00003480100801a0300275480f608004d501df408032080004f080006d123c05006008004ff00346c80d60aa67003e6084281b0001b480280bd1bc002608005fb003368800a0800d4f26864480081fcd7400067bc90800f408000591455308090a38e700008329ec0017e03252c014c71376401dad67a38002217ced4004e0800c7392a2e8801e080002b08000610bb56d00ae08004bd4a4180801a080491f02344c800c2224e40028080e25b0010bc80d490496402c4,
  0x837ca500079080160800065098ea4802c080770500719c801801cf64000404fadc0012080127d00b310804e08098150036fc805a08010910326a08050362bc000e808001cf0a2d50803e0807e3500e46484a431165403600803c6504b6bc800a08003a90c9df8803808003d7005b188034080035f0edd80804e083b0770001a4801801c22400d863f09c00120db4e0000c08368290000788026080132d0adbfc80222ac618001409efb000060808e0100f5bc801e3a68c8000616daf401900805e8b00104480501821f40144080011b38a03480840c0e2c001208124910024f8830c0e3f500082080010127c60c803608010af0015c080e41f82b80054080017f7f9e90807230396c001e08003130189308090080045d01f650807807bba0000c101838000e189f04003c1fdb9400820c13b000481cbf600140080025900ad20804608006f103a2b48068,
  0x3a3f8006008010f10d89488018080036d066168807e0800ffd07701c80500803b45002aac8438c64d0c006a08000e3076668803cbb49d00056080033b0b24e4803a080004712693080e6080145902746c80a208007f71c3b80806608028c1000934801014d15c00a408fb3401ec080075556c98480102d353400080801dd707426480104b606c001219ce0000600204c0001808013d9175290800c0d8bb80054080038fc1419080d25d53dc011c40eb44001608006b9018888802408001f306cc00800209c794001620de7000448738a8002a06ae1c032e08000bf017d4882c008006850bb08880300580e8008208001eb080069d007e55001208a85c30000308006080164526405480aa0801c190063d081900800f59022ad08150022470001402064800120800773002704800a41e770000c080012505a8e8809e080015108c444800c01a0a4007808105230050148012,
  0x1651cc001608008bf0acd4080062a2a24008a080025906bca0818c45b0880080080b6b1001bb881b601aa2c00dc08008bd1728fc8050452b6c002a7a423003c6085875d00027480a66443e800260802b27000b24801616746000260800fa76119fc8064080319100ac2c8012bd3cd8000c082b225000090800848ea4000ae08003f50164fc801c0801bd702df84801e0801777150cf080440801a2d0043a8806c01b19004f8a830e0002207ad0c000608004b1d95210801208011a7002a548018080025f0db564804816a874003008cb28d000024804e080092b00d4d0800208002ef00e284800a0800d01004e7880ce30854c00d80802aeb056fd480b4080dff10023d48012080060d006c808076285294005c13fd54002a08016e100df58802e0804fa5000a8c803010169400540803533004eb48006080013d00d5a880020805a9d000a3c800a0800061041a00805408002d74131188030,
  0x6cac000b808d750071008037df000470800c3d1068001c08053410044a080380801763104d108034080006b0ecdd8802a08d998d000054800c080769f0194dc800801ff9c0012c28a080058052e48005408003736c92d0803e1dadfc0022282ed000140240f8005ea3737c00ce0b147000780800287103a2080162af594000c08006c5003f9c803e01f0a00004099884100001880740806b57002ab0801e080038f0f53bc807e0802683000848807c0800611b7120081fa08001cd11c95c81ea08000ad9f148880300953959000018801a08001c1015d6c8024c3f94c0190080008b020094820c0befac0006293038004e29eb4c006a2c275801a02d5e880012048d24001e080520901e6e8801608017ff001be48002188338007e0806b05000cac808269cee8003228a9fc008e0bab580020102b78005807b8b8003e,
  0x8165b50001a4801e08004090d728080626fd4e4005408001b7080033b01b52500ac08015651d019c80380803a150005b4808a0801997001558803408054fd00069080260246ac00100a5870100000c80380801871001c0c802808008e1009dbc803c080010f05b5cc8068084160500025c8006162b50001c0c0f78001a08079af001ccc806405190c00da33f4e8001c080027781b370803cb6ccb80080127c2800360803b5f00cb2c841a0aa9ebd00000884f2428d4c0052d54170007208031c3000e6480560802335002800801602c2d4003808019ab01145c800408001b108003ad01cc7500080800a49017fd4805e26799000244739e800363b979c00060800d03050910801812db600012080049300caec801a3e6218002a080a65d0032b48096080bd41003bd88028081b03700025880ea080034700c0fc818c080032b019794802c085c13b0000ac8036acdba800041f50c0002a0aa70c0056,
  0x2b9974001e080045500ada0802c0805a11000508810e080cf7d00057482040800c9d0f478c809a0875d5100009080de0ae02401ca080c5470011608010080382102acc0804a089fec001e01aa50000c08012df002918801e0812b99000514801613383000241a4108000e0a988c0030025cc40046080ca69003a2080d2080623b00119480de62a24000f6030744021c08005111fe0e48110080006b0d186c80dc08000c7080029501c32d0062029c8000841212b8004008044f90055f8805008001f701d698800a28b99c00140807a9300b0e480240610e4008a08026dd048c40802849b210009808001d3519640808402b5580280842b3800c80820e4b0001588066080a6c10002a48024080313900710c8022080025903cf9080060802b3f00e1b48012b60220057809bcedb00001080400805281020130813808011a1005f40800608038c5023e74801e080034704fd5880143ef990000a,
  0x801369000d5081d057f47002a0814b50003a080022d500bbc801a525028002e08026350030cc801a080026501bf58806468b05000360800e9b5ce38c80e4023e44002a08001bbb5e888804208002d74a90ac803636466800c80800e5d0528f880ba08000c70800101382c650028080e339002bd48014080170908b22c801c089698b000024803215032000520802173000b04801867f86c003c08007cd0089ac800e080011509b60880480801a4d000938808e7466f40092080006b027f08804c08008ad005610801401a4f8043608046b1000e348150110b8c00060801bc5001a7080080806caf00cf40802a0bb576f000004801c08011ef0045cc827202b090007806f9e001320c3d59900000480c6a9b0b000100db870002406d428003c0279f0003808023c9007ee0803008047c30004c0807063b0a000360811255003f24806806ed8c0034022344000e080011908003fb0251610082,
  0x80534500046882c6080a27900486480040ac98b500000c802a040020003808002d7080031300505100b818b040009215f8740034081242d001e8480300800089080012501ffa50066046128025408000ad0800295026c2102626fe46c0036085a9c7000030804e08002771bf4a4800801f7ec002408000d313ba4c802e54bbe0002c0801ecb04feb8809c080279509155080520800a935edb2c803e43ca3001260bf6deb00000480340800025078474803e08053f3014f80804279018c002e0209a0008c0833169000158804c06eaf0002a02823c00840af14c01140813f690001a4803608000bf06e70080120996d6300000c8012080e6e30054d8800808002230b98a880540811a91001c00825e01b7f4000a035670001e59904c00600286bc00420e1c30005a05d3cc002608123eb000130802e49305c001208001e7075ed082d20801b7f020ce4800a0802195009438801408004d50222d08040,
  0x800b1b00553080180800a630064c0802e0c20dc01ee0801fe102ee8883ca08019a91440e481520800b99815e708046080158f0b1684800e07dc98001c37cb30003e020a640058081d18b000624808a0800025080002b2580f10018080120d005b8080540807d45012b588014092710002808238e10002a08002080af7f001f7c80945d54540048888bdc004a080644f005570807208023a703b9b4801808251090004b480060bc71000dc09afe0d000018802c0800dff03b9e08034bd8538002c027460005203816c008a022de800de080017508006fd0129e5011023c82404600800aed004a64806e083b929000070806c022588005a1926d4000a0681f000fe080098f6f98a4805edc240800a408000e5060dd0801c0801445001f68801208016db00213c800e08083d5004658806c08003a9005f008016235bfc002002c12c0040080023900b5d480662c413800440c374000dc,
  0x6ae2000280ec5b0002c080c3ef000518801e2310740012335248001e08004490036ec807862d91400460835e0015812f530018001a350004c083ce7700004880861f6a2c002a085598003608019cf04124c8046080025700d0808008081fcdb0001108048080015d078ce08168080228700eb308456082a440076080008b081b8880080800f5b0c06e8802a17252c001c08038e301953c8048080134f1281b4802a08004cf017b68801207979400069ef4480060035178002408000b3016bc08048080061102bdd080300800067c755108008080018d4162408016022c2c00e00800dfd16ca2c812a0800511349380806c0800011292ea8800c0a2390004408032f9069cf88004080394d01e3008030080328d010da0807a080bb2d002e348004080028d019b3c803e0804d59008c78800c080582b00029080dc0805d650002b8802a9dd43c0018080308501cd94800e081315d001a388024,
  0xebd78007e23b4a40018dca9cc00c4083140f00071480860800d550022488004080148d001500802010ce4000400837add0000c0803e15d40c0064100001db8f16480140807fcd00c634802a026d8000acc7dec800ce08f49f900006485dc08480430002bc81fc2442b4004808007cd168fb480300d7a9c000c0800eed00d50c802606b7e800363106fc001632eb9000126a6e0c00320800c954c6b58802a23b54c0018bfdbec01620e1160004c4c11a8001a080112d508b7c803c04093c007e0828eef000be0804002b620001e29d5ac007e02a0a80090b0aa38001a0581ec001235dd700186d2aa9c004608010252bb8888192080003b0800397175c154162080080501dbb082b8080035b008340805472aff80012081d50f00018c806208000e508001cd0f75d1002808007090cc060801e11682c004426c054001e,
  0x80044527f1208066081044500155480180800595005a24803806becc002a033620001e08080f5004a1480061830c800167f38fc00d41c9c84001015575400600800ae5009b3480446a639c071e1324e0002c0802bfd0035788028087e2800420885be900002480240804ea1013a4c8054080a9bb009ef4804408305fb00019480ac08005170039cc80180802ccb00bbec81a608000d3047e78802a0801d2100524c800a265ec0001408008a5038258804602319c0008080058f076fac80588aa8b4003222e238000c0800409004150800a080025f0a8174800c03713400263945b8000408000470465908008052640002808002b3023a90802440da4801e21d3ef4043608007ed24e05881ec0800943010c20802c081e9f5000268800401bcc000480804451001d10800c1a9328003e75817400061c6ab0005e0800301008334803608117130013688050,
  0x2571e80058080008b429528822e080008308000bf14cacd016a02c3f80004081f4ad0009f08008080013908004fd019de1001c023e38002a080033d0499a4802a08001071f3140808c17a42800a8081400b001d18808a0800c6d3761e480780814bd30008fc816c0812f4900117c8104089c3c0348080067f9dcff4801208016eb008cc0801074706000140533d8002a1d7554001608016af0144a880260802f4d0177dc804e08004c101781080160802c3902ee3c807201bc00006c1056d8000c08003fb01ad3080800802aeb02cb9080824039d4002004a8b4003a08000ad08001b702ce690012080930100030c80260633c805683ab708018e080083f0100f4810c0800ddb00b9ac81b296d8800048073c1000280808e7f002d608024db6d98001e3853740002b5ee0800480801387003748800a58d01c005008011a130c484801004e4bc00660803e2f0498788012080017f0095c48012,
  0x80008303a53080bc08008e1a003a88042d9444c003c08038c5000e2c802e080134f0c450080e4083f5f90000a880922709c4019e080205105c848808e02652c00da080b7050014f88030048f58000a0809ded00021c802018c1fc001e21320800340800b8d0e2530809653106c001e0810321004b48800611574c001e04a10000440804783003b6880a608009ad376ac480c208016c300bbe88252080f94f00082c81cc09dd040006109da0003c02bc380020080015b22f5388030cc0a1800423803cc012002228c018c3c9f7c008408005d5005a148048027a6400240800f95039efc80160800b51033ae0800c080bd170020b880060806ff500acd4803e03214001360800049096ce4813a05b16000223d3014007e03ada0001e293a6c003c082001d00018c80240811e3d000384806807714400541f2884025c08003ad01f59c806e,
  0x7dda4003a0806b930045d880fc0801c8d050850814a09fec4003e08136ab000bc08006080188500a0b480540800bf501feec80a6083c7f70003c0801808001a51fb6f0800ec228dc002a080015d03e4e080723a53c4000408034e10037ec801e0806fcb00fc488020080db430002a880720804fa50004cc83e40801ac901410480d696daa000600820d11000960800808111bf0040d080401cc53000264b92cc013608009712bc668802c082d80000a08006170261548018080a18700363c802c65cadc004c08009a333a2e4801e0803fdd0021f080e6075d0c000c082b75100017c831e080465d0056b08054080161b0080c8803a080028136cb1c800c287064003c58dc94009c08005d500d5e4802c08020ab0008ec8060049d14005e0801a2f0a9c98801a080628d0057f4802e45aae8017a080071f00a07481c408b23d500005c80a0081ba0f0001448042088338001208064f100249c8042282fc00078,
  0x80161b00171c802408042e303b574800e092812f00001080c40801a111f1e68803203c3ac019c0800581d2fa2c81100f43b401320828e43000398801632442c0014080fa5b0027bc801208045d900113080580800481080062f00318100020804bf1003a0c8016082195f0005d080a80800d0f003c0081340ac63bf00000880ba0801d7b000c048288080187f006794803a08638930001e0800c08001a5015498800c091d10008608075a1000944832416981c00ac18741c00180804c73000b348002080007108000955e1691001c3156d8003c080033b080041b00daa10056084340300019c801c0440940006080069d039bd08048748920002a0800c9500140480a808001af03a23c803e038ec0006c0800b3f06e1b88012080a0d90080e4800a12a170005c080010f01ac988034080bcb900075080b6083fe4002e08007c90043f8839210810c003c080aa810001c48088441aec00720bd7c8006c080085d1e69608134080011908002ab02cee900de,
  0x33e94002c23913400347ed59c008a0805e31012e4080686a0250004808002570090e080be0800ce506105c845263a24000c66c88cc022042c6fc00020800d3f0296b0804208be459000014800c799f24000a0800139029dc080f2326f8c008808529c100029480e049367c0054774934001608016b5006c4880300803217000d0880b4b987100006080351705871c8024087d5030000b48002080490d00306880240800f0b006eb0809608017a526bb5c800408001d302f994801a0b441800100511680036c6aa0404ce08072a30035408054080012544e84882280800313004fc8820408000893c6540800c2c6478000c8ef8900042080275500099c8050080246b07e19480643e682c003e08005510227f880a208000df08002cf04702500420816541000460801217ab3c002a08000490656a88018064958001e0801e2502473c801815ab14002a08089fb0002a88022,
  0x805cd700bda4800a0690c0003283042c000a08001371476a8806c1f299000ba044964007e0d470000f80800d21005b3082e0081e9770001508066424e24003608001f708003350141790032081090d0053148100080013709531c8276156af801c4089cc0004e080ac1b0016948016080078d003708803e080707901018c801e0269c000040800bb700abd880a227b67c0002085345b0000708028080080500ab60803e1a6c5c0010080524503924c8026085528b0000b8804002cd18002a0866c40074080250101becc80960808ce3003bb0848c08085db007a3881322252cc0004081fdad00024c805a06b208000808005a7012788801c0800b9b8f8770802608006230111dc80049700bc001a0802e07001fe8802204d43c00028b2100011808032f90006f080e42bd5f8009c0fb1f001888a0ac000160f1884003cd5fe64006c0a79f40018,
  0x800e57367b68802408006f12d5960800a080118d0202ec808615ea80001c0802027041e98803802c728002e08082070019bc801e08014d5017dc0880008030cb00074080120801b3b00d4bc8012b456380052080010d080031d0632f5002c0800a1f0135bc801811fad4000a08009230482e8801e3ae6cc005a08017b90e9d788084080015b0800685013ec1010201dcac0072083a51f00004880a20b2d4c0024080022328a85c800e03bf3000180800683033d00800ca16d280028080002f0660a8800208bbf9700001c805808011050042cc801808021e5065c7c800e058948005a68570c006608001af0132b8805a08f0fc079c08e1439000024800c0809ca30004748026080f503001988801e080130d00c8ec804c3e6db400124eb130001e0810c330001bc81020800bcf002c1081ca08008dd20012c806674bf30000a08053e9000834801416952c001808b4a4004208000b310bbc0802a08054a9000cd4800c,
  0xbecff800300811827000648803208058a9000b4480a00803b1b004c5c80ce0823a9d0005688024080016105c4e080480800a7f004eb08046315bac01e00a868405ba022f300022083724007808023a70aa4e480200223cc004608003774ebcd0800e08294bf0000f480522afd5000020314cc00a60800137236ac080fc080775d003e58806e119dc4000c08001750189c4804c080050301806c801e080032905580080b09189a0001c0800cf7002f288060035dd8001409b380001801c2b0007e01ceec0132080236b0009d08526080047f014ea480d40800fad02cd648004080467b0036e4808c0800a311177b4802205ff5800a208029a1024654804435a6dc005802dce4002a080017f3ac458801408107e7001fa0805855aeb0006e08000f102d7e48018080245f005e3481181f242c00066a3d58008a08003052fde7c803801f73c0012022c00000c,
  0xaaca000604295a00030080016707fd40800c0800d8101cdb8805c13bdf0007e42bfcc0004080161904df34806208011c5006388805e080d82b001524800e080013302f2f084d408006df0f2018834808002393fa9888010182388001e0e9b74001808371b900024c803c08194a700057c804eac29a8000c0806fb500882080920d3bbc001608052db02df9080020800e8f0ad74c804c01b15c004e044ad8005c03052001385c8c9000100800611009a50800e0800e270434148010038a9c000e03bbb803664b52f402be09797ad000010819e0851a390000a480640a2e4c00608a6d5c0054080efdb005f1c800606a8180006080082741328c8018080496d00129c80cc2ab574000299f3e000461f737c00260a1b8800400ab1c8003e070c540012081e6800160804f67000f84807838d3840036081b6c7001e60800c,
  0x16935c001408000a301613c82400f1174011eb2ba38001808004c1024c18806802eeb800780ed898031008000c5055f98805c08375830000e080300807f31001480801c0800e8f02b638805a0811603000294806694f78800382ad178006a1e18fc003c080039700453c8030992784004201db38001a06ac54001c08001c108003f5013b5500140802d4d026c5480520f1f5000502ca850002e0264e4001e08008e92380988026080b5d500acc4814a4c4368008e080035b1f7b7480120e2b7800ec080010f042d4083e406641802b00310f80050080034701fbb880f0080042d0176a88052085977d0001a48020080055d0d0504803408001615e989c801208021d7001878804408000fb21d9a080780852679000050802201ecb4006e08001eb0ec0f08022080042509f5948054272cf400082252a4003008002f9254ad4800c032dac001c0f60240042,
  0x2122f800140800f070132e0803a08005513180b4803608007090057c08006053694000e0807835000db88024425b1000480800679003ac080220806817003594816e080014b01e5a08044030128000c118780003008019b5001e2080362b78940034080033700b67c830208069b5002ea8818408046e50020408014080ce0b002ba880122d11e4000a080022d0800935006ea1005c1c0a68001205d1c4055008063c1003354801e08005f3008d1880c603068400500800e57004e1480280801b47006fb4800202a008003c0800bc302ae90800c0801181062738801008007c9382ab8801808048b9006048809801b0c8000603037c00160801df9000de0800201efd4002e080006b08000b310ef010036619134008c0800b117350a4815c8486d40156080078d00b858804208456f70003d4800407b1a400a494157c000a0800dc700bd90800618df74007e0807eeb001338801835a4c80036,
  0x800a31015c5c801e097e28004e0800fb324bac480343f9abc0008081809b002354805a026e700090880c900076080012502fcc4809e3e277800221422fc003008027e300a3d480c209c200001c04def80098090aebb000038819604d6ac00c668ec20000e0800e7d49411481ec0800b5d14c74480400801c091a72ac8020080564b00051480580800ac101c7f4800e0c6fa0004e266ca4000a08006b9012930801493af58002808207ef001068806e01e5b402a0d4a8bc0024080162500fee4807e080042574214880ba0803071001d9c82ce043248003808fd555000038802202511c000c08008bd0a9d94800e0800e6b0063e0806a0808771009dbc8014088b087000104805e0801fd300bef880560821ac7000e9c800418051c00360a7fe80002082292d000adc80340a3e3c00485fab64000608001e7382200801e0800dcd1c6e0c837e0b66b80240,
  0x81c5dd0007b880a620b6ec00c20806ceb01da0881e00ef25800280d8918001e082e2d30006b480a408005574a158480040832581000714829401ca7c0006030738008609d30c004208003350f46d8801811b64800240a688250000108034080268f0a6068804a081503d000e0c800a042b4000608ff700001e04653c00e4080283d020214835608005fb004df080760806ca1000c6c8014081d4710001548054080ec7b00167c8022afc2f000a20814791003354805008025ab0d343c80460808bd5012de0800e01f774004608008db00de78800619c74c007a20e4380024096c9eb000010802aabff7c01900806f61003b4c8026083ff47000070800404a8c80030026b3800aa640eec029e2d59880012080f5830023c4800c080b01500470480320a4a8800d0323148009602a98401f81899b4006c080121f00981c803e08004a3006578808a,
  0x8018c7005fb88002180001f2f168c801847baec0022080002b080008b9f4681001a174164001e0820a3b000ef080340bb1e8005a0acd6400020825e1f0000b0802a01aa4c006c2ec8d400165c7a08000808011a70085d8800a05e1c40030033504005c08001e7080062300b345001c083145d0004ec80c208018fd009820802e0803b0304fb3c81c4084e14900038c815a023778000e02f804004602b32000da0814d7300010482c4080b8670008e4800c0800d85001694800a08004eb3428588048080e43b0001f8800c0802f2903879080144d565800b204fc14003e0f554802380816a0b0000a8801220916c000808005db232e14802e080009731c6c8800848e768000a08008cb03ad94810e08043e700dc988006020c1c003211c9f8003c08034ff086960804c9bcd48018c529d1000da0d1f1401d82d88a4000e0803e1d003950800a080277704230c8032,
  0x88d3b90000288022080e1b50001148024080477d04275c803e95dec0007e08dd4b500007c800a0bc910000c08066e30017e8808a04101c00201e82b4001c02460c0042081048007492392000d0080ddcb000180837e082a263000abc805c0bb28c700000480b80800e71093cb480a205cd7800127170840086555a8801ba79c3d4007e3e55a8000208013810b30a4800a0800dcd0092a08092197cb40018089c50300004480060808c1d00020080241ec548009c49e58000480800ed1012550806408004270414a8802602248400765fcd9000140e327800040883e070000c0805c38a1b800780809ebf0056a880061acd7c001e081073f0014f080481d12c00084080300d00324880060884ddf0000dc803608229a30007c08100be6a4001267c5b04015208025e10010d080e2080006705f13c80020800175011dc885bcb2c29000cc,
  0x18a290004a3767e4012c06f0dc002e08006d9005f288176235afc01c201b44802d09e247800fa08059e90009e48012080ab0b000ba080442176b800940810b13000210802c01cb98006c3bc2c0005a0801bd90051a48034080599f00441c806608000ad0d7148805406537000542523d800e4b3a9c0003223f12c005418370c001cbe0a1c000c09af14007295d48000180800a1f020f708002065dac00041af64c0020080378d01705c805e0e275800ec082e177000230857608003b900859c80223bb740004808016b5005310803808007ed0062c0801c3a0a58001408002777d66208036082c6b70005e4802a08005950aa660802208003f101fecc80b40843a1d000054807e0804639000b2880060800bc30268a4802609396070000208016080119b1d400c8012080a7c900093080180e8e6000300801fe70c77408054024f780128,
  0x8016330104c4803008021af06fedc80020800a21001790803a080008b26d7d4801208014d522fc38809629136c006e28f5d000a2345f1c01b6083ca2500068081e002434000520b84ac002033d9e40016190fb00072080089f444804801a080064103e6188004080011bdd1ed0801e2bc05c002a18000055ca000800c036438001a080033500e57c8004080039725a42480a20e22a8006c080042d005a30808c5aa468000a09206130000248008080430700260c8030021d240054080f41300028c81ba2c55780170080e90f0018b884381af998019603a2fc00b60800b8d0027b0800a0803c85006b94800e73bec000065e2e3c001608073810065e8800c478050004a47cc240004024bc4002408005cb0037a4808c11110c00480800c5f00215c81020803a63002b60802e080013708007090124150018451f2c00060800175011d48804436cd400058,
  0x80c385008dd880140800be9004ed080240805cc3001ac8802a0800dc700e8948034081ab3300009c815608334ed000060804e1be7e4003008025930039e480c6082f07d000b28805408001eb15a6b0800c083e1b5000288804a1a1d840004533f340060080040f040dc480860763d0006a021eac0086da0530003c183268006c080022d015e0082f208015d71552bc81b883ac1400100c06fc000808007db00af54808e22c4a000540821f7d0000d8803c7608c000360806475012f24805a084364f0000608270080015d1f8b4082120887b330000ac80a8080070930ac648028080043f7207a4800e08010c90033a080100806d0d0029408002080c99700013c80423a9d9800340843f00030080092501b630801802e5c00008080057701a9f080820800425c8d26480140801ca300922c8028081b7130001a480180801d890b40e480629899c0002a08009f7001b7c809c1d5f2402bc0802dd3002db48084,
  0x8003b32986508002109bbc00420800d010016d880480806719000848803c0800f0d001040801c01dc28011a080006b080009751525d0096080017508001cf015889068408595cf00006080a2080076d011904803e082ff570003a0800a08017e100264c80443d8c2c0016080010f57c97880020dcb140006031c18003c499b700016093a55700000c803c0800f47011694801a0800b57006b788006247724003002120c006c08003c7007864800c07bdb40010081681d001d6480740bb0b4005a080c81d0007a0803c084372100009880040279600020080008b0bc660800c08418f900008880c408000b37d6ac0802c080cea50025d882103fa4a801480274f801681f29480048025f08000e0291ac007e08000b5024a40802208c3ea7000024803008017e900890480980c8ddc0352080c325000978805008029d706843881a2080289f000ad48026089c7450000288030490cd8002a081707b000e748016,
  0x81048d004cf48142081ccd900105083680803af300980080424fc9b4000a08000e54ab1b8800801a8580018080668900a388815c080004f1c6970806615748400600d353400040800e57016bcc800ca2e40c0006080009701d448801e080011b0418d481040f18ec000a95f2e0003207b7b40094095bcdb00000c802a914880000e0800bcb00433c809408474830004a4801a08041ab02306880240bbac000540a78fb3000008800a281d54002a08000d3339a50802a024ef400ec0801e4d01ae0480ac6b06ac010e3000003d1f6f085c60800af30301048036025868000c0800f5b04b200805a080c3d30001e48058adecbc002012588400103c57e4006208004bd2337f8803c413f000010179ca0005408715550001388018075c1800aa08005db0053a4800a0b5560002a0801db306350480125842f80008080348b0011a8802a5f7494003a,
  0x8003df1aca3480a208026d5001340800a0800185011fac806208047fb0004888064b52660001e08000e9362f7c801e0838981000168804412f760005a0bc324002459f504003c1ffe4c003009df64007e02c410002209322e700000c802a080010f712128801a082a28900071c80180c4e55f000004804240f8d0000a094d7c00e40a3829d00000c802a080004704ae208050080bae3000280801808197770003b08204080329f05133880e4080be5d003b8080ca34d58c023c0808c0b00fa84814a040ee00012080175d01afa4801e0811d4d001b808046094c14005408017270025a4802c080478700244481a405ed140106032460004a0528c4002208751d500004880060802afb0006848054080036d00be44803e023ed80022080019101eabc803605f86800060a629c001204c038004e391aac00b408003a1099da4800208005030140308034080c14900295881fa,
  0x80446f045a48803c1b8ef0002eb88fb40056080c4cf0002a8860608a58d700005c805a3cb288001039b2f8003c6c0db00060080245f00309080060816bb900038480c2080151122e2c08132544124003a0803ab7030918800c080549d00af5080080a87c000cc0a4fd31000008800608c0547000034804c03ca2c0036054c78001a0e647c0046080049d63988880060809167000564807208001b702c98880e4d4df60024c081542b000258825a05b7b400100243b4002c089d45f00001c8064080011b0b73b4808a0800cb3647d00808008018d1010000804696348c002408080e101239c80260801837002aa0807008000b308001c102fa0100142399d8003a0801567001a9480920813e370005c08024080014b1a9198800408034190086d080aa08022ed000c748006080038f07e7f080100800cb9268770800202c3a4002ed88df006f0094b3730000308038c7a9c0001808011a12518d08006,
  0x4837fc002e028e78002c08017cb0023b0800a04d51400480990fc00a40d756c00280bdedc0032080033b0951d0802e406b54004e080422900d8d8800608001b126579480060800fd3189a20817004ed0000fa1f053c0048026e44003208001370fbe78809695d184002a080303b015a58813c080563301eba0800c0ccc18003622a8d401b608000a308005ad016d11006ebe68f4002810367400ce1b7b9802680801633054408810e1471ec001e080436900a74080080523100012080003b080004f2f7d9500180e500c00060800a130016d080360fd9b4011e0800bfb001f68803e0ca7acf00000482862af96000141a88c8005a2af98c009a0800647492150803213b88c0058021d2c001802202c00180800d69002304805c03535400040386040090080484700066c80020cfff800a21fbe740006,
  0x80030520a96481780992db100000c809208008db01ce58800a080094f0025bc803e3fa328003c08002dd4f77d080882de9a000501caa400066080baf10072c4807808016af225704802a081b155001ab0803a080427d000384802a01ea6800fc4a2b9005b4027008001c081ecf700075080980800679002ba0805e0801ef7039b048108080139300f81c80120868e150000f080660b3214001208009890e8bc08012021684000208005ad399ec88004081917100021080a4d422f8003408005090398a08020c2b220004e06ca34004808004b1da84fc830a082ef970001e0805c0807633001768802e080015b01b7148032579b48006a1ee3c40008ad6354002a0803071000d90801e0fee4c053a021d00011a371ddc00040248f4000e0800c890030288058d0a4a8004e08148e700059480063e6c1000145f6cf8002e0378fc002a025a28001a,
  0xbbb4800b608055a90110248120026f0c0016080020b2b0bf080781479000008080188f04a830807c01ca28007808007bb0471d880c8080017f08002930172e900ae0804a0f025ad480720c8498001001ab68002408003df0074d0807e19b7d401da08112a5000120824208000c70a2c148042080e6ab004258802408051e301927080be1b9444001204ce9000440800827032d9881060800eb90032948060345f0c03ea08033350019c88062d2090400165684e8000e0c4e2c00060800a31025850800a1000025080002fa8b575401e0522600090100002b733c80801444921800060809cd700571c801e0b95f0000c0800a67002e88801e08045490071ec806618f530000a04b69c000e0801003011cc0806a083082d0000fc80145bba4c0076080dbad00139884800fc5b8002c080597500f980802208010b1007a7c80b682d8f000640800acf006f4880920800fbb13928c806c,
  0x5d1be4005414ab94003842ada4057419fd7c00088a2ca40046080177b0a69b0801a299c8c003c080793f00428c8018605cec003a080032b0a8fc0800e2f79a4003cc48544006a080046900aed8802a081003300062481880804e6700357481c0080026500e42480060910c5300001880180800509008bc880061b8d3c00540890a09000024803825e85c0034081981f001194808c3bdf94003a0800269b42e208092c383140180038f5c01ba08001194b5c58805c080abd70002b0802409defbd00000880ae0814545000fbc80100a55e4d00000c80d80807e91005784803c080112d00a194809608350fb0003d8809008215d1000138805608081190003bc800a08007c90236588038080011b30c2f8818403e8e00018051390002003e65000221fdf04002a0800c6d189b88817408039a70021f080f208f5f3900001c812c080a39f00d1d4807e0803541000a7881b60804e9b0003448142,
  0x196ec00002152c5c000a89b6680050080043f08009050046890064081a597000240801a707b6402640802ba9002f8480f6080004f03fd5881fe05ea5c01da08005931d3cc88192034004015008005e700a03c801e0805d65000a28800410002590d49a080081f23b000340886380018569418003cac8a80004207944c00060801fd3001b3080120815a210001ec8098100001f3af534801c0601ec000208045ad01ca2080280613500036dbf60c001e08001df008928800608007510d1664800c3b108400560b90f800c43f4470001203183c00120afc0800727d457c004202fee000c228dccc00300804ecd0021c4817e08045a30055808108081cd2d000c90813227cf6c003208029c300e758809408007cf003d80811409eda80014087ebd1000130800c0dd1580016085734d0001d480081e3ee40018039b440040,
  0x71f32400066f199000400874a230000308012087bce9000084806007350c002a67dbf8003008030fb00e4d8800c0802cdb080e8080c0080013900bd00805a01c61401160803c97000be080dc08007d3160f088054080001d080015d237541005404de3800b6080008302e1bc800a698e08004e08046e500825c801e080047f011340803827869000d60813c97001b548054bdbe14003e08030c702518080580803acd0089108062080046903f03480e81bc42c006e0800821001c60804e08027af0822948030080655700058480820803b21002a6080ec080003508000ad40a3c90108149c3801c808008f9003ab88396080035f4d5a74800c08c0cf500002c809aa18b300020047450000a082d34001e7a7ba0001e11fdb400800a1ce4001608011ab0df368806608bdf7f00009c80120803079052ff881380801f51003a0880082281e8007c08037df009e1080421ef744004e080014b1a1b108018,
  0x800b6f002e8480a208001bb00aea080e22df83400c81f750c002a080568d0117f8800a057cb40050080229f07ad2c801010a2a400240800bcb002844805a0800293080044300bfe900440898375000020806c08091f90002a8813e08358910001ac81da08002e3009338812c264c8000460581dc003c08053f30009fc801e0804c0f00abc08030046320006252cedc01aa080149902e8f880820804cfd000f6c80e408940c006209ad0800d0175398007e80ae4c013e080580f003060801a08009770124fc8018024484005a068a08001008001a300f37880380802f11036518802e08005650032648008080486d00099480407a6c94007e0800e95001c5080660800a3102e5cc806801a67400101851b400681d1e6c0078080132717533482a672290802d00e2bb8024c0800481653830802a0801ac9005734804e08003710080208034083f96d0000d8803c080017502f0408002,
  0x1a4cc001227aa28002608004190722a480300c1cff9000004802a080026903e0f8801c08103c30010808032123664002498476c007608006a3083c2880021cd53c003c02e274001e08bb700040529830009808005fb060b80802212c69c0008080c181000464802a36f98800040802a0105fe50815e0806c9700032c81cc082514b0002c4800e080038b091c6080de080007f033cc4803a0ed8d0000c0800f95053fb8808002d63800d00df728002c0455e0015c080b903001e588304c821a00032088304b000034800608000a708000b3057fd1004e65aa4c000a080812f00b640802a0801b4f032ba480440799ac00220803b7b00156080129f50c4041008041590024a4803a080002f0800067133a29010e0c1cec00140805179001a6c804c0784a4004405d68c003a08001851178d0801e0800841006b94802a0ff9000012080264b001dc4804e0817cdd000840800e,
  0x100002f080003d158cc5035a08001d37fc29080ae08004cd33d4dc807e082e2dd0000788176080f0a90001fc82e208000590a481880fa4a6364006e0887a80016080090500f7d48006082407f0010e0801e59bdac00126cff0000f00801b3101a820801408029ab0040a8800c080862f000320802a063ee400062c97800016080157d00e2a4803232b8b000781af900004e665e0c00ba1e455000d80800b470035c080b408032b3000578800c3557c0004650313c003e05715800e2030c3c0030083149900096c8066943d88004e0803ca70120b480020c6e08011854ffd8000e08031db004864802e036d800008080da7b000df0809a0875df300006c805c0803ebd00077c800637809801262c28bc0268080006104520483d80802cff040f2c806e580450001e080979300778c8006d52488001209996400040808d2300969c807e07e7e00042,
  0x80006b08000c10ba1f1006401b1c8009808022e50017f8842a593a6c006e03bb2800720817ffb00243481c010e1bc02cc6af3b4003408024b5104d0c80364f0968003208050b7029f9c80280482f400120800f3106dd40805a31cf74000808023090058fc802a083ed49000068803c019f70006c46c5580004af2c90003c080c1330076c88090039588000cc887a0002c0800bb704ff188024080014b02288080b808004cf04e8108014d10ea8029a01e85c025c080b37d0049148344b6132c00de06224800160999a7500000c80240801a8900272480081c2254001613b348000e371c9c00360800b2954758080604c8dc00010080061f008520802c3f6a18000a080021d080026b03063d000804ae9c00e20800061088620800e1328bc00422cd5c0000a2be8c4007e086b7d900003080360963b1f00000c804a08059ed00a4f08046,
  0x8047b102733c801e080014b0e58c08050080059900f26080460801db3001944802c080032b0a5764808808280b7000abc83269a5f200300023c20037c08004c10b9c288044596560001208003f11a647c8004081aaad000c9c803c16d3f4004e3853e0007a0814327002ac48022025f38005a080094f002c94800208000fb1823b0802217160c00320801837005c18801c08000111e65d0802022b7f000100806f790002d08068080025110e26080121f3db4000a0721f8008a7fdc9400ae0f62b800500801ad70069888036080e2190039f4818a080006d0420a881100805ad30035a8836a0806f65000e9480ea08025cf0452d081c84d6580002c070438002408000830e462080340802203008a488020072a280024080099b0353f080b8080044f023e80800c023bc8004401d620004e6b6fd4003a0805aa100ea30800c080017b04f30880a4232cd0002e56a93c0002,
  0xe0fec000a080fdeb00016880800800ffd00176880d203251c00d231142003e806ec70016a873d7c02da02e068000c661a10007e08551ff00009c8048080013d02f364808c29ec94001608001a3057720804808017f5008b50804403f2d800063a3354000408018ad0bdc6c800209e2789000010804c309be80098081bd6f000d7880340c7080005a7bd2e4001408f55400ea0fdd3000b4039868069608004cf182704825e08000e91a5180802808002a13aa7f080480809b8d0007e0803009aec00030082c81900006080060f023400300809a0f002b4480143547cc001c0af4c4003c0808e1500d494801826b734004a740578000c081f04b000140801628eda4000201c5b00004641e9800ea01e54c00140800c730236bc802e0803a51003810800608003e5042ce48036080e3570001f8800ea12dd40010,
  0x804d3300423480c004d74c01d89b13b407b801a0d4001802ddc4002a08d780d0000208006b54fb4000a08004c10598808008061070000608008bd0130e4800408172a90007a4803c01c95c00a20800eb90268e0802a08007db3f90b4802601b800000aba3dbc00260800eed047da08064080017b02dc48802c080293f0234808046080505300815480260946d8001e0245cc01c608275450000608068081050020208007ed0171fc802a08011a1001db8842006637802580273a8002c082c93b0006b0801e0800f1700266c8030081e1990000ac8010883f5c007a08000ef172b4080180801b41001390801c602bf8000c1041c0006828ebb0004208001eb00acdc802411c9d4004811da4c0034080f1e7000d8c807e0802173000c30801408de24b000028805208001f300afd480260802615022718804e0819247000d54800c080029502b304809662ccf8001e,
  0x8002bd080042d006a7d003a080e7490008288038142448000a9a4e740078191bec001e7c09680054b8a7c000560800617117bbc801863d054004029dda4000c05a57c007208075eb0053b8801e080846500138c804ad969d8013c02c520010a4d5fc401803ca55c02e608052b1000b40831401ffa80028187458007202412c001201af4000321136a4007808029f300d71480166105c000440800e5d0022d88048080465d000d58800a08130270006fc801e1ce52800120800293042aa480180802273061c5c803008011150135cc807e19cc080054ab7b0000080800269021bb080120815d490000f48018080094901c1bc803022987c003408053fb0241d480601cad3c008c08001a3080038b0090d5002e080068300a3e0801202c094000c0801ce1002b148038108cf4008408765f5000044801c0807dfb013d9480aa1208e0004e,
  0x8003cb00b9a0803608002e76a472480126da55000e608ea68b000034807e0804255000928800608010c907c70c8004868644005c080101f023a64800414172c00540804f3f0003248086080017506050081d4028c5801ce081a60500009482460800397a9bc5080b40801c33125308826acc77a4002a0805a110054a08064080624b008bc8801e925efc0086080031301cdf08016167a9c000c022fd400423ef2080024080048b148680803608004d50d5ce4800e2d6cc8001c080011b08005990210c1005a08119990015cc80140809d3d00e024805e046f980044080041908006d9007221006c0f9bc800a021dab8000c08e45e70000308614080010f0122d880360d766c001609825000560b78540004100006506e3f48024080031d094a34805a0cc6000284a3d498000a21123c0042080017508003370493e1002608089db0002d4801608057b50007f8802602c7d4000c08015370c088c803c,
  0xbd9b400c60819e230005a0808c0805d1301a4c882440800607166980808008014bd0a5080825221ea74001e08002bd283ba080100800cbb079080803c02281800860814f45000524803a0532c8002a08004a904470c802409e5a400540803c17002f7c8024082c5ff00009c80480800ec3005b2c802a08012bf209e08800608087dd000234800e08005d1681df080b408002650800373034b690046053ff402ea08239390008f880040562e000384a79b000840802bf302177884fe0800e7100cb54801e0cddb0002a06b60c00180bf92c00ba0802b6f008bd88004080007f410a90803c0800d1334c608804202aef4000c083027100011480300800fa7002e2c802a6dde980002080788b00289c803a08023ef0d2e708014080538100a8c88066081689d000bbc813c084d9a100029481d020525c00f40801feb01a04c81b208001a50800713009899005a080157d14c65480d0080179f02844c802a0800779009f908012026f340096,
  0x81a3b10003d480122c5db0001e02ff5c007e080b587000358800408001f3007dd080061335cc0060080152915cf0c82f0080057701914482c408d8740126124a500006084d045000064807005d33c005016a5c4006c0d31bc000a151b48001e0d041c001203e2c8000c08000e94716c0801e0835cad00012c807801cdf401023afb900032341fec005406445c01de0801f7b0016f8800e095630100001c800408012230023f4802408e07400120368e8002a049d4c01160471b804e0750148001c0807d330006c080785c163000480801f670012c0800e080149f000c34802408334df00076c802803960c00b406174c004e06ee680038ced48801fe3087bc005403908c009a080091d25af408042020d9c0006a017f000307f47900020080006b114e908054099938005e,
  0x800f67034ee480b40805a1300f96c81460b72f8009a128b74000208017d501a360801e0806e950077ec80161945f800424a124c002a084b7f90001e0800201a71c002e080038f08006fb0082810072081434b0001bc809c890dcc003605d918006e3c6ed4009407227c002c34926400360800c9504793080340806bff0029b880360806ebd003d8c805608001071312d080ee080903100284481b223bb50003cc4293800ee080297500cef4803c08002e39b25e4801208008ef096a8080424b620401b20a5ef8024a0807e2b0003cc811c0800b5100d2348004080010d08007b5010efd002602b778002808059b3019a28801e080bbc9003e9480440800b8902657c804c0375840044080015b012d6c806c080118102e504800a0855183000078808408005cb585c90807e080ed0700048c80e00804b0703b6fc8010089afed000024801808e91cd0000548020165f4c012c084b0a700005c80a008135e900213c80ec,
  0x80f5fb00600480f408000fb080023901388500c208001cd1b8e7884a267df64000e1c20580004081070b000e7080120804783019104800208011471a8918805a080179b00178c803a080013d3a7fa08012084e6910001148056080625100151080be73c49400ae08048f702863880c29160840016035568001a080204d00de44801e294848003a082d3910000fc802c0802b3f00079c804e0800071041ff0809a0810da70001bc8326080010f06c2f08148080033549c86080ba07c80c00360803d97003d8080140815aa50009c88064084fe8b0000308020524090001e742bc4002a1ecdc000b4046378002e085fba500005480060800fb33c6b10802689269c000a080032930597080143ea4280052037dc4007e0804e850034f880d20800c8300297c808a0800295006510812226dd64022c01b714009e0e4e48006408027e3002910801408057e500030880060802f2700396482b225e4e80046,
  0x80136d1abea48036082c28006408006f1005ee0809c08000250800047713dd900120828ea900057c803e04f448004628dd54002a08011f501d2f880060803401039984804ac4b1280076080095900909c807808010f300e844805a080a5e30027d882666e98fc00122bb38800823d1a8400c608000b3030a9882b40801a23239890812c0805cc9000fb8800604ddf400060800f950015a080041d3ad80036271464003808006a304a9a4802208032d10341b8802a080075746ce6c8038100003530091cc04e160348007002d8e80122080245f118b7c80720800595039f5081f236efe400d2084935500005880fc1b55700076080385300354c801e393138000c0800d03010dd0807e0800f5332f1cc801e05b2480048080076d38134880240800013181e00c09c080eb3900595880b408006410b646080180801c4f1183b08014080022d018e6880468cdfb400420800923007098800e080139d0092fc800c,
  0x8005c900e8f4804e417470003008011e74943f080ea087184300005c8058c4113c00060a200001a64e320c01ae0f025803060801f9900d1dc8080098a64001c0801d39058fd4800c0801583001a6480082a317c001c0e9d84002c0800c310ff1c48042080146b017218801e08007570092b4807808128390038248046080011b1ea020807821b07000360800dab002a3c8048080db1d00024c809e1cb09800060a15b4011203ade8000608006fd00b634802c0852ac0070080040f0746dc80da082f1b50001d08070084a3d1000030800e45aeec0034080008915093c80023b2c88006c02a85005a40bcd48004a081c931001b2c805a080002b29a800800408001cd4fb558801a08002871a11f4800a08e83070000308050666170001607a544002c02990c019608120830001e082305a4100000c08023350016888034080125f09318080540377880002,
  0x80157f02b74c800687db18000e080189d00199c8006d63060001e03b3140022080476f001020824c080082100cdc8820a080061f242844800808013af0ede2c8028080064d5803a4808c0802d430054ec801216cf48000a08016f9002b8c800e08005d508006ad0046490024080015dd30820805a080042d00d4a480362c7980016012e04000c8080e8bd00509080420a2b5e9000014823a431188000c08016ed020420801e08b7140046901458000c0e90400012080aee50008dc801e080022d529020804e01efb4029c01d82401e626474000461625dc0038183f1c0082080036d289ec080f80800a312d47f08046087f35700006c8054080057700782480021c7af801aa080048b003c1480460844059000078803c08000fb01f2c0800c080011b016cf8800c08b25dd00009080122f703c001e0811c1d000ed0820466022800063ff84c006808148f300029c8004027ad4005c,
  0x3fd7ac0036637890007408000c101b0088030cc83980052054f9c009608025310016f8803e080cf0700575c8016083248f000150802c10a1b8003408220c10000f0802c0803b3900d23880420810aa5000334801608cc88001a30e20400900a5254008803387c00cc0802a6b0d25c4818e08004250b4f5080ea08013933078dc83fc0fa00400545f5f94004213d368002808032cb0099a880060800175220b3c80140801da500af3c801c080059508008290027fd001eade6e0000208009c702c3e4800a080094d027d0880f804f37802f808008dd0067388002081ba3d0006a4800c86869c002e0800a97415350805c080018501f1a8801c0fdf800020080005305ce40805e1419540006087e80f000078800808edb5900003880463fbb5c001808002d700f2dc808463669c04d40803bb90187a4801408334fd00006480820800463823c5080440804e6701f678805408000e31153608046,
  0x8014bd0182c480f0030a14006608005db00a57881020432cc0078628794001e08004eb00c6a8800c08007d301437080200800a6302e3d080100800c2f002f10809808018a70652c0801e08006a1046dd4800a08030a9002c1080080f6e6000240c58b80072406d14000c38b814010e0802635013600800a20934c0030cb34fc00200803bff005d34803a05bc68000e0804a7d0004fc803ca4d51400460801795069978809642e75401b00cbb140512080033700d298801c080064700fa50806e082eab90001cc805409a67c00a641be00017c04bc5800220800617009414802c080018504c00c802e72f690000808000ad08001af1d320100820800a9300e604803c138e1c001438b27c00160800ae7080790801a48f83c005208020110122b8800208025d90010e48036080030100527880360801931020e0c80fa03409802d00800623005058841c7d1110006a,
  0x30e2ec00180800d690045b480681674040028074d6c00200eab3c0004d47d1400140801997003514803a0800dcd0cef5880c60822e5b0002948062968c98000c0804a57000370800a08023d50043448020acf16c004e08022bd001360804e0801cc91a0efc812608004a915dc78806a0800bb769c534812250ac20015a0800be9005bec80cc0800f290158dc804a028040043001e1200038080005908723080480ee9a001a2081b0d700012c800c0809c4d00b55c8008080013901480c803009d7d4007e4ea4d8000676bbb40016080017b012c608012080364d00227480140807db700049c80280800aa9030da4807208021e50028e080141c2c38007cabdbc000ce02aadc00ba062890003002c350008813ee4000300805b67000420807808322730001b08038080002f5ce600804c080316d02968880ae0800dc9004044807a0800be162423881081fde2803e2,
  0x813811003e1c8018080b9890005348054dbc96c0024080051b01bbdc809608034af00cb10800696b5a40030080010f080067901b0b5037408139910017a4802e01fb0000140800dbd1afff880285c0028003601a604005a4aefc800260800c77021df480640800259dda0cc8066c53838003806bd9800043b0df0003c0800ffb2761f88060098c90100001880b00800cfb2e851880600801169011dc881c62c0094012c03380400c20391f001a4080a0390028e88060123e480060080175d001b08802a0800397064b5c801008001e73ef04c80b66055180102085fe6300003480340e14740026037ed0001008007ed49e2d0801205c1240042084384d000108801ac3d27c004608005cb0123488008154cb8001c29f9a0004808022f7009db080782fd06000b41abf6801b808068ed01d798814a080107b00185c80ee0806ceb0046c883b6206aac00a0,
  0x5604c0004e08057a90269dc802608005d5004ee8803c03b560003a6b625c00500803df300144480be08001b1035c10810a08010a30887cc823a25d948009a080097100ecac812e05c82800dc080031301c20080302c0820008c02b5680052079554009608009550092b88350081177f001e68800a03a35c0002080043f02a80080042816e8004e3fa83c005019e70c007e08010c9012640802e30b334002c0dbdfc0070080553900030c803c06e76c002c0802b55001fe480b80adeec00e0080211304232c8192081848d00012880460819c3d001b2480440962a400882338440042080de4d003ba080742bf0480078029b58028e08004c728eee483602472bc005484aff40046c968b800200bb9780010080078d197c88800c080333508c7008006080f08f0015e480685b5f1c001c08044c9002f1c806e1dc1d0000a,
  0x13295c0042082e70003a16889400320803517000718819214b17402f270a2500188100000b080004f9301c100b80804ccd000cf080ce081244b00026c812cc375940036080c3ad0006b0802808002efbe9c20800e28a98c003c08273af000764804c0dd5bc0050084734100020c80220800e570239d0807803aaa0003e0800515006e8c8082080003b051ae0801e0c40a4002a0802d89026310800c08021731383d8800e04631c003c0800bb914d4c480340c7d1c003618eeb0005a08000b3080010d10d215004a03c72800040800097080028301d34101b01f1820003811b1b0003008057b5004d50842a08010fd0078fc82ba03122800780812d7300015880129cf734001808022b70015ac801c0800bdd1b72b48066095280003c080281f00139880060299dc001e0800223008340807a04c384001c08002810ca5e4801408010bb00d9e48012080202d00f8f880a008000ad08fbc88024,
  0x80003d080011903c93d01fe0727c801d60bb439d00000482d4080ac37004914827009317f500002480201378fc00420225b000700807853001ad080323bbad4000a32db5800420800577002964800602efc8001a21ecec00180806ee300ffbc804e08472eb000068801c1365f0000240219c004608025f9001140802608083b10145dc806c192e84000603247000220804ecd0022bc808401d5ec006203da8000180fa430001008000bf01ad308050a964f0026808029d701d0408342087d93500006c823002e27c0190080144d01a1fc80c8521b54000a0800d2b19ce488006080e37700087c80060800257b847008008088c0270000d08018022040006c1c71b8003c19ef1000280800d2d01f4a0804a1c3f6c00461ce600001a08020ed002a1c805e0fa830002408000df05b9c880aa08001f701c1ec80a208004270f35508012081afed001dec806c,
  0x5d8ddc003a0802c390882c0804a080166910d294804c080096b0a0884823a0802add015ea0846a0613b4005809d0ec000e0801b5501c300806a0809829005b8c800e064ed0000a7b86dc003008017f30d122c8108080040f017f9481e00bab34004e088530000808032b7036e208018726350006c1c6258000c872600005e3df47c00320838f9b0000e0800c08006fb0059d8801e02f6840046080001fb478008026049054018009fe540058973a4c00442500cc059a0807669002f98800a080244d002d54800676ee28003c091a13300003082003b93900018db898000360c475dd00000480780d1b7c00040800aa9937854804408015c503ff34806607fe080016784314001e0804bb300afe0801a0e45840058724b84000c0800527059b8c800e0437f80004080031d01f740802440cae80054080004907a73080f6,
  0x4650000c00802627000a80829c028e88017e6b1fb40056b71de000c40806280018080772d001bd880360813f27000d14807403e9fc001008025930054e4808059971c001e29a39800160800445008394800e08027c1000770802202580c00060433e0000608012b500be5c8038080edc500015480760802335013f688020080023b1c9cd8805207b93c00b00431ec00a0080102b00441c80fe0b8fe800b202e554003e3d10480048080279b007fd880300801b2f0979e8817206b84402f40800175028b8481c208011a7015ac881bc086b200020096bcf100002080060801093002d14800a040ec000de04731c00022d6800001c0800a991c3ed880300800233848e38803e494fcc000c0803121001e948010085c65f0000b480020800fe94632b0808446a88800e4065960002401fee80024d4e5b0003008012bf004090801e,
  0x4ee8c00840279ec00ba0800e573ab1008162080092b0077bc801201ed88010217398c002a184cc000de8a026c003c0807c670066c4801c080015b015474800608062ff001a588038080793f001e5880580a1268003c04935000082175a0001608018710f7adc804e080026b9f832880362997cc001e080051b008490801208039bf00168c80b408238c001208ef80003c08061cd0016088188130b68010c081016b0001e0800c080e7cd00337880560c1bf9300000484deb6a42000c801a890006c086915b0000f8804c08041e7000ae0806e0839bad00064c801e33557801f60801d63000bf48020080749b004784800a08000df02209880240800bcb16b540803c3099d800743495a0000a032d6c0012c2077800240861e43000060803e094aa67000014801808002f50070548022319770007802f400011004952002d002224000a0,
  0x2f3a00054021df800184ffdb800323ea2b4007208001150473c080165b299c00560273080072080009709562c80040e3bbc00022cf7680012080bb690001e4801e0807f33001288804808094b500a988805875a848007208009a97a3a0c80081ae03c001c080044f0b58e4800c080159b000ce480206037b4009608060e9000698802e080683901305c840a08000fb080010f47d68901f00803eef000f48838a08074e700c71480263f0218002408145b70011b08016080017501188c801208f5e0003e097864b000014806c1960b4006602a940000a0802e850006cc805a08001eb1f27c8800c3b23e000083fda90003a71427c000c084dd6100003c807808002a100855c80020aba30000c0803cd10013a880580800abd062fb88024080058f0141c08032080141b015f1c801602355000e00802c9f01feb080720379fc0178047a0c033808023f901805c8018,
  0x8529ff0002208082080d97900423c803808043bd000a3c801e135830005208004eb1d037c802008bdead00001c801008001c91e873c8008080262701099480825c056800381d159800ae080061f0a115c802a92024800a2081a8f700182c806c080292101bfbc855802f27c015412c6e40072080503500c2a0800c843c480032080ac8b0003a48010025f44005008000f1025c248066080024b021a18809608095b70008bc8060080061700326c80460800013080001d1b68a1000210b274003a08176e3000a38801e0802b6d000e7c8032b4a318008e0dbe340002311d2800de0f6124001876bbcc00400846cf10004a4802408002b3006954805408000b5076794803c086bfab0000248042045cf000a40800eed00131880480814a1d0005a8804c0800fa72b5a208018081027d0035d081322959140012080118311ede886ec080207d0007d0800a080253d08b4ac80a40253f4001208074e10004908058,
  0x80018500a5f080867684ac001c08095cf00153c8080080b2bd005f8c8040500a8404e80802ab9008ffc8028080039700af8c8050082959100051480580800b5100342c80480d6254001e0806a07003ed0806808009fd00448080960800c115cd27480182919ac003608ea677000038803001db7800164864d40006b2cb600014042f9800ac08055510005a080800800ae508e2a081425f5a64004e7c368000200800529083a408034080429d006a9880060bf5ec00fe08002ab005350806008003970091308024080222106eee880b408da600012377a0400580800a49038f04806c03d41c00180817df1001344807e36da88007e0805ae50002ac803c080904100c534801e02aa980132573a8c00207a96b40574080003b16f704800e076a5000280800ce501d8e0803008005e7499080808caac0080094080008908000a31716c1000c087176b000078809e1999dc0006,
  0x8001a50130b0803c080cad90042188044149090008e54c504010e08001f30540d8802c0b59c00004080417b005478800c3386a0003608001250233c4804404f2bc011e082ab03000450806e08006791dbb4c801015ba3c000e08ce780174055c30012a06a35c02ea11b9480210080d2f100153880dc08002e303f9f08002ccab2c008207e6780062080071f9a7d6480b40532c40006049c10003406bb98000e09271c0004080152500269480a2080468b00f960803008003c7314b808066080141b0392c4803008015bb0c3aec80660800557078078805008000fb08003cb02a1e901ec08001df058450800c0806227000418801c08011ef15c3c080a808006a335c3708044b2674800901e5cc800dc08001fdc6b730802a08682910000fc80420800a8b345eb88002081f7590004dc80a208055e7000470800a0808329000c54801208000ad0800301019f99007e0800593177c9c8186080238f00105081b0,
  0x2cc930001208017f3004e1c8024453d54003451e244024205e0a8000c080002507918080c00d5a00007e08868970000348052080008908e620804a0475c400040299f40006089fab1000018809608011150037d480c202d9e8014409bd800300080048b10b580824c0854733000218800a0800b0303d614801e083c851000468802a798204004e15307801381b84d800fe65130400ee04962000120800139022164800c0805beb0139448060101b74001808008bf88ca4c801e064338001a0806c7d004aa4801057912c0026088768001e0706cc004e080107b012e8080280c3c3001d40801a93012d0881220803b39005a7c8066080015b04346883ba08001cf00ac0480ae5076f8001808000e3010aa8808e080058f00512480623707c802220807079008b0c8072080162503f530800a0c7cec00600800409249c84800608000ef080014b03ecd10060,
  0x80024103239880940800071080018d036a21035608004ff990b54802e7b115800383bc618004c08019cf17f25080140800fa1001bf8802a080028d69c64480481955e40030080ddbf000374802e86f98801620804d65021e0483b60847881000058800a08001e7d8612c803e0802467018d18804c0800191d0fa708020080023900ab10800a08047fb01410c805038e394002e08000291af82080240800493448ed88030080e6750068b88030080023b5d9cd8804408004092748d08004080035f023c2880244b3600002c08000e926e9a88030080e5850016a880280a34580026080ebab003154800608005f300ffe080285040f00096080014b24be5c80c83d3294009408002cf032b448006080022d29af60802ab5ce6c00a40977ed100001c8096080259d0cea0880060801b5900da0c800c66f9ac00b234e090011003d970029e081a2eb000a2c815c80604c000853ffbc00280896c6b0000e4802a0801feb001158802c,
  0x800511096fa887b87dcc380012080ca55005624808208267ef00009080320946dc700002c803608012790035e0801044a60000022ffe04006c0814b0f0000d48018074f74004c0800da30ca80c800c0807e43006cfc803c08013c301098c800ece6cf00004307db80042080003b13cd648062051560000c0800745390668804266a3b4001c080307901be948072035838001a080039700923c80360e19f8009c080179f1b33b080480454c000340806a4b006f78800608062170199a4801e06de3000380800d0f01796083a20f98fc010008666401a4080476f005c1c8360111c0c0108081f66d0000cc8002d80a40003008020ff002720800a084f3c002a7492f80066080014b08001eb03d68d001e027cf00008dd28e0003c8f0b88001848c95800120ab18400480800611013cc48004020eec000e0dbb20003006e000003c,
  0x80071f0036fc80960ef95800f81099e8001008002d701cb48800209c92230000148030082c3e300056c80780801e2f00b984803c080149902212c803c0802ccf0007fc80060801475052a38808aa46cfc0048083235300005c801c1e33e40008080279b057f1c8046062700001408001b121ebe880ac9ecb80010e0800d3d00140480260800ae50045888004080026b152df0800e0801feb02da4c80368a5168019c080d1710005d0804408c9c8059e080122b00236480e001f0fc00460803c4300084080141f42e800ee0ee62c00060800115cb09108006080aa3b004d4c804408030ef000d04808e057180000e085db7d00007c805208063ef01be408018080028104f110802665ab8c002e080109300e058804270554c008a03411000960800c770de7d4801a08005db15d0f0802e080040f01d3f4800e1b2668004808009f71c6da8807631029c000e12a7e0005a08d033f00004c8052,
  0x7c7b80036023ea400380dc6540030080061100d92480100834e9b0000e4807808002bd16fb9c800602670000180824163000330802408075b9001ba8800808003b9081ff88028029988008c8e2d900060080017f05c57080580e84a0001a081807300013c800405667c002406a404012c0800a75003e3480f608026d5000b2880a808156010000a8865c03269002ec1cd50800060802c3900cffc801a310f8800120ed7e4000a080015b07c080800e02729c001e0eb688003a66ed240008080954b002f548010080924100a4648014160bf40022052488000c080079f0b31008002080675b00126480522b8b28002c08019db04ea0080660484cc00940805e69007704811c08026c901a3e48048039af400100811da7002184814a080002907887080ae15d584023a347ac002ac08000d3080022303c109004808013ff246a0880a420c8700046,
  0x80095500c474806e2c134000943f0f4800081a11180006083648b00022c809005428c00360800061092cf0801008012bf000cf0804a0801aab00f4f480fa0b4af8002a02b77c0086080291100a79880ac08006a10145508032080b8d500123480480801de1005d74801608f5b000306d7970003e0805e2d000544801020aef40078819a5c00800806e3b000f2c80100ea9240054419034008622cd300006080ea5f00482c801608a490b00007880980800527002d08805a080a3010076548024080010d0223248018081357f001abc80060800e871f5970802e706e54002c07052c014208044ab0026e880fe34cf7c015c07845405b2080007121214080780802eeb021c5080341780f80012081642f002f94800e0a77080046317d3c00300800a39030504806c2aa1340020137084000c08027ef0014cc8088080036d1ab47c804808006850b580c808a,
  0x2c29980018081ad71001c68801204aa9c003240d6c0012a08013af002694800e0e0590021c0e354801cc0804fd9009f00818804df90001c08018b90a0a58805a4a3e74001a08009c7007bd0802808008dd00d680803c08001c902bc98805647caec003a080067f005d18803c41fdf0046a0800829056294805808002410b08748008c2f554000c0801e3d00268480285502e4008a8a0960001e1e9414009c09669c00440813391000e8c82be23d9e8001808386c30007288132241dfc003a06be2000aa08897cd00001c800c2e1674008a02b3a0004613212c001203aa70003008001eb008550803e1d63d400300801b8305f2f4807c0873c2700002480240819a6f0019bc801e09f138003601b1bc002419fcec003e158fd8003a2a5004016a0801ef716918081486969900138080000d13c6808372,
  0xa58f3100000880340804429052ce0801897ce9000320802159002324805408053f501a8e48046084888000609732e700000c80960800061336de08024039c78006c0800cf100990080c808005810032b082fa07558c00060801835010c70802208004a918594c80c6080e159005520805a080a7b1002a2480b6081886b001580806a08b0f4700003c8134d3b9ac00e2080016101ed80809008002ab04bea08018080043f0170d0802608045130038cc810c01a0dc00c207c34801020800fd30bb8dc804602e158005439aa70004e08024b50cc7748110796bf4024a363e40013408062ad0077a8800a08b851900006c80240262bc006c08013f300d98c800c9121bc003208005d50781d880420801acf03ecec811a080044f0046d082460801085008cec80603543dc0022cf1ce0003c0801c1300d5a88006171b64005ac89da8002c08013ff0100f08040080069d18027080d40389c80058,
  0x88124b0000ac8054037ffc000a080c773001e308006c558240008041fcc00a808014cb18a54c81da080150b0016f0839c08559270000988052080433903fa5c8084080004908000f10407c5002608003c7048d00801c080dd7d000b588024021a8000d20800d8716050c8044080092b4f181c808810887c009208005bfd7a3a0804249a0840028897f9c00962068e0001408014b10112d880647c2bd00014088568004832a1a8012a080043f96ecf480c20801b3703632080b208002f508003a900984d01a001f2bc01b00801ce10015048172472098000e16ba1c00120ab21800a8d72eb8002808006ad178c98800216532c0058082f9a50000b4800c080100f502584807e080025f0ccc3080384392e0005e08046c703363c805a0800b1b05b5f0812e08008231e38cc826a08000b319c900805e0805b4b002cac80320d55e0004849c7b000781baea0004c08008f98e39388020,
  0x1a7fc018813545403b4080009773f424801e42f0e000043782e8004e02d39c002a6c62280024081c92d001c20803c08004c119d688803c08001eb19b630801808009c7004a408018100006108cd308074080191b009058800608000a723c2c480d0080481d004f14801e0257400050080730300112080109d8a80003608002814e1944801e080cb03006ee8802ca6a080000a0800301005ff4802a029b38003c080260b000ea0806c37f9f801a6080f5cf000214800a0810399000a68800e1a4c7400840244dc02aa085425f00009081d60a1df400601e4c3c0010ce678400362606b800140807385003c1080700803b1102fc108012080c88f000e1c801802f934010a6ded5801e40224400014083dc8003a2aac7400864b6848006a5eca7c001e01ed98001208007270cd9a4806808129fb0000d4805808016c320f454802c,
  0x5d851801480c1338004a0858d410001b4803438f54400683b2e04006407b6fc000c080337f0858cc804e50f8e00006080545f024b3480386e2e7c0078080125f00150481920bb370017a04397c00941562ac004a082cfb1000b60822e0802b690c4ff4802808703c00120800647009c308018080199700cae0800855483001cc37f758000c4139a000141e8f78005836e0e80026811b5c002208025cd0089b880125d89dc002c053e3c022c080f5d10001a4803c08000710b6db4806c08001f300ba0c81640fc34401720ab25800300800133032808801e0829e150000e4829004b04c0036083a32100004080280210f00056080071308008dd0026e5009c46bae4002404d864003c08136bd0001048070080c8db004fa480c6a2bca0003e08008cb0bae74800a0874a7f000030808a0807bf1000924804e08023f90ffa208066,
  0x6c0200028050190001401a888003408006a1037740805a08013ed0090cc80424321980020dd5bf800467af79c000c296fdc00069dbac8002c0838d77000040801208002230b16ac80360800ed10019d0800a08014750405cc809608015c503333080e672899c002824bc1c0024080083303708c803608d60250000608012080019903fdbc80a82277fc001208004450ec23880060815eef000fe4803608006a3089130810a0270dc00a60800c9138487080720801a7b05ee3c8164084d1b50003ac8124086b6a500015c816e022260001409ce38003cd65f400018100f1000160811a5500066c801a160a3000b8080aa8100bdc0801a080f6370056a482da082c080108508b480024371b80000806791000240800fd30c912880b20b1f0c00740800a6f0020ec805a569ba80004080673f000360805c060028004e29ff5c026a,
  0x8038570412d8800c02b3d0009a15d71c004202f0b8002c080247f005380802a08002b305cf6c80400800101080015b03198d023a33b0e80182080751f01942480ca08018df0069608060080049d3010e083b0080064700dd8080427bc1dc0054ae08d4000c1c234400420962f80162081a4530014fc809c0bb1d4000c0801ca3000a24801c0803f670010a4800c1aa1a400121e1d10003c080900d001ba8801208001bb40e4a4801a091760015c08001df0c789880420ce894000a08000c7ab67508054041dd8004809dcc8010a0801b3b00323c81b008068c003a08000ef11be30834a0286fc0078080ca07003f1c800a0809cc1006bb8801e08008c3026ab48012b383c800360808a4f0004448036235b60012c0800871cc8dd8806e32840c008e03525001ca081a0ff00040c802e0800c770049e0806c08061c901e798802ad95b1c005608034c900179880b4,
  0x45044001834930c001008043f10009b48062859b400006022d3c00485d33ec007608002230bd9788266082cbf900011c820808002b306854481927ec19801260800a670051b48128080279d023e6c802808022f7014a6c803806971c002204a89800ba0858dbf0000b4805c083c48b0004cc80a00861cc00260800a318157e080360816b170001ac80100800035080007104c6bd000818e4f400041afd3c001414627c001e08025d900d678806410000130f657081fa080cfcd0001e4806602e63003ea01f774034e153be00006062edc0040065064001a143e6000286d88100042080004909405c805a043b48000c081a1770001808062082c7a30001f4800a0ad778002c080041b4ee450807c08001cf00b268801e08045770019ec80600800a7f68d9b480140805ea5001dd4800a07fce00006080036d00585c808a100c757000300801a03f80c0012,
  0x800df315acb4804608124b10003f080487d37c000605fc580006e0817f9f000104801e080012500c3c8803008165c70004788040022fc8018e04d4a400ea0e0f780024082e19b00019085be08057070166ac80046855b40038cb16dc003408004fd0f3dd48020031834009004ffdc00280801645051a14802c08001cf08001df03eb3d003a080006d0433c8801808006ad624498807e080082306b97c802c0806e29009dcc80f60812725001b08801c080c577002130804808000e90bff4080260800de70017a480400a5da4000c121a340036080059f0a6c50800c080023906d998801208017f50073bc8138062cdc042606b38801aa0a34ac000208207610000a080043ca608003808560a50000c8802805e8a8033c021120002c0800b9b001648806c08086a5003f708018080008b239c00803c08008a5010178801e3cd75c000a08030790167b8801208032ed012fe480022978f0001e,
  0x8005b3017be4805a10eb9800422de6ec003c08038cf001b5c80880800101153eac80c6080010d00edf080020803bd100b8c480181f919c0058bcfae400060803bf50036c08038080050b898a30801c080238f033408802a930f0c0014037ad400360800827002a708052082504f0005dc800e0801af3000d3080240801cb500840880840815583000220801e0733f4008e623a48009c080099bb8d0d0800e08004eb03c56c868e080011908001df01aad9000803a1380046090f9c000e08039b3004d2080a897cbd00024ba50c8000c082301b000b9080360812eb1000364807c08010f301e9b480142792ec007208012df002c80800c080107900866880b208525470000548002bc800000120808f590001e4802a18f90800a6083fef900003c8080024494000a08003a10c61f880500803b210004e880100800a31004248809016abc800603fa8d800360800025080021d775aad00362eb6f000aa,
  0x601e0002a080610f00168c800695b140001434910800a208003591d01ec807e01f9a802bc080037106d62080382fec90001008001070800161015bd1000c0801d5d01870880060e5fd4006e0813e77001e70803c080033d00c778801808001c102ddb880a8058048000a080f4df00477c802c0805f770009bc809a0cf7f8018802e4780012a6d41c050a0878923000130802a08003290226dc800a29bd28001e08708a900003c801e080051727a650803691b69c00080800a3d017474803a08065a500df20805a0801db3002d3c805a6639d8000266ff5c001c08147830001a4807a6fb8a8000a080098900b064801a087cd69000040801e0809f610005e480ae0802e2507d1e8802803ea78013408000b535fc508016035ba40026045a88000a08006ad37a2bc800208a62e900002080a008006cd42d26080300800a67d8d740805408000f108001c10566e90162082e3a5000054827c44052c03b0,
  0x80b0e9004d948002080376100180880c60805b25000a64801208001c9b68e988006080988300046c806408003f112798c810208001fd08005db0157b1000c080279502b2d880900842f6b000138801a94324402e2080085f0104c0808208000fb5da224800c3e16fc001808099ad000bdc80200808041001d748004799944000608002ab005820800c0802db50087a880ba0503f400680800b930096ec80e41097e4043203d4d8016207be84004c17dd8c00080800eb7002b04801c08029ed0021848054080102b00405c8014cbe264007c2032d4003608005cf016d40805a0804d2700147c802608001f7080060700a6410076ac65e4003c081112b00015c804a08002ab005c1880ee8fff34001408043a90531c4801603f1f8008434bf9000380821f19000aa080760cdc74002c0801cf904d32c801c0800bcf00a26c805a0801e710068108066080c2a7003654806c6cf354042807dddc00dc17d9840012,
  0x8021a10612a8800c0803a31036870806008007ed0028508048080187700180080fc0812b11001e48806815a2c8000a0818e1d00063c80200800c77011d1480be0801e250a76e880c208000f12e0e2c801208000a309d9c0801e322124000a08009a3015210803804b10000b80810e4700015080140812f7900074880b4080015d288e0082aa080198123628c809e0800455028850800a082e20500005480843f1d6400ae08f0f350000188032156acc000a72738000900b96a003960e3f1c00f001b15c000e039cc8004e03d24c00643a9b240002082604700077080061c71f4003442dfa40056057430001e08009c70289dc800a239160001a08035c30028948004080057700374480020818fdf000820800c035d0802b8080040f04014880b86c5f88003c0800167172950818ec3a67c00280800e870275c4800e0801e01002b7880d2080095f1ad964804e2eb7780076,
  0x862783000228802a0802351004e84801e05ef38001e08000c101b8dc811a08002e306aa88800c23a510004202b8cc002a3c709800021f6a7400d608f82cf000018805c209d100136080adff00a5b4800e688318006c293630000a11f69406c00800b9304590c80020631b800340813b6d000cf0801408003f1b69858800a080052f003f3c800608006f12072b8800808119750030f8806408005d10ee77080aa0815faf0012dc808e0299a000020852cc300007c8016082b12f000150806209d3e9d00001c80a806c50c00901de324007208620b30000588042085b9f100002c804608000e9080085d0102a9005659680c005a088710d000028805e28e08400240808e010001a48048030fcc01ca0802c2301ae0080cc756628041e08011fb231b6480060818b15000120801e080d7210006b480b408002b306a434803603eeb0001a913684001c84234c00143162f4000a,
  0x8012b9002a6c80140800089028e4c8046084b9110001e080540800281166428801a0fda84008a080018508beb080480800fa301d920800a0812af900012c81da08008bd0062b880a4072ad0016c08045c70033a880261ab684000c09236c006408015d7003924809e0887c2300005080b40801871000b68830cd6e9d000ac3a48f8003808027a70029a880246feec00082028404019408007270078a4802208009e3039330803c837f7800120759cc001208b8adb000030800ccc4638002c08008ef01c0a0820808001c102a51080d2080008b2048f4802408006fd0c5cc4800e08016390ec19880960800e170222ac8018115c7c006a080210d00073880a408001cf015e3083ac0bd3d800d2023b8c005c5ebdfc002a080fd8000c08012d10409f0804208001a500b50480360800e95001000800408004bd02f80880485d9a08007a01b3a400300801127173a048028082e3d90000b4804e,
  0x69924005a2dee98007208002dd030f3c801e85a47800366505d40018080127d0032ac809e08113e3001180804608114dd00290480ea080138100996080f89d9c9000120800eed1439bc81de0800f0d005a30810e085778100008482d208b85e3000050801c080351d0005888018630c4800320800f29061024801e5e83f800160a6a64300000c805608018552866d080480806f170009a080760879e3500012c814c080b639000994802407c9dc00a20860c0500005080462339940008080067f00567480fc379e34017e0800923204d80801a08103450022e4802e0317d00014080545300047880102b59a800fe0800b6511f914812627e96003e40801979001b38800a080199306faec800608033d3003b8880540800d8d078e70801a4014c4003412873c011a023700014008005d5079780801c090539b00001880240806df700cc0080380bf23000460814a010005ac80cc080312d001fd4800c,
  0x90b894034c037e3c00200812b8100032c842c08027c10b189c805a08ce8f30000208024d50088000618c994003abc23680014b92b100030080015b0b2390802a08032f9001ad4802476732c007208109790022d080700e1390007e16b9e4001408004eba5931c80404103640006080003d08004cf0ed301001208050c902ac0c806e08000e90b0c0080060809a550004848042080bf890005f0801c0245e80024db7cb0008c0800653134e28802e0810993001554808a0839313000288815e2015cc003c080243d001ccc86eec9ca68001e02c7b4001e2e2ae0002a08003f5024c3c80320800ec301ad9880062682340028080e99500120c80020801591003fc8801c0801aff0121b08012060444003614c700005c325c180006087bcc0016080050b00783080aabe619c001c08003ad08003d7017e450014080033d08006cd008f850066090ae9900001080947681f8001e,
  0x6a6c9c0058080215f02ef7482c608017f501a9a882fa080263b006a04819c02f22c00800806e7b000bcc8016080011b09cd8080a808000f1080010d07d191003008002690b04308066080058f030ffc80320805539000320800c0800e1d0029f880160804c0f0027fc80800803e770488fc80be5a91e000060800c5f4022c4802c0f142c000c03a924001c081224d0000e48048080026b008a24803807c1b400220809d9f000588800e0822067000544800a482d78002c08008f90a0ae0800a08021950073d4806e0800e17002ab0814809f420005c4022c80078037a98049008000ef0800527014f290086080273703f8ec80f60802c2f0b9aa080de082fa3100004c802a0800a31002bd0806a083693d00012c802a080008308001f7056f2900a242c50400ba4e09300120c11eb0000610c2cc0044038ecc004e0801079110bc0801808006fb203ef0800a353e740044080006d03101c8028080027701b8f4801e08005e740c2d88092,
  0x80de3d000b688004321210006c0ed168008a2f39c4003609b77800540801b250010508048080002f080004715fea100506de980001608020110275648006080483d0004c8800208547210000dc801211ea60001608b3f5700003c800e095ea802702b4b78007c08006113cab0080086cdf90000a080b5010005dc803c08007b502727c80660804e17013ba880060800829682a4c802a1b0be8000c080079d2a0ae080241236480006080890b00552c800805960c00460d9110019a3d880c017409215c013608007790107b880b42189400006080227507f29c8078080069d15b454805a167970004e0991bc00020809c2f001630802a080051102170c807804b4dc00a2080bab5000818802e0804429001374804863e76c002424834c00360cd7e8000c0801307001a708062080050b019bc4804657dce0001e08058ab0024b48002080830b0092208006,
  0x8003a108003c7004bad00820f2088005002cc3800160800bcb06918c805441277c00420800ad907efc0801a080119b332c14802a2ead28001602befc000608005a703318080b404ff38000230cd6400ca4a6580024e02f88400042e0f74000608004c70644d086aa0804255016bac8018080038f0422ec80184455140070021264005a0801ab100b928803085f4b8000c0800095080031d05325100a808107a5001bc08078183870000601e6e400320f99a000060807c370163b4803c08084ef00058c802808001a500adac800808010a50014bc80be08054df00120081c40800449012278803065e91800040800101145dd080080800a614e7a00800a08a8f4002c080079d008dec8028080359b0890f48006080259d02c358803c1fbe400078440f70000e8306cc00a809abec044e4e26e8004206f66c006c0f7c5c00c80809b770001c48192,
  0x10985400420549900024080010f080015103c409001aa3ca1400641310dc00300802519001224801a2dce080018080220f00f068802a08003d11219ac808408069010113fc804608001914190a0801239006c008c6f465400180804b6d0105d4805808035c300d19480200800e4b00f63480c4080a7450004ec80e44fafac016e0800abdc831a88402622a6400144340a4001808000b50791b4807808000a735f36c803610226000cc4fb9e8000603821c004608000a7080083f01daf101c208074fb0002c480ec2477d40024020abc001c0888111000084800eb35b98006608001a53525c4802e08294590000f0808a34e894003608000ad018b70802aaba1f4001a080a8b5004da8800a08bbe5b00003c825a0802735000b00813cc902b8021e35b1b40066081bfd100008080a8080058f01bcb082106b6bf00022080f18d002c348044080469d020d64804067d4cc0044,
  0x1e208002208020a10288248042080023b5b716080140800833007648802a237be400060802da90b25b8814e0801b9105ff3480380860a4001634aee000900800083069fc0805a082236f0004bc8432081f9db000a6880de08001190315248050080224b0043e4802a08157a500017880760801b6b056f04821e263e7000a60239ac004a36ebf00046080016f01a64c801408378a900007c8012080064d00c1e8801e081b4d300017c80d60803c4f04a070809e0800347032fe48006080552b0223b88004080076100642080080801a2109a8d0802203e0c4004208025bd0ffac8800c0a8510003c080013d8b4bf88002246c3400900841e63000584802408000fb080022d077f6d0144199cfc00be01f2780540080268f0af7e881c4080110513ac80804c0803ee702f9b8804a0a98dc0076080074f0073f8809808007bb203fd8804c689ca0000e080032901c2048004082a11900069c8014080095f03803c801608005651f46b8802a,
  0x80025108002bd00f0a9001e0804d8d0003cc802616ce700036080380b0017ec80300ab82c001e050248003c697a50004c0f39d80042080073702c1548006a1164801020337bc007408654cb0001dc805e0801c2703ba0080d4080004f1458e880300804b1f007e288018024998009caf4090007c080179f0aeaf880800801fe1002378800a08021fb05562c806802e51400c408000e9268cd481560800b29021180835c08049ab000ae8827408009c70041a08012080048b06af14806870b0ec001001a4e4001a0800fd1006aa8802e080006d16524c80303457d4005a053898005c08000d306b3f081800ad81000580802b6d0006c080265bf504000c08011ab01a98480240beb7ef000004800c45842c003601caf001263ece04002e08007d32c8c08801808027af000c78802a08004d5084954805a081d7a3000870803e080c72d00181482320801d2305709080500803419002bf08024,
  0x819b7d00009c808c17425400ac05b374019e090555f000030804e07e45c000628bf780014af61c0000a03584400ea579bb800b6189cec02100804c070004f481b60213e000280800dc702ffd0803e08026c301fe5c801625dad8002c0915b0000408a418f00001880b009476800040820f230004e0805a7970c400b00809df1002be48264080023300966480a80800167019964817e04bbb8005a34056c003e08008c301698880340377a0003608005990033e4802008000170c74d4802208007c3d0587080f808001e703b200800a086aef1000144801a0808ad7001808803434689001221dfdbc003a1dbea8009c5ef9e00068080abd30051708028027fc0005035102000be081b05900078c801a21b03000f6441614041e080107b0292f882ea0837e110002bc804808029bf0490cc801008006ad003bdc800c08011ef03483c802a,
  0x86346900005480140adeac001808002b302591c81f603f3f0005009d630000a0ae864000e0958d1d00002080fc1eea88007608013ed000d2c800e0306a0001608020ff00264c80420800419695eb0816209b1d8700000c804e08006070081f0801a0482b4001008480400060c14d0001406f5680054080098946b56080900a9f00002a08001b7080062301304d0246080080f0183e0806408000fb0800191024139032c08046b1003b00803008ac5af000020800a08000c5054b7c80b4080011b00fe1c801e81f8880132244b6c00d4080042514fbf4807037d964005008004cd0217cc810e08f2c000300800821106ee0801c08017d50da748806008212f90009788096c2c19c0006456e100014023bb80016080035900672c802a080015d950fb8803c646c50000608006d90669548050080128f015824802208000e9080033b03486100360801b65030dbc80180801e4900bc64801208009490212a08012,
  0x8059b1000368801c0805293000cc0800c080051b4d56f880080804c0d002528806c0c454000ae080f44b0036a4867808001a3048bfc802208000e508001b703099100b40800e9538a52880060802da90024cc8026464930006a0801ebb0a2d74800608308030002d0800e08003df0044bc800408000ad08007eb01b57d005c03db1c003c0801ecb0566bc810208024a1014678804c042060000e0805ffb000a1c808e055fc800080801625004fb880700801d090cc678808a08058bd007a348018080582d000324801446ad1c00820805c7d011f8880600802bcd008fb880605730180030089e42f000048804208131c500024c800601e138000ec4d6540040080184d026c7c809e03bec005d60d52a4002207d790005c08006831e5b188004082e1c5000390802c13022800165eba1400620b729800100801337001b7880d208057610093cc80440802f09002e0c802a0803659079cd880060802bf30145dc800a0803e2304b528808a,
  0x80326300d7648008a4032c00342988e400180801aa718fa1480ba1a2c5000440a0408001608029650151bc805a407dd8002c08024dd0b47f080769ec82c0042080146f0033c08090080002908004430765610026db4cdc0018080022d0800a13006c7d006a08059ff00f870800c5bf9f80024080159b008550803803da0000e475a17800de029794002e08001d35dc96080300800427055440804a032da400ac08018e506ebbc807edc9c68007808012af03ec88800c17361000500800cfb0017b08028080008b0dbde0809206245c0010080b31d0030cc80720442080054c54a5002220803ab705e7ac80ec08058f9000614802201bc3000ce09b9b401b408410770000b4802a08016eb034ea88002080091d011494804208008410de2b08004063ac8000828004800060aae64008e08003fb01a8b0800e03ec4400c4c9ec1c013808005d1008c7c8002,
  0xbb8e0006408001cf05fb98806c2412c000d4d7f138007e08031c700085c800cc8ecfc003c080da15000e2c8078080359b0033948052080264b00b7d8804a080041b43a4948072080796700040080be095634f00000c80da5bd6f0001608331af00006c802408003f5785964800c08000bf08001cd0174e50068082a48700079c803c08004d50e659c805408002c508003a90081650046d0e7c80266084b9a700025c80ac40cf5c023a08084f70023108044080185500cea880062e573c003408019ed04527c801e080143b314868806ca0aa6000140802b330034e8802ab43e4402bc0916c2900003c80de080052f006a508006071a9c001a10000611005b0802224dbfc00240ab907900000c80ce0826f33000578802a14c03c000c35518c01080801aad00262481ce807eb003b4080095901af488016056a540020142bc4000a02b06800120801da501e21c807208023e300900080a81874700012,
  0x80696500029480c2063e80007608077350021b4829408003b903201c825e080412100aa7081140805d0b018f78803c080134f01e09080260a3f9c00241fc954002a0802abb008b888012035e7c003c07874c000608aed3700008080040ea318000e23b64c00067da530008236453c00060802d8901c2c0808607c334000c01a28400ae06034003d8083636b000770802e0807a27005fac803857e66c010208000e301afc0803c081fa5d000188802e081c4bf0002ac801e088b0ff000030801808000a30d38008038cdcf90002e0907dd300003c8068672904003003e8cc0016080489b00169880060800a5700fd5c808a3a0218003c0800d8d004d4083ae25c344001408029a107b82c800a0802a8b0007f8802a5a0f54001a080028d00d6a081a40acfc8900000880220800c950e4b64810a07e980007c0800b2d045af88050080078b0021c88082080047f011c7c8002,
  0x815c130028708010080020b0dc9b0806c080058f122448800c080112d01eb4080a80a557000c20861b790000ac80660806493001420802213f404003ed8d6a0008e080013711fe8c805a0da31000660504fc00624c37800088080d4f900057080680a34e001a208008bd1b885c8224085bf40366080862f00209880220c0c54002004799c005a05bbb0003a6669fc001e08c915b000060802a08004eb005004801a0800611134408808e0809b27006264803c0bd324001e08135cd00010881020920e6900003c806804ba0c0012088f461000070802e94f7f4001e0801aff002bc88006080044512fabc8056081afbf0008c0807008002c50056a080c80b9570003022cf900054070b5800400800eed6066d8800e05281c0010082697d00027c803e0827e51000410802202715c00e6476e000030080016f0264a0805201b804024c08b3aeb0000548030,
  0x293a8002e8cd27c000e08511af000170804c080149f01a238802c080986b0001c0801001b1e0002c08001a311a35880e208000c50ecebc80181dbe0c014608001cf00ae98845a0801ecb0011648038031f6c001808856390000ec8040080124700743480020a6e7000be070914006806070401242e55f4017a08164f50001c88032ab26d4009006afb4001e0800d8d220ce880060801cb50476ec801008b3b6100006c800e08005ab0200e080ac3a3f6800a80800f670017888066338934007a618b98003a080289f00387c8014120afc003c08000a716b28c803004ae4c00060803ffd01bf98801008003e50dc0c8802adbfd1402241862e403e20801223007b18818c080678100096080980800c1101889080104d3490003887d6a00078027130003c0817fb3000a58800a63b094001a4f80d00012060d7c00040802be7096c84807a,
  0x7711f8003208dd48f00001c80a6080017b080025100d399042e08005b30bd2d4823ecf3cc000240f8b6800240800fef00195080c808001fd080023309eb61000a023dfc000c080146f01502480320811ae50001f0801c020e680002199e04000c08024d70079dc803608031430004f080d80ebc6001de0848b5100018c808406fcb4000608214c90000f0800e08760730000ec800a080d5c10034e080240800ed5000f78802a06953400300bdb6400120804c3300048080024bf35c007c08290bf0005c48024a6073400020a41fa900000881860588ec0238080065b28c9a480026cca48043e080023305654c802a0800089034fa8803a0833485000504804208238870011708038080999100028080ac08011470949c88062b3b83401c008004e107299c801a080033d0049f08046080156b030bf4808a30c2700006080507100eebc801a0800cc70e249080040329b8000c02a210000202a1940042,
  0x800a7f57c920804608002e7036d44804e0f2ec800b4080018d0a1eb0817c08008a50019b8816ca8078001b80a0a90037833aae0003409e01a300001880ce08041ab00082c80340800aa903456c8014080048b006374802a020428006c01b9e0003a5097fc001a080024102fac88046080002b98c43c801a08091c10005c88064080dcb70013b080206732b0000c095a5800100800fd1194da88050080004908000b322a999005208056ad0135e48078080019915927c80660800e2f007e78804e0ab9fc017c61eea401c0080087102970c82c419bfb4001e08002bd0706e0804a08173ed0001ac806a0800025080005311ae29002c08003df70b920810011f2200042ab75e401bc081135100134480020800641234a60800c202e080006081510f001dd4800c0800af11871bc80642efe3c00080801b4703314c80e803fe94000e1679e0005808050450156f080128b61f40026080013d80830080dc,
  0x29b64401380806a7b0003fc821c14a1a401a4080a6c100021c8120033b0400aa117bd8001002ad98000e797e8400100800dc70077f4800608004fd24cc00801404f7180036053dec009c14e45c00ee0803bcb002e3880a4080048b6043d0805a1508bc00300503fc00720802443025978829e04a9dc0032080f0cb000308847a6cb254001659bc9800142350900016089d3bd0000cc8008080078d19f9b48010080373f002304807a080729b0006e0805e08000a30b5f5c80120803d75002400800c080259300e1188072037b2400e0080127121f38c811a6e7730005402e588014408066d1018da0806c0231b800160800f6b0f0b4c802005750c000a09010800121a11bc005a03d41000120edbac009e0801d350054708028080649f01c80080360523ec0032431b700034052908003cb3d9f00038,
  0x80090500f700802408006bb002ae8806008000470c564880f0086e9ff0000c8800c080888500040080340801933002208801a08007cf008764810208029ed0017e0837608015bb03eb14804407badc006008378310002cc8016080010f028500800231c8ac00604cf12c0040319524008a074a18005a221eec006c23d24c000e9ea100003c74c1e8020a0476fc015008002e301bb5c808a085f6ed00004081068e5e7c0002080163d00d030800a08492670000cc80060804f090015f0801a0fb4740046080132d002310803ca44eb800240807d090096f0802c1250d800ee01e5c400ba0800277071f88837e080e653002d0c80440800cf700139c800c053adc001e08001d30df150801208ee6df000064801803b914003629f51000340949080012021d14000619ea6800440813df9000290801c8c3b38000808007cd02a45880720815f97000fa4804c,
  0x80121d036bd0801a7be29c00180c9304023e080003506b610800e080814300c5a4801c0800f4f00c9cc806c080078d04f014800208001390616c0804e0b51d401001d901c007e08000bf08005150205f9000221ac24004e552698002a096674002e0800edb002298804acd70a40046c4da1801b80203f800a225eab400c4081406f0001a482ca080003b08001c10b34790068cec2e8002a06200c002a080177b077e30803c08080d7000aa880460803ffd02d5f4800208030a900a0a8800491d0a000fe08000e32cbf4c804c0a6ac1f00000c80960cac200024080a4c3000f1880125240ac00f8cbb574005a08005f32c3710803409d00a5000018805c07d1b0000608354650001cc801c0bffdc007e08d99000f608000890a39bc80c0397794025e080074b0131e880140806e290192a0807205e924000608028d90015b08018080044500dc408030783b600030,
  0x802807083f4c8026080681700acd08066080582b00173c804c080d16b00075c802a08325d3000078800208006b9016f04801246eb500004736e18012605d2f40212b2ac38000a1f3194007a087ee7b000050805a1ce5bc001208b7d8004c08000830800095a2cc6101700830bff00074083360ba7b1b00000481080803335003d9c80480809e2700b7ac805208011d73ea63080062a5ff4000e080380b00045880708b19e800a4a6744000fa8a3bdc007e080026908006b900c9f1001e081d8cf00054c80065f584800a2b44ee400320816999001fa080c408006f7085c68802a0242ac00080422a4004808002ab008f5c81600802273117d14840ea59df800260c4c41d0000048054080358f000ff4801208026ef006a90807c05875800d208042b5000a44801403fa24002208226b10004c880244564e0002c2b0d98009cbb90f000180274a0002a0803109015194805e,
  0x80005302dc10807008000a7080011b0490514042080017f080029307461d006e08008f5becc108078658f6000a21117fc00763642f0005a08006cd01efb4808c08003738a26a4821a3060f00002080006b08006170394f5010601dd60003893763000101f41f00120024b70021cbccb38015e20e4d4011e0a0da000140800fbb10d5e880ca08001d300f294800208051e30345a0801c08002690084a880980800fa30028d8801c080019908002bd018241001408000590d7d98802808007130058988012080046984453c80484d05bc00140800c5b0015a480720800c2f002258805aaf177c005a08000df080056501f5210076072564016a08372430005e0824a0800a7f00d05c806c0842dc10001bc80e60b05f0b00000880d6447ccc001a0801139066358808808199190000a8831e080035500897c80440800f430646cc803a7bf30000026cb90c00a208002f9007978802a1466d400400df9740032376d800022,
  0x289400010aa1c600074201c58004e9c022c00a0081a11d00069c80120808405003f4880088e55980034080035f0120c08212080739300440c80cc02ef3c02d608f5e80022099b94003806b83c001e067e58003a041f94001e08188330000d8801add8eec0162022f40001008001eb063a2080da080bacb000bec8034083a94b00060c809e080039700c898800a080094f03963c805a14e980005608001012a473c816e0dce0801a208028df014b5c806c08086d7000b7c801e08079c9001fe080084ca3300042080202d02278c850e0801597000d50801a080253d0054bc801c08003cb29dcb4807848aa04006e083a68500023880100c5a18006070f488003608007514daa14802c02fb64006a54fcc0000e0802b3d03f4f4802e080236b000dc8801a127fac0006327a58004008005cb00292880060800a3902fcc480364972500080,
  0xc99dc001e080b951000208800a08009550053ac800c06b6c4004875432c001a12f868001289b93c006a080041b00a68080148f4db8006c081bfe30000808070080585d0110a0800e0800f53000ff480100de87c001e08223cd000588800e080118300352c80480d181c016808146870002bc804806268c00e4080172700bfcc803c080280d03d07c809a395bc800721fc77c001e62566800200801979006d8880ea08021b30ec41c8226032838000601b3b4003e08043e10012e080120800233080025f017e9500b469f44c000c570fdc010e0801db700086080340816ceb000b58803608f4cff000054800608001a5a2a200c00607146c00e0080065300c53c80a804904c003a0802a97006f908084b2c188003e207c14009a3cf1f800900800f256646c880e408013ed00eb508174080add1000dc882640845ecb000360802c09f56bb000008805a2efdb400ea,
  0xef6a80076087a101000174802a080b4dd000e28800666a8b402300d2064003608002810d2e00800a07faac004e18fd5000420802a8300116480e602bd00000608020c303463c80360930280022c26ed4003266676000ac0800bb704d65880e00801079004558802e08013ff000e34806c08003ad1f3824806c08000671b70ec82000860d2500014c802408229330003dc818a3b71200050097dc00304036108010210008a500663c8098740f3c00120a22e0001c08002390f6018806c0838f230001b0807a08172670028dc805802d324001e0abb70005c0800f4d001a18801c06fa800038052270005808005b349c0e0800c36775800380813dbf001fb881607f6fc80132080463300063c800e080cde5001bc8802a08005e717a2bc8012084f0db000220830ad98a14020007fa5401c002aabc010e080038b00b6d0809e08f8c6b00001c8048,
  0x496870002e08006ad1f3a4c80662ddc380030025c38000e08044fb0008ec80aea0ec10016c081ca8009808017ff00a928802e3c8d54006c03372c000c080082900227482520418380006100007f09d224808411ea9400080800035080014bb74bd5001608078bf0023e880f2082aa5100005c806a080018d08002510a8571000c59cf88002609f538900001480120802159001f58802e0801d41039d74818e023a70001e03d10c0028082e4cb00006c824e080188f09c87881720a774d500000c80740803983039c2c809a02fa18008c08035090107b08168080017517cc6081749e7928004c080c2ff006ae08008d07db000100808a3500c150800e08005990028ac80880818d4500249c8056082d57b000118805221534c0012080085d006db0801e3ecc040032080016f03d4f08028082a2ad0001e080260800dff001b148052078a5000aa01aedc00fa080148d01a8388140081bfef0001b882e8,
  0x350780010251d18006e1ab1d400960814bb70006e080ea0821c2b000acc8162080378d002428801830a748002804c698000c080025f00def080320801ad500117480040800a57001a34800208007130170c0803a0800f5b64df1c800c473c7c00f2080277f0092f08118080024107db2082463fb6f40014081084300023c801808008593aad34800408017090064ec801e091a973000018807a08009a90200a4829e08005db00be98806e39d9cc00461b6ea000ae0809e6f00e244800e300a28000c08000bf0800347054af1002e0800dd300ff3c8096080575f0037c8801891876801a056e8e8014246a13c003c085f8c01023a4aa8000204d7bc002403e4440048080006502371c805a0465c800283e0aa800de0800251092394806e6155600384082d00d000068808408114b90001f080ae080af6d0062cc8018080047f0e9c54801c5a5c1c0002081ee1b000188800c,
  0x801c1909d6e8801e08142db0014b48096080109d00cb20812abe4e14001a08cecdd00003880120804e3702860c806411e23c003c1c101c005c97687401c262d4a8024a0811677000294801408001b10216c4801e18cf4000160593f400600801807000f9c81400809cbf003d3480cc1cd77c024008000e9080055d02648d002208004250aace8806c08000fb0e4de080540800b990227e8801802110800201b38480022082171b00008480540800d81738d5c81566173d0002c01e9c800543780b00066080013304ef34805e0333a805001116680024be8020003008048a1000740800c081ec4f000a788070074598001e4896840006049b00008602a3c4005808012fd026124833608004070ce7d8813e1ee754000e08374f9000340805408162230027c8800419e4500014200528006408003e502cca0806060f5a0002c08094090003b880c0,
  0x20604007401c96c008a0800af30034f080ea0818041000ddc85280801247008f9c805a080101f00267880520814ea30018b4803078a11c000847b51c00362816d80036c78674000a0800a67016d588018094437f000018800c08000470800185050d31000628fc4400144915c4001c2407bc006608001eb00a84880540805539001bf0806011e95000300801b9d0021f0803c080057700757880660498cc003208009fd03a6d880169fee5c00240880b45000054804208002ab009cf08024240d38023021e6480028029ce8004823fb08001e0bb1c402466abba001640471580036b6ed14006a080004708000b50d117900025af5d40028296ba400de24ad2801bc08151270014108014196948008404a92000226604d4000ea3a300004c08043ed0245288224080048101682080160823a1d0001ec80300240fc0026,
  0x8000bf0aeadc801e0806e7500069880ac1c1c4000cc080016707504881b2080a7bf003a4c819c080061f29d3e4803010da0c0014080ac2700b65c804208065b901f480809a080259d07bd8c801808002651d102480020821fb30004e88006080018d080029301d72d000c1f25cc002a01af2000120806c7d00589c80060807a1b00155080a2274ad400181dbafc012a08cf58016408991e100002080ac0800e2f2311088188b8ea58001c080c32500564080120800fb5007f74801a08001a54c5128801c08220850002708014080014b00ad3880c663b2e405e008001250185348032080610900d0b8803608445310003bc80180801fe10a8a5480303a343c0046141810000c0801b73086058804e5f319c001e0800233080026500ea61011608000610c2c2480220214b0001e080037302f4e4800c0800aed0020ac800e0814057000580809628fe14000408008590235a480f611dde0000239d8ac00362d20f00262,
  0x800199019f00800a0801e71002094801208009e3004a5880ae080072714b41c80560c5a40027c08010af01e05881ae0800397005fac81ca14cf9800fc080030503aee082b608085a900e34c800c214ecc0008027154000405144400560805ced000a58806408021fb0677708014220d9800040800cfb2c3ca0800c080ce7d0001f880c8079c180064248d90000808000830fd5e0803408000e3018108804e3412ec001e080134f0020a0805c08002ab007a4881b628e08c00b2080009d08003ad08e87900fc0801933001260811008044000240c7ad8000a08002e70420cc807808001a500a35c80e01773f4018033e3e4006a080006d3dbba080c20dad7400c443953c0126080bc0300013880181f4f8800204b6c38009a904af4001a080215b011950801e080052f012d848024030b9c002a0807fc30004a88058080150b003e5881d4048f0001c80800abd112b90800e,
  0x800757002aa8804a08b2a0300002c801e01c018024c0800a2105adf08114080558500ccc882b8080045d06f3c8825208051a100751480180ad72c001c0800a6107119c8068034edc00580431c4005a07d538000c08000974b1ec08006082556d0003fc8008092fb7500001c8046882df8001808000fb02db8880487b463800360c7b24004208016eb019d588008080002f0800053571f89008808035bd023568808408009d9003840802a08008c317100c80f60f66000024084bbd7000048805a08000ad038f1c82d8060fbc012008007f709c02c800a08000290800511176101000ca19e08001a0e9794009a02da80002a08082df008d0c80d8080005302f6ac80800809e170030c48088080629500101480140801cf30017e480060810a83001748803a08007c3007674805a080609d0058b080180fe46000320819ab100063480100805f2700051c802a08001076845e8801e0801d3912d914802aceacd8006608294bf0005f48056,
  0x8052090031ec803c085d2bf0001a48030080021d02c7fcc06008000ad08004450271d50108af5054017408000b30148d482d80868dc019608b365d00001882340801a2f1d50e0800220e16c000c0800ddb00a2dc8012080015b60f5e08048080013305c41080160800c7321cbac8026080696b011938802a56b96c00100803565019c4480aa08002872f84b080901c0f1000460814c1100017480e00800bc300178c80f6103328000408500bf000090800c54fdf800540c10500018080006105868080480816a9f0000f0800c080b1e500037880920f61ac005410826c06a2069d4800b2087df030000cc81040bc7ec00183bc594004608253f3000120802408001910205c8800c08000c529ff408054082e1ef0006488006080045d00e934802c0800b15001e7c803009e35c005806705c001e04f7b80018082e7290000a8805008007610d8328800408020ff00093080aa080025f0408ac8004080a5a7002a0c804e,
  0x8011ab031884809c080025fce72c4808c0802b8d00533c814e0802ab90031208044909e08005a08007610cc3bc804009f00c00720877efd0000c080060800d8108a45c808a0804e3d02f82081a02cc2600024664f58002e2444c400180800e5701142480381616ec002a0800815106208800a5f295c002a0806415000420801a0800d870596148004bb3c5c001408041650005ec806a05dd6802a00383e801040800ac105f0e0835808002f500fd508050080006d22c510802a08021fb000f8c801c0a812c002a08003d100fe1080840801807009b5880804ed658002a256cac000a08002b30063c0802a0830ce50000fc8090096bdaf00002480680817a1d0000f48010080bcf3000354801a080492b001348804c09d710000208003295c34a4807e0800623576050804c22d9e80014080075753cab0802421176800ca11784c007a50e70000247a39d800281532b8005a,
  0x800b890731fc80823f393000080800e1d36a76081a2080047f044a0c808403b424001e08b9bc100001880aa0809f95008fec80060800a3100b21882d60800f4d001d8c8076052c200020262a200040080020b01386080020837403000424801c3000003986a14802004739c007c0800bfb01f7f4801874e20c001a030e18007e04a72c021408044230004a4801a12e8d0002e0c58d40050663e8400040800a491de4dc840808002c50215ac8008081b761001124800694898000061931ec009001a9ec01b640afc800343ceb80006008007ed0099c080a2080017f06287480c60811227000690800e082782f0008a4807e0800011080050b236159002a0401d4001c08001a5be689c80020805d41002cc8802a08018491128f480be0259f800380800b57006f6880be08010e70068c48018bd024c003c08025b100d97480bc0808b09007f24810e08008ad1ed09083e40219b8005e,
  0x802e3f000d6882d2081bfe500008c82ac0801f1b00b60c80a645a4700026531f8c00221a7ea000140863d800601733a8000a4bbb8c002a9a1eb0002c08074b700122880280802acd002448802408001af08002dd00e6a1006608078e50003b480120800f671f3fb0807208004cf01e23480e40800eef3b589c802a08001b101a790805acb4e94000808027d10123d4808208004930031088006080044f27b4cc8018170094009e080006b07657081a208068e1000a2c80180800b990a7b7486cc08001df08002e3008e15005a52cb3000080800c9d004a60802208124750000cc80080803b0302180c8012024a18001ecddd7c004e033530000a083cdf10002dc806608001014515f08002036af400a60800557643620801a0838ba50006948006080149905cc60800c01d018003c6711b0000c59f4b80036085a1f100007c801e0439300052a6020c02ba0800bdd00558880ac4776600176,
  0x42a6c008a08001bb1cd7e883c40800a990168c0800673413c000e0883180028080ade7001638815e162014003c133ed400d208001c103eed080ba08005b30150f481f2046da80064080694900063080240800eb1002958800e083f7b700032c800a080201d001278803c08097d30002a08066090ce0b00003c80320803821005230809a23aa74005603719001060eadec0174082841d0002dc81501aaa2c0096080004908006bb054151002c05b5280078100001173eb08801c2e4df001fe080130d01b48c802a196d4000961e5cac0044080150500151480a2c0837800461049f400560800c11437bf0802a0803af30340fc80b40862c4000a0806cf5000540808c063148001208c9ec00966001a800d2080366b0538048138b9fc1400160810b950003a88062029dbc00060800287008f6880060a58ec00a81fbc1c011e080064d002cd0803c,
  0x820a410000cc802a08000d308001191c9ff90012092db7700002480200813ba9000fdc805a080aa39000190800a08002ef008304801208075e5002388803c0209a00056080071f0435ec801e0801c7300a918800a76806c00140802a83038164801c08000e92f532c8026080e951000ed8801c080085f14c4c0800e310124002a08006f10396d0803c0a95aad00000883ca0812e770007ec8032089de0000a17796c0078891b7c0060080024102682c800208577e5000298816e080b82d000944805266cfd8000c0802b7b098a00802008006490172408028080e7050005d080c6b58d7402601c811c0052234a8000920803c0d00140c8052080065b530b388002a18f34001008001b70194ac802c08018b3088ce48024357394006408296b9000084803608009ad00594080c063924000f008032b30007208012087814b00011480080803cdf04543480540800a310022dc80040803277010c1480f0080c8390001d4801a420fc800c6,
  0x800829013c5080260a36240004080e279000ad4801a081ac33000b68810282f3640126b23b6800d0027678005c080317f0297e08006080203300a1b48046080032903a4e8801e081f0c0006080001d080016f37b00100080800fb301e970800a08389dd0000fc802a0ccf4801220822855000124841e93d158001462b8e0005208003b3020ae4800c081270d0025a4809c0806e930013d481fa080109300470881301877280038bd6368001008005c90117d880da02c804004803fbec0022081a7850004808062080007f11519c802a0800e2f2becf880220801529003ef4801a080122905ed5080240803f59000398800a08006f11dffc4805002fd8c002223895000ec0803d6f000c08805208005512090c482ba0f3ac002b26b141c0046080006708002690c201100ae0801475002f348120115b2401b80800509006f34801208b73ad0000a08054080014b08001f3054d49002212c2640036312cd80006,
  0x8002931575b080060801583000ee4804c08003ad45b454801408012cd0a76a4805a080559700035081fe01b8840168080048b032b1c805408096c1007b64806a08000351626d880060802519002364804e0802fdd04a340802a0c0c9c00321f88f800040800167014d0080061b0c9c001e08010510b416880480801afb1d9da880f808000c70fe3f8803c2a6ac000b80814801000270803608001f708005150175bd00983e194400fc08030fd00412c802803b94c00384cb9c4000a4c94b8002a08000a7084ef4806608006f70023e880ce0acfb400ac59291401105c30ec002e065898003609759c000608001c9016f208056080ce6500301480820807a6900057080900807d8f00e43080de0800eb7004ca480fe2a8638004c08002a1783840801408276830004d88028080429d001428839808005db07e388811808e968013a08021c10a397c8072080521b000ef0802808264e30008408002080062b76bc7c8016,
  0x8009e30020b4801208003fb0107c0803608092750002fc8018080943f00af9c808e080c6f10044e8828211b0a401ec0896a930000fc80600800eb900909c805c504c7400ac0800a3900e6c4800e4615c0007e080010700ef14801e0b5015900000880124aaeec00104ad4bc006003fb94002c2edb9c0022080049d005538817408000c5021d8080920801223002ecc801840c8f40006080079d091820805808009eb0023d08050124bb0003c08130e10006e88312518d4c0130080611b00564c805002834c0046080f0e3003eb880ae2fdc2400c61000097083040801808003d17b8df08240080195106bc1080c6080a83b002d2481ce08006410218b8800808e87d5000058801e080314b03044c802208018ad007098800c08001eb080028103924100080ecb10002a19a7d4003008009ef01d5f480460da6700026081452b00094c801e4e0368001c08324710001b0811c0920c8036408009250732308200,
  0x80f07700013c803a0800139a68438809c080004908000d306ee81006e084584500005c80160e9b38003e080247d00383c800c6073dc001208034a5033bc080480800d0f00b1b081cc0800551004398811c0801a3f0042a082227e91e400066bc830041a08007eb5f871480f0080103f000e24801608039bf0092d0800808000c51070c080042e14d80036189894000c029f040012080ae13000b70800608046df0011c4809e0800abd0065488070cf95280068b7caa8000a2373cc005c08086ef000cbc801c086191b00009c805417d71400020800935a76998816e2ba53400b215e6e801aa08002b301e26480da080041b57fc20801277bce4000c06068c001c08006ad005c948054b0be0c0006080115f0159788018082b6930005e880bc08046f900251080be9b59bc00501737ec009c0801e49002b2480f4124a4c015c080336700092481740800c6d0065dc8080080587b0167ec8048,
  0x8001c9027e3480300ff714021808021d7012b2c80043ac77c001a08f7181000020803a0800b232557448020c48db4003a58b7c800300800119030228804e0805f7b00840c807a0283e801082f9cf8033a08002770387fc80d408064670003a4803408026cb00096c80060afa28001e08009771f0194804403d81400780800a570443b480220396f00024939bb80048087258004408100c3000290801e0bad1c026408061910123a480760800cc72f8ce0808c08010f1004078800c080394d01fdb080040395b800183446e8000215f16c0012080f281000490805e026d9c002a0b97c000a80800af3007bf0832c080c71b000a18814e080061700617482828b1f28000c8bbea0002a02ff4c001e0a62900014dd7758008a0800c0707ba04803c302aa40058080ba7f00111c80260d1de0004608009f50064ec801409fea40060,
  0x745cac000c210b84005808000130dbf2480c208028db0ddee8803a0739a4001e08005d1060b888002023d14001e0800af1048a188126083cb9300004c81f00800b57002874802402a06c003608015bb11371880140b54e0013043104000329d4704000c0222f4001c080e84f003a2c80020807835010568802808023290624a8819a080260f008444850808000df08001f303216d006605d0480018046b78002c080188500eda0800a080022d3824dc800c2479bc001e03379800140800ac1163690803c08003050099e8802a1f3c6c00160801c090a6ed880186f13f80072119f1c0002084148b00008080400805fe300030080f2dbdae4005808af85900002480de08030fd00933081560809829001aac80208786bc003608000e508001a5055919001609068bf00003c80320800cbb00d9a8804808068bd0016d8805808003550e4c78803e08f3a0300002c815408039b3000cfc81286bbb7c0034,
  0x1ca9c004804603c000c080087100f19c839a080008b07c0e0802c071df8003c0a5a700028080210d001800805c08003a908003fd0053490004080006b0c1440806e08003970049dc801c096345d00000c80d808064850019a4818808013f303631c838e08001754a5a1080089ce2400022080c739002c9480380837e7d00004480220de078001e0801981114bc48006080015d160b008018080368f070a1080b4042438002008005db016588803a023784005008006d91b1f3c800a0800ad90eca008012082c9330001a48020085702f0002a4800a0800f4f0055f880140800e754b42208030080016108001cd01450100ca0801445017a9c82780902fc001222232800706b66b800180816589000138806e04eecc00102df62400900a3e19300000c805008079f300038c84840d1bbc010804539c000eae3f38001237c51c001c080134f0e771480500d4b4c00160801f9900af5080660800dfd037d4c8080,
  0x80013d061e78801a03906400281e843c00786ca92c012808029690aa63c822c083def100003c80c60237600092650a94001e1661c0003a080560b00e7fc80920801e4d00e16881540801e4f15a50081760831d2300005c801c0800c7734deec807a080006507dc188024836c2000540800683002ea8808e06eff4003808b6dc00661f3de000f60bf07400400563f40152080020b04e07080ee080391d00a9bc8014aace340082080061f038aa880425cdf54003008445fd0000e4809836f10c000426454c00c0080019908002870219e503660841ef90001e0806808004c1003370802e080007f08007610211ed002a01a16000b608085a5004dfc8022080004fa77930801808005573fabc0807e01a58c011c020b54004630000035d440080440800dbd006fb8800a080f3af0001a480140912aa5000014805202a61800440800641003e30800c12bcf80070442a58000e,
  0x800551dad1f8817c08127bd000230810e0800047055ab4810828ad64000429b854003e08011e70641e08016080005302c1e4808c0801d75000e3c8012080263b0a0c588040025128010801eb28002a08002950e1bf4802a0d3080001a080132741776c805a0800dd30039c8804008003c713ff68800608019cf0044f4800608005d1209700804a092444100002c80280840f2d000444800608002c5080034701a191004201eb04009e0845b001000801349095d9080780800371d24620851216a95c02040f3434000408000b3068b44801ed724d000140832b930004e8806ab7d1ac0048b353440012185dc0002a08011050b951480680800c5f00f34c801c04ed14000c08001f3009c84807408107a1000e74805202bbc0005c0804bcb0092a8801810fe0800420e449c00dc080a15300090c8038081f75d000bcc807c204ccc00500800ae70056fc80d0080688700eb7480060803899001a588090,
  0x80028300fef48002080d195000190801603a89c00125e2ea0002c782df8001205ee8c002a8582b00082081d453001794809c08040f902c57480140800ce500526c800a0812c5300034880c2080042d004ba480942b5204008c054f5c0154081a7370000e481ce08939f5000090844a01b9b4006c080034717712c805a03cff0004e38184c003e0800089027628802abf74b400e236a980003e0ba644001c080300100351c80140802f1104b2b4806008090df000dcc800a0b22900038085293d0000a0803004b70000540800eb7002f38802a0800bb700a7d48024039f94000408340e1000084807e261a38008c150220000cbf6c9800060816fa90000ec805acea4b8007808002ef031798800a53f2a4008c308eac00c00803659006d2481f82c1bec02526643b8007005b33800180866f6b0000a880060681b4005a,
  0x80c1790001e080680417700004152fb803a4080036d5e5ec080f45543e8001a080a3a90001f4803608025b1001598805e0726fc005c0806e81000eec839611651801065bda9c00a4069c7c00420805e21000640800a0812c950039e48030089239500002480020800071037898800a083522b0007448066093708000602f334008c08018350875a480220804ea101e480801e16b7d4001a0a2127f0000108024080d1bd00014880243f2c800016038364008a0800b29029f4081ee08428b3000484820865fcf4068009079c00180e818c002a08009e301e7f0803a0801c2d03f2f4801a08001f7080064100dfd900220809d6100987c800c6aba74002409fbdc00200df024008208021dd0018c080600800161080074500d08100320801345000d9c804c302664001a080253d00c2b080185c2460004008025f7000ae0800e1bfa04002a08179ed000fb0800a1b7e9c0054,
  0x42735c009010eedc00a40aca240082080009508000a708d229002a0800101080019101f075006808040870085e480a012f3240086669718037c08003b30e63d08132035d54011a080150b0f3858803208004e100c01480fc03ddcc004008179db000264802a06cc780002067654000a08007bb0f6690807a08006d304aaa4813c0805d5500030c80500810bbb00231480360636f8007608002f9036474802405093400d208005ab074a6080e6084f9ff00003480060800e5d026018806008003b9006928801202d46400f0133ba4016c080041b913974820608001670b3ba080dc0803b2301afb881b8414268014e08014d50060e4802c0bc9c2b00000480060f5318003a02622c00080908ed100001480280800199032154807ad4bf1000822b9a34002a08576a30000d8800e0800ed12944ac80360802719003770800a8128440048183744017a08200e7000c7880381e1c880034,
  0xb8ee4007a0800089cbd2c080e408303dd000098802868ecf800180fdb48001e0801349002d54803e05414000420828c8b00008c80180801855000b5c80b80228540182080b4c10033588178087533b000078829c03a990005e080124101f08c812008002091507d4800808007454127fc800452592400442dd1ec001c080a2af00771c800621a2900162080259700107480500800185b2273480ae08003a100e530805a08b661d00002c804c082818f00075c80a408002696469548028080082713e48c8084080119b1134cc80aa08018770013308022080007f08002f504121500b60442a000168aa6a400bc33163400780803899000eec8610080103d01a13c801e0b1b10002a080336b000f0c809c2854740080080901700e1ac807e11d00800a802b02800ee0800d1f00201c802608000f10100108046ba0c3c00060800755007518801459215000100800acfa88130800e0687340028,
  0x93acc001e080060d008b3080fa080026536c1a480620802b3d0021988012084be2f000194854a083700000c8f0628000e0d1adc004608002dd0617408006881d24006c08003552e19c480500eb8c40006080b1dd0014b0800c0ac8c800280b92f80012080478700057c801e081edbd00037880b00800683d684888046082368d00024c803608018ad006990803c08054a9000d6880207fcee800c09df598000a34f5fc00020800f0d009140802e081367900182480fe080152b00111881ea080025f18e96481b806a09c003a025fb0003008001670b42d080cc031c0801b604bef4021c52d9f400320238300016080e4e900024c801a08005abc541d0805a08ec005000014801e0806a3700032080180812db5000b30807c021978005608084cd000644801c26298c006e08020b900f308802a082a57700032c8030080085300824c803c080819b0007f48012080026909e638803a,
  0x93d3800b4d365f0021021b790014a5ebc6c00080824877000524800c4df92c001e538a18003c05b18001180803edb00e970832c036568001c03714000140c5468005e0808d3700de5480260806485000350802808002f53f8340802018c200002208027af000774803c08001f308005ad00ce6500140819df30000a48078080680901d7bc801e08001f70ed0108018087222f00004080300800d2d1027a081cc08004fd0115f8826a036054000605d88800260c18c4001608026b300777080380800679064a00801e0800c2f47e4ec803c080064105b93c80b201eaf800740800da302cf0080240800577062818805a0800355191f2c802808001c1080040700945d00082635c40010080082901b4bc8018080010f08005db015c3d00320800b110b86d080283899a001749447d8029c083846b000080806024124000187e39500042080edfb0041ec800404b7d40006080055d0252788026,
  0x8be85300007480300805245035b9c800a0f4b0000bc0801ec10101d8808e18791401b2080214900a9a883f60808ab30002248024196114000428b8640020671e34008e082f339000330802a944b8c003808048ef00337c803a080253d0f835881221f6c3400d808018ad00168480a80800445008c4480dc08088910002ac80aabc77180034033d8000300813283000120800608001a308001d30099cd003608053fb00091880480800101023568801e080483d009e7c81020802209122e0880740326b00034107fe8024808f4e800781241c8001208c983500001c80a80279d40028083bf7500003c810408053f301507c805808010b100966c827c0a856400861bac78001008011ef00427880060b985c002a08023a704333880262fb55c001c032cc4000e08028c10096b8805a0800377006404801208e4e8d00005080cc04494800960a653400540801bd9007e8c80d6,
  0x465ec049008006f1423114800808903950000f482400800b2dba265c81de08000ef0417c08012d1e9440086083470000608002396646e4807007230c006e3d964800460805617003bf4802a091afa100001880260800883db06c48064080033b2559b4803c687a5c0008080017f04f9ac803c332e1c002226a9f000060803979007a94802c080277f01c25c801008008bd00459c8032080380500d77880462f5404019208bc25700004881140800355104970818c04bc4800388fb628001606cf3c0014,
]

theorem S0 : RSFrame.seg 52999924000000 52999924998362 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004045550404011554515514011514504141555515455414514504400011510415410514504050514504104455514040450505115114414110001151454514554401414510101515415155410554541510554514151514504414554414515510554554555510115014110455514514514514515155515514444405451514105154450510511555555555454551515554415554415415555555555555555414514544554555554515455555514555554555545455415554555551155555514555555545555555555515555554555555555555555555555555555555555555555555555554555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999923991808 0x0 D0 7477 = true := by decide +kernel

theorem F : RSFrame.finOK 52999924000000 52999925000000 52999924998362 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004045550404011554515514011514504141555515455414514504400011510415410514504050514504104455514040450505115114414110001151454514554401414510101515415155410554541510554514151514504414554414515510554554555510115014110455514514514514515155515514444405451514105154450510511555555555454551515554415554415415555555555555555414514544554555554515455555514555554555545455415554555551155555514555555545555555555515555554555555555555555555555555555555555555555555555554555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999924 * 1000000 ≤ n → n < 52999925 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999924000000 52999923991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999924 <= b) (hhi : b < 52999925) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999924 52999925 RSData.cov b hb hlo hhi
