-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999617
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:16.427655+00:00
-- url     : https://prove2.me/submissions/dc3a9bcd-83ca-403c-b79b-0c840b35964f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999617. Every even n in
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
  0x800f530024a8800c080058f04149080423fb13c007208001c105290880183a02a8001408002a1006670803408009f520dca8802a2a3aec0012089c1000020802f27002e6c800a37f008001208049030103ec804807ec6c001aadd070000a08002ef5c75f4806605ae1001167595fc02f80805381000e6480060cb808004e8aa0ec00ce0810f7900403083d608006f73ceb14803008013bb019524800e11f458004c080067f1ffd70800208f246b0000148070081774f000f848024080d25900093c806e0858e25000148806a8bb63c0038227324007c40f9bc0018daea64002402873400140800c9d0013548040029b5c000e0805d00082c58674000208308ab000128806a080071300ab54803e161468009c08005a70043608010141d80007401af6800308117d800064571a4000a03e4d80042080018508001af0100a5160e,
  0x8024850377b8821c08007db0079b080500843c0900007080043e4b280092235d6c001607cd58007865b78800023c8bdc001e09c008001c363030001808086c5004500802c06a3e8015a0801d410381cc8134085024001208000e31ba148800408335d7000060807201e624023c080065b022d6c80b4080160f00bc0c835a0d3988007c353f70000c080049d01ebe8801a0820449001324805ad7c17000783c0500000c080103947de78803a0815da90004ec80180801b730050f48042055140002a0381fc009608127b70009c081280340700018080ccd1000c4080a80817959000af0808a98d61400ca081ad310008e8800c1174b000de0800d13006fe4801e08006f106cb288158080016108001a501b59903720800e6b009254825208151630006808072066ac4001608114350002d08002759ed4003408004e10a1454800e080092357d4f880241a29a0001c,
  0x804ab1006d90801c116d1800cc0807183011a6080e0080544102dca081cc080035b01ae0881104146280034080038b005340800298a64400dc1256f40072080016781702080320bbb440040086390d0000fc802608000970800251095ab1005e0f4fd400b0080659300071c801c0800e2102e5e4800e080003b080022310418100100860ee30000608020185420002a080fb4700045480c40a3193100000c80f208004a9004420817e08006df04b7d4802a5bf1100360148fb00066083afe70004ec801443df8c00540740140030081ec430000d4817208000a308000f101b75100aa02ec1c001c08007578f4c24805c08003050096d4810e0800acf00263080946413880014086449f000140802a0869bf500002c801001c7ac0074080139f054d4c800429beb400aa08013f3004ec8828e080194900286c8012080ee670004d8808a080a30900016c81180369cc002a080044f7bf1b08048100003b6412e0827e08564c00ee,
  0x83e7e90006388022580bb4005080d06403405d6534000e0800e75000f68805a024fbc0006081135100062880540f7fa0000ac2dc6c002a1d93b8000208008411fb694804c0a7afc00d811429401f205d58800080800fd100ed588216080138100aad4818408021a100071480140803af3003bfc805a02a278001e0c3d251000004801e080040715a5d080580829e970003c08072080079f1b516c8086bb86700022146d8400080800e9b0ab11c810640941001a60826c8f00040481c8081dc6f000f64800a056b80001209563d300000c806008009a3a7a2ac805407392c000208001af014ff0807008005db00d1d08116080834100224c8046166908003001c5a8006608211f7000b7c8044080289701c32480e8080128f0303cc806c0730d4005c080058103fcdc8040080151703f9fc80f0cd3434011608054550010a8801e04970c007e08005150b3f808108,
  0x8000352c1400809a084167b000054806c0802c41003b4c80300801181008cf4801801a90400383c1e2c002a0819c1b00032080a2083685100022c81560801f9d02129080040a3938006008008ef002e988006080085300378c8020416b3400100347dc000603c2700006084b9430003fc806608000bf027be8806cb90dc001a608000ef00efb4806a716520001a18b4f40040080108500fe7c8162051dc8047a082834500039c806608000a317a138800885a0f8001ed9ab64001002e7640038b131f4003c0806e170038cc802a1244c000120933075000014803a080c665002598802c150230002a080165510fe2c80d003551400de0e1360018c077f8800f00801a2f0ba5b880440800fb500196080ea0800fad09bcec80242a56ec001e0806b0f0008088024080045d029200804608000fb08002f905d5f50038080006d18ea34800c0caf0cf00000481020357280030,
  0x8006df1616dc80420800907006c48805a2f30640030a311fc0002c9955000120283dc0024078e8c0058080016700ef94809e08002230800293014849001c351720002a2196fc00260801f0f0009808040080c289000900804e0802fe7000e4c8068aab1fc0072b1e5f0000c08023f3000cf8800408012530fd8f0801e08010a515b3ac801e15fcd8004299b31c00de08001370110e880bcca1b6001ae01bfe401a40800df3022f748036061290001206a854001a080202d000f88804c35712000320cd204004606c5d0002c039478005e0801069001e54800208043cf0073488004080079f25ddf0803204904c003608333c10006808078080169f0010d0806c080001d080002b3b738904860868ac50000bc82b2278b1800540800151189b20801208011fb0014b4805e0800025080010d297cc1000613f434005408087cb00638480369b6ee0002412cf18002c,
  0x52286002b008011e7008100804202bc2c00d4080009d02ecac803c04cd9c000cac0bec002e08002a503ae48800611226c001e12e0a0000602f5bc004e08edb80038088c719000038804c08072fd00ad70802a086d57300009c80bc05b7d400160bea58005002a868006c0800dfd01e280805a08003130437ec80ee08012c10039f080600302d0008a08060f500a8548056080384b001250804808001850240e08016082f47100084c80a208062d700b5b0827e0e03d4006018836c025e24bc7801ded2035400780c7aac002402daa40060080122300965480061b47e8001e655cd400201e3f8c00340a8c0c002c0800425cb8e4c800648a610002803a5600056080486d013204800413fc8c00baa83a6801940805b2b0003d08030080040961da7080c60483dc02fa0267d003f4080ad8001e,
  0xa21fa700000880de0232cc0006025c60003a080856f0003cc801401c4840018082a31d0000748030080057701f87480040814aa9001d7c80424d131800120c300c001808023530765b48032198b90002e1cfbb400e6081500b0005f8814e4c8fe4022e08028c100ef1081d6084c0ed00026c808402300c002a0802027000b78837e01a3cc001008184150003e4800608003476ed6608098082782f0002f0802e08029ed0d8084801808000bf080013901f8b5001208006df00384080080800313005470804c0808eab00586880cc0800409115980800e23d83c002a080375d000d90800618dd3c00942901b4008c0802ba500587c82320800377080042d0079e1001808bf89d00009080cc0646f8006e01b6f4011e08077e90013808014081061f004d1880429719cc001c082d8b700090c80021696a8000c0800a610186808066088b2bf000094801004a394000c082d24700027c80c008032b70103a4824e,
  0x6ba700336194c2c005808004555fc7cc80380827c2b000754801c0801acf003b64801208007c9002508802a080002f080010109138d0096230a48001208281b7000ce4802a084b791000030808a08022b70143ac8044080d37500349c853e0841ef9000078800c086a5b90000608030080005908000fb09ab01001eb35d1c00020d7740000c02c528003039fe08002426000000f00801229003da080422bb73400460811461000990801e0804be900042c800e65891800e208000471447748012080715f001290801208007eb0053ac8018080052f0287c480264631f00016080b70500024c808c08001dfc234bc800a30c588009015e8f8001e08002f9018da4804a073fb8003c0e453000c40948d80018081663f0001c881740802a73017df081a4080667d00bc5884460abefc000a043998000e089be250000948010150ccc000e080004f14f3508058080142123ece08030098880002c,
  0x99b14004c5907cc002008035e7001a84801c091e91b00003c802c2372a400101fffa4002008007f7055e04801e297e6000ac0b15b8005008024a10577b88210080130700fe7884fe8d386c0078081047b001784800a020d78002a08007cf00393c8002281150002e08def4100003c8002080247901ed9080240800fa309872880220830cc1000204800605d498003808011a703fc8880240800281dae6c0801603e55c0048080018d01bd4480420f1e00005a0802947087bf4806c08382db0001d4805a398f40002a69d5fc01b03a5fe402f6085a25f0000a0810830e7d000a60800481234e34801808036f7002484803c080044f02c3c480c8080720700244c805e0800bfb088410c018069060003e08592c300022480580801a350a5c54800830e33c00120853d4d0000408042095224f00001c8028056b14001a080009d05084880041049d00044026a88009c,
  0x17336c04e002d3340190080013d05229c80620800281254438800c0800d21008fc080763f17c4000c01da24002a05f1d8003808073ab009028809608001b700bef4801021c2c4001e0ce790000613e5ac003e0f792800280800c5f0a9938803008001f78202a8806cdb7620007421fad800dc942e4000860800c071c760c80ac08000e5bff70c803c08007c303080480620800d0f80a460800a08019c700633c81620800aed11914880920801e4d0031b48006080a5a300dac8808208005091ac48482ca0800be9009f008348080090701fa708024039d380056080175d05ad348048066e6c003c08789fd00002c801e0b94e8003c1060c0001212e51c005208002e7005da88084554f7000380800fa705348080164f0dac0002080017b0faa90804209334a1000014809a08000fb3980e880500423b8001202548400be08b4f43000048804401a9f00036,
  0x4d30000a20c36c4000c080c1db0003ec80fa080037304c2908018080351d02c280805a08003c70185ac80d408614470000dc80d04b426c00c28c3600002a0771ac009408003a102a69c80020805363000580803c08037f3000c98806c2170d0007e080222b03a694804c0b72f400380829f2f00024480a008006fb00722480322375f800160802c930624cc803859c1ac00ba0882c80424021990001e08016f7001fd4803008013df00d86c804e08000e3080042702a0a900480801229001d288302080a6df000a04803403fd5c001a669ba8006653e5a4001c080d387000834800c2114f400980a138c00423f0db800e803fb280156150e3400140801669004acc8022da35b00042080001f30702c802608000df02e9c08042080195111d46c809602d890000a02544c0006080035f00b4908024080006d08000a7084fa9000e083f5c007c0805a670057b4820c,
  0x90f3a9000048801a080dd23000cac80184d5e64002a0803bff000460800c08002ef08006f7004e5900d241a1b4003c6d7bb400a62b96e000067a4c3c004a08024cb001a80805413467805e205eaa4001008045770048cc80240800071080062f035035001208010730011e88024080023b322740802c08026ad00cf9880ac080cee70004b0800208003f589b9fc80e40399f40046080051b913ae8803c032dc0008a080136d06375c805c0800335055f3c81420803eff001a1080c80807eeb0003a0801c08010fd004218804a5622c4000402760c002404ef54002408008e10ffa8c8032dddd5800040801433007d10843e0801609017b74813a0805c3900386080460215640056080017bd4a00880660801ecb051314800a01bf7800fc082344d0001b080780801e07118620801201b8c4004203085800b61921fc002a0803707001e6880c079265800120a1c24001e080293f0005d8806c,
  0x3a5c78008a0ad10c002a0368d0004a1954ac00d8080068302b37c82880bb144012c0f6bd4000602c9d800040872d3d0000308024080092f00451880a8aae1e80030072d08009e0800907020cbc8052bf2ae8007855840800c2020794000421d0ec0006080410b00585080140801eef1273b881aa0800d0f0aae9c819860dbd4006a08155b100015080180802e07020e20807208014b1286524808008006c500c8b48064ceff7c00de080325d08b2a88080618898003c65c5c0001808005514fecd08078519ee004608845e000181902f00038081870d001b408022b777c4002008106910037b48016a694d000140e09c8006002eda80082029424016a080587b0014f0809408210970000d88048282be8002a023bd400026b824000280801343020d9080060800aed028794803e080006b080008307df690088,
  0x80035f00cb1c8036245c58005c0804b7700113080300804223054b9080220804fb700cc3c80560ee94002aa300000571a0b482646479940056094378001808000590e3bd88046091882b00002480420801db30169c880380a26103000008803630062c006027f0ac003c605d7c000602a008005408043a9009c70810802c02000160d929c00a80809e230043748048080009d04ead4835a1a1d20001808007570083d08008080796900046080120800b6501972c8028564684002c27d8bc0124358104023a0904f802ba6d684c0006431cf8005208171530001a4802a080016f01bba0801e080463d02273480025b20a000a636e91c0008080052f080065300577d009c273f64002e08208a30000f08026d5fd9c009a06ad7000440805b970049e8801208012c119b80c801808df49300005c80c40532bc01580729c4013c092bd9b00000c8066,
  0x2e92a8004e84c864001e08003290b049081385733c0008603d6ac011e08046cf007d2881a604ee9c0096056c00004808010c130a3f0804e443b3400fa080043f0b6be0825408087cb0005688156187acc02460a1500000c227728001008000e30b0ec8803607b5f4000e080883d003dc080100800dfd22a520801e0d070400ea080022304fe30802001b2b0002208036230014f4801208000ad08001333a3a89008008069c100c96880640800ce301da608008026db000180b57e0010067e72000180238b00188100001d4f8a60803008008f5001940801204315c007808002cf03b18c800c08038a700055480ba0800fad021aa080ac036df800980b92e800b4091e5000160812659000e64800e206de8005a01d6ec00040866f4f00009c800c080023b041394801ed53df8003c5a7aa003e43b530800140800f2503a250805e,
  0x803dc90239ac80246049bc001e08011470015d88020650ab800040801c731b0540804a100dfc006646186001e44634e8006e0809133002e2481e60801183000cd0822e0805f570038748034689f3400483233c4000c03c3b400300b6ebc0030028e24003e02e768000c0813f61000c50801c080db31006618801208007b501782c801202fd90004808040db0032a080c60807a69000ccc803e0cac88004008000c108004810150a90080858f0800166a02b4002408002950439a4806c080016f06ab3c80aa080202909c0c880ba032b9400304c5de4061015b16c003018a314005c0a77f4009a08007c900211880662adadc00140800241905614808208003d1019140803c090fd800680bf9180046080494500402c804a08002690aecf8804c088448d0000c0803608037f3036e648002080009503377080480800dff003f40801008009f7ab7fe0800c,
  0x84549f0002dc801208011a1000de080320806157000d94802a0800821003f68804208002d70131b4803408029bf01473c80140802b7b0027ac800a08000651b1800803c08025cf0be878801e080105107c97480480802597000ef480120802861000fa8800608101bd0002ac8066947640002a0523d40030080e71f000b048020479c8c000a3da268009c04638000ae03d3440038080108500146c80160800c5b002aa8801408004ff1329a0800c08006a1002cf88064813780016a02821400c637612001b008004cf078c40803a08001a3080025700ba250012026a480018080441701e318806008002f9010c98810801b76801d008007130022a8828e0e4fbc00de5f0cf00010080037104b0f080120800083080008905775d005660fc40008808863090000f0801808004690091808006033324003e08003f508166880301d10280004025470001471c10804140938d9700004080340853c710000788066,
  0x3943c00420415a800e82313d8000e1719dc001e080002f0fecf0803c031228000606241c00ee08013c300b7f0807408081b3000298805a5da564001e0800e5709a3b8803034b538000a0804f8502f52c8050248b7c001017bbe4001a06061000060800a857e340c8084089017f0000ec8070080040f407ea480fe063c80006a0801d5300e00486b60802e930103c0812008003e505c3008016080ba2b003f3c802a093180000e01e394005e0801499001998801e0e81f40008080044902d67c800a099c7800144368e000046c44e80036080023b009a8c8038080003b84c3148054080b26300040c802e080034703fe88800609bfdc005004e37c00780c272c00de1092a0010008005d1002d60801a7a89f4001008008413d0be480fe0277f0004e6ce6a405b2080380b02dcd081983bc960002a0800d0300283c8004,
  0x801da503f1b08030090270003c0800607002d4880666a39d4001808001c901aa3c80060885900036b3682c000e08010790048e88022027fb4013808002816258b4809e035cd801b00bf7b801320800623127c1c831e080215b0071f8816e083d45700004c802e02b020003e0205dc0082a727a0001207ad3c001408032ed01c73c8072080142f004e50805e0314dc0006080137b00d7b88026081522d0000d4804804f124001802da9400344fa84400f808091ed001eec80280815d5700024c804803c5dc004e080061701603880660800065a387d48054080377502e92c82349c909c000c295824000e1d63a8006c1810600094059bc800de0df8b4014a7dfd18030008005bf049728803c175a70000c08058a302c1488014044e90000c08554170002188040081aa530009a8803e0800709126934814a08004250f8f488066,
  0x3e5ed0006a05bc74000c79811400aa03683000785e696001fe08015910089e4812c065c8400fc08027c500df64807e080574d012cb8802e08008db007d04801e08002ef4f0f80802c23a9c80046032484001e08041bf01c6e08036080399503cad480420801b73139ef080180809dc3001740807e087d73100009c81aac408f0011c08002bd36b338800482db5000144b8a68000c033a70000a14631c00ae082cf45000600801a0807ba100533c832406c0dc025e080281f02a2c88180080052fd44e98811a065d4c000c4131bc001608023e3015210801208928a90000fc803001b51c009008000df08001073992f5003c9d6f4400183168b4000608005110111d880cc1bb0a0007801ffb0000c08002330126d880200800ac13430d8806a2b19dc005a435150002a080095907524c8026080468d01f5b080cc08004c1831488803c082d0790000e08058,
  0x7beb8c0212080073704cc9080781e6880023814de1000080800bcf00230080540800ad900a0588010020c88003208002510584bc80040a920c0006065040003c26c4d80048080052f01bb2880440804327000370801e08009350f4ccc820a6d436000e81242f000d2080204d003a2c807208008ef15bd18802a08263030006cc804a08008ad00782080100801093029b8080a202df84010a07575800ae080b11d0003ec8282087da0b0000e880040c3840005008011590013a0801e0803dc100308c80a2080084102e5e08082080047f1873ec806c0803565000bac81b2080015d78c7a0800606e29c004010610401c20800025080006d081b11013e3a929c00500800c77839ec4801808002390069bc801c088dac004407315400040800de500f1bc801e033f00001808022e50119d0827257b15c01800807087004454804c03f7d4002401fd4c00180c4dac0026,
  0x80052f024e64800e474a90000a352134001408009d90017e4804608005571453c880ccc453f0000c080006b0227b8800e0800827004a54804202e56802b60807d53000c24806c0a5437b00000c808c0807de90005fc84a20816d59000fa88018080326f086b6880a808003b90a00c8800e080044f65b2ac80040801f4b13bfe48032080010701c85080540832c5f00026880300804ea10004d88054316e20003c082588f00008880580800de70f86e8816808040a902791881a65e10d400242371fc003c08029a7001d248012086b8f900003880105a5bc800500802e03001178801e98ff840030035eac001c0d4094003c0ba2ac002a1b8808006c466e00001401fd3800d603072c012274486801d408005150f3bc081680838ac100007081980800a7f0cbd408004824988000608001f7461cac801e04cb30003c7ff3c800183dd028003008002ef424f68802a,
  0x8007eb0201e8801e01bf94001c0807969008b2c802408011690570cc844c0801b310008a480460800119138d388026080ca4b0004e4805808015b5008b7480660807ded000330800608061f1001ee480246767dc00680853267000034801007763400bc080266f03df1c804808004eb0286c480300b20dc00100800199047394c014132a9400340800cf70140dc803608009ad00bda8802c0a99f0000c081203700359880580801d9f03c3a8801a366b3c009c07b23c001602fcd0005c76826800040606f0004a080b6ed004dfc801c0802c770b4294803001b08400ea080004f128cd0815e08c6440078081e63d000614860c080033d08005d1005dad0030080873500025c8016081a8cf0003c0802a08008bd04d25c804e08005a740533080aa2a65d4001c08113dd0000fc803c2309ac00562dfd6000284188300024080574701b73880360de57c00180818edb000324801a12eab800a6,
  0x8014e30011b88056d6ad74001608004e111aa80804e291a74005405f874001404afa4007609b028000262898400caa481d000500800b4700425080300809f6d00b2d08052025c2c021008d0bad00006c81e6080003d122400804808007e141edd08044085d72b00008880100800167498d98806c027f3003bc080004f080043f097aa900a0080010f01cb78803e0800a9300c184801c0800377080c7c802008029a1002bfc800c05da4c00060bd260000a403b2400680802e1f0098848024080236300b12c81140803d21001984813e2b9610000602cecc00a2080083fc39b00802828ccb000500802f4d004b5080169b14d400800802cad00a1cc800a08026270103b0804e0802f7d000534800e08052270081f880a80800b1b02811882f2080085d00a77c801403b3fc0022080d6ed0031c8807201c62c0042080163d02f7f0801e080c37f00015c80720801cf302c670802602c2040096,
  0x36996000c8a814b000360801d9f00a2dc806034d77c0048080444500143c831008697c015e058478001201f5c400b403017c00240af4a40048080009708000a302b7b50016080ca01000768801408815a5000080800c080033b0e42a8804c08011631f1670805008010fd0057d0805208001b77036d4800609468000908f11e0007e22058402ac1d56d400de082e73f000ab080ba080025f006c0c80cc1aa9fc009c0924f8700003c80f00210fc0032080027724cbd880540826a00006029a04001e08bc251000028800c0801a8703224080480800bb7002ef0801c2db26802d608008e91350fc8014042c2c000608a08800e40801d5d07f25080060818d5b00031c80360800293ddb138804c080041b00aa4080180804229000c90816405a71800ea078e8401ce0df1c8007e8af494000a0eb2a80096080016710d57480500afc1c0052,
  0x8017a501a22080a208026d508da4483540a176c00060800115080014b0173b900501ce328005208028df008ae4802aa67130001a0805c4701138c805808003ad0505bc8014079064002adda6d00028080047f025260802cd37ed8001c08000d3012a50801e08064db0015fc80620e9a7000722e7d94009a08dea5700001880540800b5d448cb0819206e8bc002436cfcc02600895b9300004c80060800ef9094fa88030bffe18005a490184002e40e5b8003e081731b0008d4800c1a23c4008208006fb07e15080f808018b3026b608112080089f0d29e480ea10b0d8000608000710cb724809e5748a000ba080e521000914801e088fd670000b0803c08e7f8004c08001071354e0801201c224009803f6040010080856d002364809e0fd8b0000c0810d6300138880b20800445476c1c8042080246711d5108038080144d09efc082080b08b0000c1e8178009c,
  0x81012d00014080640873d170000788104080035f17ad90812408554bd000138805601b5d402980807a2300084c803808001df17f0e4803408005d114634c8002080644f01fd30804c08641ed0001388020080115f03d7488028528ca800440804bb301f34080540800acfc5ae0880340806c19000f90807e0800de5002634802a456ba0001a08518cf00019c8028031cbc00028f15380052029b2c006e3cb43804e4082c78f00009080cc08005cfd612c88290b2cdc800040800233080040f00acb1001808ddd05000060800c080059310e79880860252f4005e1a994000f00544e00044080315d0026488048080e683003388801e20147c00421427a8000c0800f530102708016046d4c002a0876ea100003080380803ee10145008046080305900137480120805b49026af080c8082b3d9000c4080660800b579a09ac815c038c140366b5759000b40802eb70455f8800408058d50105008006084a60b0001bc802a,
  0x83ade70001988048080446f01fab8801208034bb04f0d4804267bed0001408158930001288046108ec40072b0ec68003c81e3a000720ac9440062082405b000938827a03810c009e08176f50006c8801c91a190003c0803ae1003b88800e0806c290004f4802208094b5000a0880060801b7f077d84807e0807af9001770801818d200006e12def40054024c040004c5adbc0006080008b080035f0f3379000609cb36500000c800608009d910f3b0801e027d440030070a4c003e06ee88010c08002f513956080840c523801d008712bd00018880540acc900046234edc02048dc774006e62b1e0001c08022e10010388056a0aeac002a082b847000b18800408000897154a0800e2111cc005e2acaf802ee03012c00140800e6b1f1024801208000c1038ea0802a080036d026924803c080521f002e6c8016080004f08001910974e9000e080103f0b80b48066,
  0xf9f480026084962500008c80dc0806ccb00021c801e0874eb1000078804e08002931288d480f20800557021fe880ee08001d34f6b84800208013bb184868801c0802383101af0819e0abf84012008001eb08003d10077c5001808003d70134dc80a425e6ec0036bcb4b0001ea321fc006a080038b1fb9c0809c05ab88002408002dd080030101fa410126080268300176481c80800a9709405c822e09a9c800563ad3e4000619c03000120800e27005aac800c08000df08006c5019d85000c08018fd000cac80060ebbd000ba029b3400421b7cb8003a080045500780c83260835293000068801c0800805002880804422a03800a2021ea4007608000c506da88802a02bf14001208025f90020d080020806c05000844800a069948001a08012230011cc800a0a17300060249ed00086080ea7d00272c809c08000a3078ebc80d802272c017a08111bf0001488180177fb80186080127d001dfc806a,
  0x2c10000a2848784001a080025701ae5880040800029080010f11988100483d0f500224106c5803be080026900a2e480080807c4900286c811a0806d2700525880a0080074500985882660f9c8c005a01a57800368a6a1c002e09bd6000180805ae500093080960802d6100ab6c803e0802bcd02fdc8800c08119a50004d080100bba100018080cd810004e080080804d83001db08016080015d072fcc80200c1cbf300000480b2082b36f000540802a11d48c0006080e3e10001e0802008087710036e080840819f9d000158805e08021850012e48002080046900f3e88046687b1c008c0820dc003a629dc002f00800b5d42c160808a0afcb4014a0818f610000e882f401ad7001d408023030048888084083703f00016080100800e3b00bb80801808006790099908050080040f0603d08022080062b037a7c801a291a18000a08003f13d9a9480060803d7900061880120d3b9c000c0836f35000474802a,
  0x8083650107a48534244b04000a080082337bae080180801cf9123e70803008021b3003270803205eb1c00823ff378009e080af8b001fcc8210080157d1890bc8046080002f126fc0802c33db68000a0842c6d00032480a20800223122f10800e0814a970002fc800a080031301aca080c0b78220003608015410089dc80ba08000170b1300803008007ed007e608032080af57000efc802a08000c508001a314b10900dc02e950000e081e1ab0004f4804c0800edb01485c8026104350002e3002f404be081959d0000b884300800e1d012c78803201e62c000a0801343001680807a0e4154004c080059500c1a4802c0800f6b09673c801008016d30f9d14804a0814441000148802e7d0f1c00140804043000bfc801eb558080016080005351cd2c805a08023dd1132f8803009ff0730000188018080132d0075d8802436b5b0000c9337f8000e080316700c914803c08011d143cabc80b208005db00c5a0801e080037700cb1c8012,
  0x819d05002164803401b06c0078080023b1941b480ae08002a513b0c0824c0800dbd050748842008259cd000be880140d1d4000460847b5b0002048014172a84002a08dd843000028800479713000140b6548004e080038f7a0804816e0800aed001690802a1a093c000a01e7f8000e08009e3d3ac8c80e2536088000c08000530a2510801e08132ad0019ec801a0800e8f01664080ae24f674002808072e30004a4806e5e1dc801b00832a950000688064080144d0a9e308054080011b080018d025729001801e8b803c0083af1500004881c204b39c0066767088004a080ce51003d2480060805aa3003358805832785800623dc46c00b20803ec9003bd08074080401b0062c880101000359009fd88036cf7c440008080130701747c805a080011b00f5488012080259d019654803a0825ce100006080ec08003cb046658803c0800509008b70813e2a0fa4002824b16c0030a355ac0044,
  0x8003f500e450807208309f10001848010080094901203c803208009890d48e8805a0805bd50006bc800ab57580001a08007c90a171c801eae7f700018050da000d8080c40100025085640b38b800f607501c0012056fd8000a08007f7021504800e0b9828001c080245f01b5d080a208004d581ba848042081541f0003788002b6281c00160f3b58001a221594000a080017500d5f0800608003cb03c954801808017cb002f04800c081f609000ec4803e1755e000060804bad00041c806a62a3000026033a340276272468003401a0a000ba080033d07b00c8192080083f00361881b8082044d0007b8825608003c7003ffc803c032b2c00509af27c00120d0cd0007201a21c002a14c0480030080bdeb0012b8802e13ee7c001e081b3b30000c0801e08038a7003504801a080010d034a9080363ab07c0046076c98001a08004cd02d0748018,
  0xbf00c004c0800dc903b1b4807a0800ab50d5a88800a8ad14c004e0800a2100cdc880140828f5b000b90800c0805215000368802a080040721cd54800a16e3f0005a0b493c003c08c7b4004e0809da900175882dc08002511256d0828808001df04c1a0824e08007575c26cc81cc88f3a401106969d4001e0804291002cf0803a0800923051654800c08266e3000084803c0805e2700fd448024080064d03780c800e482b880004081d9510007e0802c08036b9006868800c0803f59001490804295941c004e01add0000c080019108005b3019259004e08021b3000874801891ac84000c08001250b59e4807864abac031cad6a9c029c0800c5b001ec4800a0242a0004808006bb1a5ef08030076530009c080011908004a902a589001e08062ad008c1c8026025430003a0801acf009ccc802c12e2b4001e963988001284c38c005a0801f0d0145308076212dfc02a00801b590060e4801a,
  0x800b93008c5c807808a0a0b00001c801c08111fb001be4803608078d90028f88024857280000c18e568000c083a9bb0005708008080222b007240803a0800c61002094801e0800f470013b0802a0804c8d0030e4803008010b1012f0c8062080753b006118800a0802b6f02f5d4802a03c2d0001e08040210007bc8008080393d00688c80fa08071d1000390803251d7bc01421adb280050080040f005cf880fa0800607007fbc80bc0b096c005e0246c0001a0800cf13184c481860801bd9012580806a08004b1019404818e3770900462934fdc003a0276a8001e6486b4008c057e8c002e4a7dc8005018569800340823dcd0010e0808608020ff07c0cc8046074b98002408000df043440801e480e7c002c081d18f00115c80468262600128091a5000dc0802c57001ab88066094a4c001a08028bb0b0dc880100364c80026080157f02143c800a080110500bd788002,
  0x17d72c0012ba6d20005a080014b0262d4823608003b300b740801e081452b002b6c800c08d467d000014801c02b1dc000208003e51351f0806c08a9b8000a0805723007af48018080345701605c803c08019fd01cfec803808009a3adf384800c8ba894000a0ef88000a80800ab5048c308018715800009292adfc0028080b893000a2c803c082729300036c802c4ce69400ac3346bc00ba08009ef9a0a1081b21f2d6c027a080009d080036d0a843900b6067a8400f00803cd101859c802a0482680082092dcc003e1975d802160809cd9000734805408071330002a480300818dc900026c801e080289f000a28803a080015b08001b7144d2d0036099a26d00001880622e7cb4000410fd04007827cabc00306f49d400560425200070080006d0bec8080780469b0003c0808ba900d8188098226868017208019db001b0c828a080b7a900863080fc080033508004450080c9004e,
  0x177e2002d6040684009a0806ee300510080200800de700dac0803008037070054208004210498002401cd10004808007c3016080803208000c503df7c81ea0800029080004705d4f9047408fca00036084b04008009de6400060ac7080010036978005601fedc001c4bfe9400380d3424007264f45000222e152c00560807f4b001f60808e205ecc000e08001af3214b881d477e9c0000a08029050191c4800c0ad844004208061e10026708048080031305bc80821808003df0043708048087640000a04d6ac001408001a300cd64805a080008b10789080480806c97000c408082080958f00504c80140801843003104805a08019451f2fe080700800905005b808018080026b78f6f0800c08018d710b2888050080b1f100426880040814ed5000510804e81366c002a4fc9e0024e0803a630007b480fa0ca7d004fa08155f30003bc8036c55c300016,
  0x4d94bc000a080018d206e20803808013bb0010d0803c175ca8004808dd71700002880360808245007b1c8090080023904e74c802272fca804a615edbc026208018550bd0a8801a0845b5d00004c801008008ad09d8fc80140801af30e2804804613248000087f301000586311400044d3d348009a081919b0004d48026080063d00291880040801607053c7080380801a21045ec080e80822c37000f30801258580400122fb0c8000c08975e30000f08062019fcc000c24007c001ed01c1802703fea3800f436d590012808018eb000ca080180806ccb0004d084620944bc007c43bb1c004208211c10000f080e61345340016036b58002a38dfb4003029bb9c000c1ae7ac007e080160929e9b0801e080a47500549c802a08019310083a0803c8ee4f8003002f328000e08007571d4a9c8024053624008a08039cd037f308078,
  0x815343000c3080182798a000500800511acbec0803c02fb8800e2080038f0c2cf480720800509005e20803006d8c000125648ac0116080044f7f7a70807c3476b80492031ecc0008083e50f000604800401c80c002408021b3134034805a08000e9080044302f1c100140800dfd5e6e888072080013300dacc801008008270025bc801e5c36b800120730a4003e9795c8000c044ae000f60453f400160801f9d181668808012a718009c08077b9010510803626e67c004602d918001e52b54c000e0806467019180802abe38dc00580829c5f0000e4815e95374006a2080006508000a307939d00049d8a2c0054080002f0725f48066242700001e081842b000ce480cc080022314a864810208001df013ea8803c08011ab0812d08020080074b0287f0801008084230024908036423dd4005608017d50478d88018080008b08000c103177900580800d0101d208800cae56400026,
  0x80025f4fd5748026062b40001c83e668006e0801ecb00373c80c607b620027a080c55f0024b4853a0b8c680072268fec001a08486eb000460800c08003d103d468801e0800737002c84801e3b67b00082023dcc0008a6f9640054c9b1a4001e0806113000388801c027a2000080bcb10005e0802afb001c1480747334e4008408004e106176c80167d5f9800a40821d4900097080040804e79001d5880380533d8000a0e1bdc004a080280706ab10801c16c21800202fb50800340800cc701cad083809f6410004e2f947400a208091f3001450841408000c53bfd98804e06c7ac01180801feb091764800c09c024004a08064c900281080280800b031b2460802a080033501dd6c808008023f9000b74800a08032090007c8806608009d919fe24804432647400600c33bc002208034010397e0800e0cde1390000048010080026b2b572c802a,
  0xddf580078080008b023b9880380807a9b0072688004080005304f8f0801e0804c330042e480b40803b11000fcc800c1556ac003c3f1af40018080310900bf1c80560afb80000a083633b000594805068277400109aa31c00120802b7b0066488032083a391000694801608009711107d8800c08010a344f5e0800808001b702071080a00803a63008bb0800e26291c0058037e0c007a174d9000b40802e9d001148802e080654d0003fc80680800ae500173c805e08012df00a9808084080004308003710360d90098080118305d05880a0080df4b0002e8823c0c1e5001140203c801b60d32ec01800806265021164806a506f2800600800a131f2288803208510e900007c802808006fbafa55c8038080881b0121c48016084953b0001c880300c5058008a080089b11993480325d08c000160815c0d0000b4801801fd94001420734c0006089ba17000050800408005ad221c888096c9d26c0078,
  0x8006fb005238802608192af0005b4801608002efb9df0080200499c000f40807079005bc880500801fd300a1088018080094d001ef880100e0118002a080241701f464804858f11c0008080dfc3001054802a08003010f93e0803c03dc8800b210dcf4006c080172727825c807a0805441005de880540800a9f0c1d50802e0800c8300ad34828208493004f408301090008488028052698000204c3b400c60800a7b003368802208000c5014ebc8006080337f01a47880300358980006080442900069c80500802519019bc4804208046f9008188800a34605c00801800007831f048070c6eea4009e10ac6800ae60841c0010098e3d700000c802a080096b0108d880020cb1dc00062ea198003614f00c0048066adc03b41a1a54022215749000168cd00c00500628cc005808509a50001bc80ae0818b1d0001c8815e0800fd3000e0c800ac8d5b80078,
  0x80346d0705fc80560804ffd001aa8805426fb4000100800af30161a080380ffb5000f6100002f53b54c80180732d4009002af34000c6dbdac0012080815f0049188072080ff1d00043c81ae05824803320802b3101b65c809608004491384b8800a02e4640002080002b0800049053a51003c08004ffa3a8d88010080097711752880960593dc007472f914039408017410a1964800e0800dd50591208046080616f01dafc8024080010102097c8018044364007e187fe0002a08000ad0162e4801a08001eb069b98804c08003a144a240800e0801f1b069d94803c08c3d4900004480660803ea1004a60801c64708800980801da513698880160800419003744804e08000610c2d3081380384c0015e070dd401ae30fee804940800c5b0387808046080010102e4ac801e0fb9e80038080e56d001a688030080cf8005a204d3c000a080275f000a20800c0800be11d54e8801e360dbc002a,
  0xbec74c00540803a67001314800e0832bb5000590800c026ae800181e564801020350e400760803379004a88800808008cb00afd8805a084acc000c08001c9038dc4801c43b45c0054212a6c00060801039038bb08036029b1400500be69c0256080032b31a628823a0801e170099fc84801e4374000c0800083080044507c8fd00085592ec000622ac30002a6d18fc004e08152ef0002608010047dc000aa0b936b9000004809402289c00140803509000a7c801603b2b0000e08008ad03b3b480240c863c00d214675800360578740042028d08001e02e6c4003a0c7e18000201b4fc002802949c002453e47c001408006f70044fc803484df2c01aa0244380042072a8c002608012d10029a8802408007ed00517080160800655138abc80440809aeb00029c805e0802d6500c84080446a3df80052,
  0x69de64000408001e7178404800c084828f0002948032080cf9d001220801203d6240034080061f0105cc80b40d578c00120800257036ac88092b9b31c002803bd9c00309097a40066080002f080003b0e83090114075a80005008008e900faa0803008dacbf0000808070080c2930001e081160bdb740096080099b007b888330345b1800ea0303c4000a0216000002cc29b4002801b0e400480803b0302febc805008013c3002204803008681c0058081909f00105c801802ec8c003808493a500004480520800a9303955880023cae5c01fe080005308000611805a9015c0801af30014f0803a080dc610005f480540ed00c0048aae53c00422dec400012080063d00df74800c082f21b000b04802a0800119090bd08542081d85700016c80220800eb90017b880300802eeb019578800c08025f70058508008093b20001c0800359211ed880360ad85c00620800337004bc88082,
  0x6a79b001f208008cb052a1480240818ce30000d48024081fdf900014c807208e299d000038800416f5f0000c1c92a800ec080022d08002b300f5010070080010d0249608038081230d001f1080220806857011ab4803008024bb060dec801e08005cf003b10801e080076d06b1fc808a08001bb013080807a0800577003afc828c0800c2f0d0e5483c001b12c002a08006df008a60805a01ae74005a02e998001e0fe88c00560801ec7000af080345a2388020015e30800a008013d9007a888072089547d00006c802c082754500016c800a2258b800301da0d8000205dc1c001c32a3fc00020a0173f000008802408092570003108010a533f00056080d4330012ac803a0800779077e5080e601af5c002e080d603000c48804a080b6e300a63c80283290f40002d278a000360b8e4c00c682a64802ee44cb3c008408009eb2cb3648300080a3db006d1c814a12d1b00066,
  0x80156700ad70804a06ed1c000a0492d8004408004a382480080064ea904001601d088002608033ad00136c8034044a8400200557ec001c9c8e5c0012034638003e105f7c001638c5b000a80a668000140803b390023788012080f257005d2c80060802ce90a9208803a080d195001944803e0800ddb251b2880060b7afc002808032cf019a64803e080010f011ce080ba076504024601a86003e8080033701059080261657ac027004543c0012080094d00604080b202b62c00180800359090dec804e0800b230020d080ae05ea1c00120c24f000bc081afdd0001b88028080011b0124088030696288001a386ccc000a3838e0001e0800593040df48012080137b00144080121ba38c0008080028302942c800a0800773bd3138801a3d58fc00246891ec005208001e7024ee88132080f3d7001d1c81a0afc1cc02b2,
  0x69b500004080019138d9a8805a080474d01f68c802408024af0021cc80ea081b2d5001d5881ce080933d0061bc8014080227f0079cc8054080f7eb001804803a08001cf01f18880384fc34800240802b7b04712080780932f4d00001080120805419004f04802a08001cd252878805e080036d00978c861e080582b000300809672512400120534f00026080004f1ec2748028084930100021c8032080025908002930074910004080006702dee8802608002dd0104bc804c05a054001a1d58b000063d375400120803ad5001a6080404d826000122122bc0026081b9370011f08006081073f00054480364b7778005408092a1003f1080e8317e80000e44c2dc0016080004f082758806e08041f901d43481060805ea5008c70825e0801021133f14802c45b084000a08001cd00a638801a08003f525714c802a08008a507fb208030080065b3e78c081244b0078010205679c043231e33000200630700010,
  0x800493004bf8802a084c38500007c809408047b100243c802408096fd0001ec802c065cec01fe0800257017b70813e0803cc700067c80360a524800100800283177ca880080802773001d08803408103e100087080860802159002bdc800a0800577031530803c05fef80056124594000a0800e17061c38804e11d1bc002a023b68000c12ba30006c080006108000dfb274d9042e080009705936c8252080012503f66880780801cb700ca18801c08033a10545d08006080d36900018c8048080004708000950c669d001208025e10d4cd0800c0cebf800482164c8001e3d704c00a2080277f00088880181fbc48003889ef5800901188f8017e02a68400e008073e500723480060800eed146720801c080345700ab7880aa083198500082c80223152100206080044503e65c82aa080303b00261081220800f5b1d5dcc80b2080079d205e188012082234f00066c803e0803a87005ed880129bcb6400220800c9d0021008098,
  0x58ad40004080eb3100026480540847d430000848018080eb010031a480de08005ab080071f002a01026c021e9800c408005e7082e6081d00800d4f1d540080186d9d50005e0695ac0098080685d000a94815a08005d5205170800e080017524aba4802e1819380054080d2110009f080080846dab0002008034bb48f800a80752e800c8025bb800a008007f70113b8808c0800bfb00f620801208008f9015c5c804818f11c017a028e88002882b978008c03c9100052019fec003c0800d1300f48c80c819d7a401cc94859400bc74890c016c080166d02052c8014c9e6d4002e0804d27008b38806e080683900044c803a31ca28001a6ccd94005e5962c8009c08014cb000cc080c208013070016dc802a2deee8001c08657e500015080ba15c57c0018080037304b7d4816e15ce7001587db480023a66a6dc00cc08005cf2f29948096,
  0x8fcc88002408003c7042b10801e20e5b40032080021d00a4308004080076d01a20880300803aa902a91880180800509005838803c0822ffd00012080b008016b50c3c80800a080106952ac4c80c0128bec008a1063c8001e080028111952c803e08003cb1494e0803a080036d08004550149c5028807dc3400860200900312080017b062bb48048080c7d50002e480ea145858003c08010a50017f0800402155800420807a9b002004803608236f30000a8802008003054924888022032cf40054080413300aa7c8024986c1c00360fcd68009608000df0ecf64801a9d260801fe0800dbd03b914800a151248001e080004914a51c8006080001f0800053258001006e0801e7100337c80220800fa30124e080cc6be188002c08461cb000170802e080fdb7000114802a08105f5000b40802c080f7e700053880903ced98021605368402380800115080041901926d00442f668c002e08017f30483a8801208009a90059048044,
  0x81325b0001388084080d29d000780800808007732671308096320f9c005a080074bb3d8b08048181000011a080128f016a9c8138086457700002c827c087d840232080001d095a00809e080867d00418c802209078000060801625011cc4807206b3d0000e05329400c408000670e7b048026408aa0007008004270039c0801a080001f0db8e480163587a0004e376734000c03ccb4004e081943b0000f080180803ba50007208044080010d0ae0088048b62b38004e080f8a100010c800a08000672634d8801a08024bb0018bc802a080031d017930808a080a53500019c804606447000981c214006fc080312d00a4a8802a5fb5f4000a1def20000808011c502e670802217916c0038080ed07003ddc813c082f16d00005480140801433003bbc81aa080025108003b9012c290030080222b007b388010080062f0b5cc880240800d215528a0803004878000180800ce31b1770802a0d617c0012,
  0x81328f000b6080a8080023b00aa3080100800419c6dfb0803608003b300decc803c080003b0e5f2c80240800653058f8c80688ab35400be01bac8011a08000e333d65c8288031944041c08002ab1ab9b4801c080042d003e4c803008002d7c001d4800811f54c0052080127d0037508036083314b0001148026086369700015880162ea7b400120804a4500b958800801b0f8000c11a2c0002e0800463037ac4807808008bf0250ec80380803d43009d64807e0800a8b00638880c0080468100080880340800e2f3cbee0802401a74800300808e690001c8805c0652c000120800a3105f60c8016040830037e080041b00af74823002e51401fc08017090776ac8012497028005c08002cf056fc0806408008ad5ef578801e080016f00ec4c807401b5cc000c10f4b400cc08024a1007d0c80642a5f7c0018024e94003c080028100a854800208001df3489b0802a7283cc004e08002330085c0801c,
  0x2744002740385680080080587b01e878802e080239500bafc800e08082df0008608048080260b00d1b0804008000ad746310804a0800d030738ec80fa5370a800245a5580000ea857a4001008879400720503a0005006c140002a080009d072b3c801c0a304cb00000c809c2c4dd4007213a4d8002a080a5e30025bc800201bc40003c08074fb002ae880060813951002ccc806a080b8af0007c88008080099b0eb71880600802e5b00ea588090490e6800240410b000187da70000a20800049100c048006080ada500c5308016080315d06105c80d421632c00887bb754020c08004a92c2a7485ee28c498002a13510c0022081e701000240800c0800101930dc88026034b44002a08055b7002c38807604ccbc000208003352e6aa8813036871800360807f6d001c2c800208000c7080017b090b79000428284000081b2b70003a13bb7c000e,
  0x8004ff009534803c0827c9b000234801a2ce570007008003d100cb1081a008125d10024508006045a94004c0650f400147aba5c024c05a8bc0016227b80001408000fb012f9880160800b2d01d9c48014082f12b0001b4801c3b69c4005401c8b4000808039dd039434803a08000490e9ca08036056bd400240a8b4c005a080163d02afa880540ac89000ba23e25400500800eb10351ec80121673c80066080285b0e070480a0085b9c005c01ab3c024648d83802bc7f0a70006c0800a9300a9c8826c080135d04a8a0800a371d6c005001a96c0006022de0006a11a39c00082e7ddc000ada14f8001208003cb445944800c02f004003808008cba83c4c802a3ef5a8010c080006d02d090800e08019c700502c803c0807ca3002ca480480807a5900245c8022032bf8005cc23e9000ee257d0c022a,
  0x21aa800340801db30a7490802a025344002a5b9188006e038dd40148080abfd0003b4806008003590243cc802c0801a87003874803c088e26b000044803c0e4e84005a080025f080035f00e441004202e444001008e7db7000054803c154f44008aa13550010e0808ce3004ddc805c5873cc01020583d8001c080195b00258080500800b2d015d6080b23c875401d008192e5000134816e02c200038ad77acc0058084f54004e08002950230a0800808008a50050b0800c08036af00363880160800b7b0018548008080156700274c805a08000710b1008801c0e175000420800199045f6c802403017400c20e6e000024082ea3f0006b8807c06e4c0001ac8dc1400820d1178001408016a9000be080400800b3f01e660801208036b9007cd4803047c46c005c3c94940016080079d0826f880920800fad0579f4814808002dd03f45c82d679d058001e,
  0xc3a178003c080ed8b0006108004080044379f2788042080175d1a7bdc8092081a0230001a0807c080025116d68880d80800a611c8dc88018080dbcd000af880561cf3e40096080258d0021b0807ecabe44000c0805a110028fc804c08009ef0026f48002080dbeb000140805ab8ac2c007608070570011a080840809b5900a1b881ca04951c01f00800c7300744c842c08077cf0002dc804408000ad080013741c7ed003a8525100002024cac002a46c2f8000c2ee3a000400800f5b0071a0805a07ffa4001a1e086800100800c5f016ff8800e07c67c003608007b54adf50807e0802c0f0061ac804208000e5035e308112082782f00006c80aa09d268d000008804c0804c1b0003c080806c9dc0005201b7ec0020080789700031c802e080003508003ad08760101221f5bb4000403c20400b48cce8c00b609b8c65000020807e35933c02bc08000e50fea9c806808006833ee4bc81b40802da10465b4809e,
  0x79252401c208018fd04c7f8800c2e3090002e1d4b4c008445e3dc00060814f5d0000c08068023c50003a04851c01c4386ce4001c08015c50242ac84805f5b84007e08000250800233188c4100020846ff3000064808a0800aed072958807e085fbcf00021480280800c7702774480c2080088303918880100802ea5099a08801eb46354006c0e51340012034800002c08000c708003010198c9000a0699cc000608009f7da680881b8085d180018766c78000608001eb00ec5480120d5c38002a082989d0001548052095f40006c080015b02cad8801808bd7b70000488024080004308000c7054e7100260d0b4400220811a91000ea0811a0a01e4d00000c832621ce6001360800067080008308bc2d02baa1ae80002408ca61900006880040810279000450803802e3c000dc080002507813880360807ea700072c801401bee4004821203c003c080011501a3ec800c08001cf00b2648006,
  0x8565c900015c80020380e00004304e780008080013944f708802e01cd4c0050072b2400721403c80006081173b000274802e0801df902100080140805713000308804008fb7ad000048801e03794400aa080c8db005e4880d20f62ec002808017d507100482a23d2ef002ec080808d007a58804437b8f0038addd7fc003a39f258001208019ab014ab48032080015b0800259018e210004080b381000a08800808010a501e4788028080020908003010328090008080014b040da88022081002d00042c800e08002bd00f218802208012b9003fb480660801393001398800608002777e96548008085c861000124806a2d5b08001e0f4464001e0df83000240daa48008c0801849002350826e08000951cba8c82e408030df000c7480420800581508cd880700a76e8003c08840190000f0815e70114c0012bdd390000494786800f0080060d003828800808c954700002880160cd6d40050,
  0x8edfc004e08011d7004a608030a10780000c080021d015c988048159ba800e808000fb080015b1e1909004208006ad00a80c81bc23d42c00326a4548001c08001cd02e05080500d3190005808004091233608080238460003c080041b004b98847a0d738c0180080049d009aac800408003d7003a14801a0479a8002e08003cb109af4801208010fd03f3a8802a0807f3100071480380804fff0003348054081799500073c804e096790000a0801327024264804ebba940002c0801e4d004a68803005382800240807b170004c08028080746b001530803617067c0060712b240090080164f230544803e07ad68007e3230fc01aecbe71004bc0800067080013d0817c90296026644002208000e90187088018940308000803f8180022c1286400320828157000700801e083edb30002a4800407d04c00380800259079ffc809685b160001e0802231000aac8040,
  0x802e5b01d5b08054080bbdb0058c8800ec7cd14001043f08c001a080792b014258802a7bf1fc001c080eea3000474802a0800acf0016c8800c080060d2a89a0806c08042cb003f78802406f0c0002a081d5e50000b4848808000ef495bec800a08004a31a9208801248219c002c0805d5b00057480300810d2d00251c808e32cd9000421089e4001e0805975000d5080aa55ecbc000a0500b80006023a0c00f008034570009fc8054080654b0093b4801a08045e30099a0812013c760006c08007eb0f237880ca0733a4017c08001a308001e700c5a500060a3b12300001080180800233070a00803a08019fd0040ec80cc1bfa1400540801ec100147c803e08000df0800223069eb100960557bc02a60d43f8029e060b4c000c023ab4000808082f10010ac800416fe3c00b40800a7f05211c801402ca2c002823d654003c0804b850018548012da38b00054257aa80026,
  0x811d25001534801604fd280012085c0e300006c805608000e902beb880100801feb000918806c047070007e5afbc4002a146f4000120f5ae4002a0808c170073c8804e08000bf080071f027b95004a080105101d93880a608001cf080078b00ad65003603c8a0006c08049d30071e8807a573484004e02bd18010c03bd6000200800779002620800c080465d012c9880be083a85f00006c813208001b70195488072128544028a080147500b5d082c8080004f0341a08026086d2c500004c801208000e3014f50803a46523400180c6fcc00a80802c23003624802c164e34000a03dfb0001a0f99ac006407da3c002c0d4eb40054c7978402ac1f566400e20800c91827d18802008f7717000028806c08000df0105a0800a09069c005c02c9d4005a080fb47004060819808018eb0076f08222dbfa7c0006082ec2d0000a0801c08002811093c8807808001fda373588084,
  0x8156950000c880a0080059f00d728800e09ea0400720a428800220d8a8c006002865c007812f90c00240800a9f4876d480f677268000c604fb840032084131d0001308040080056507b150805a081403500153c82180c7ffc00fc66db7c00640800c73002d3c80120801723000e28808c080085f674a7080160804ce7000b7c805008000e30cc48480820875a00012081626b00060c80020800bcb004b28800a0802fd100111c8036080103d0d70b8801e0b022c006e08104cb0000e0801c066fd8001a0806ca100050c811a032500000a6958d401b2b749d8004e349eec00880801549002afc80020d1a38000cbbc34000126fa34c001c0801945000f9c802c01eb7405520800527177ff8817a025084001015a08c002a307500000c121cf8000209631c001c0800313042ec48006100000b8f36a0800663c33c0008,
  0x93fdc0072bed6680058080031d00a2a88008080055d00b948804c1550d00024047fb8000c0800f47002bb0801208008f9d1a114803c080094979b42c8096083ea61000528801208645f70000cc80320800755003aa084b4178e48011a0827e8d00009c8120ab3264007a0711d00060180010008e08002bd0074c480b60802fed040f78802408000f16704808018080092f014570805a23f42c000a080cc8b00247880244aa240004437c7980052080246b000a8c81f20818efb000d508014169048000c0802f75031150800a11e374002c080062fceb484809a06fd50003e13bcbc00940827b2900071480140802d9d000724817408001b703e40481fe0ea920037261b61400345d1a040018060f3c000e080425b000da880169026f4000608032090004b080960803f400140801583001d2480220803bd70006a8804e0802f090398f48048080014b069a2c8092,
  0x208bc006008029f3049d0480ae1b8aa8056c117ee00228083c331000530801008002a5005550802a5d4be400123593280048080051b3659b8802024ce6800240800bc3043760803618b9b4006c01b0d4002e08000f1080018d0defc101b2077d14002840debc009e0800107112790802a081885f000464803a15f798000c0c94b0001abbc37c004829c7140016b2d10000846e5218006008001c10dc57880900800137199f98809e0802da9000f2c81360801e2b0077d081e8081fc1900082080d24ad72403600847b2d00011c80e434b0bc006c02777c00402be69c0006080366b025350804e080317f001404801408032f9002b1c80b40800fa30317d4801609f8580020080e61d00399880ee06a644004e08009ad0a740080020814d530030d48040030d740006080006108001df02ed11003c08039af000e88801e08002b304f86c8018099d4400e0,
  0x9d71c000808467a7000274801e080035b010ee080580800e9b1cb8d0812205d49401b6080808f003d00820a099db87000014803415b91c0024080006b08000f11ae285005c0834ea70000dc802808010c904eb4c80021c31b0000603763c00880807063000e34804e0802a65007578800693065400143db5d40108441af40490080251302fa6c802a0801b5905cc40801a0863e4b0000c4800a493038001807bdf8001a0805ae5000814805208259ff000870806609dfccf00000c8032507040000a08000df20c2748008080152b000ba48106080003b2364308074080098f48f6c8806401ba2000980803c110019f081247f78c8014008003b9138cc8801c0801a2f014eb080c208014b700d6ac805424b30c00a608023ad01f668808c0800b8d014c20800607f904000a078780000c0808587009dc8801e0801cb5004974802a154ae800680802e0304d1b880540800eb1003ee080c60800b890616ac8040,
  0x804d9b02049c800e0800059036410802ab381840004080032b0054cc801e08610190001c88008bbc59800e820b128003ca74f60005605af8c000a080098f050be080c61f887c005602b3a8003c08165ef00011080dc134838005a0790d400a81f9efc072e2363d8011a108b7400dc04521c001e1af0d0001e051c6c006e0800397993028804250683c0052080045500357080260801b37000df4802409192f900001c800a01aad800080ad21800060b977890000048040080026914295c801a3c0ab80004726630001a50de14000a08000612d5868802c080a0df002e70801608010f1002d54801208029bf00150080069d799400fc08004a341f1cc80c208002e3034a988028148e48006e0800c619939448466080015d080023300bb81003008023510b1d20800208004692c09d480840c3454001c0800ce508154c80121bc2580006,
  0x24dca4000c85bbf400300689ac002c022d5c003a0800137014cb88038247cd8003453ba10006216a07402b60801393002400812c181c380026080032900510480ee10000535a8b8080a4045958023a08000e3042a34817e0800d85005d18804e1d6b1400020803653003e68803a08000df4199c4807e100032900e7a8800c0848be10001e0800eb5c15c004cd48f14002c0801237002d4480280803a1300d5e480240801afb086b1480d20823171000e88801456225000280800c073283e0805c083480b00035880940802f5700c300802608075d1000a9c800c0801e17006e14804e0803a15039a00803415ad880104080092b00d93080900800ed50012d081140802605077fd8849c080035bc06390803e0db3a4000a080413f012a80802a08006a319c4dc801e0a01d00050343610004c0801f97001e788044294c100060080cff700329080040800257006f78806e0eb7fc0010,
  0x948c8500002c800a6004f800780800ce502ede88008bf3378004c080028300e49080b6080004703c35c805815c144014c08058030180ec81c0080701f0002048182080017508002090d30a9006c0801cf302ede080c00224600238134670004e0800f5301098c80aa08005e7b8d800802a0804327053b84802e2121f0010a706d7400780c643c0046080828100abc080120f4c5c00203e6134007e080036d0055a08004080d4630005b88006081f7cb001374805cc1eeb4001e080977f0014d8810c08009e3001a4080185d21300102082161700006c80606e4444004a059ab801360831c4300017482540800515007a2c81aa08004c70032b08024074f680208080040744fc2881d0080668900074880a6b7eae4001204822800380801f750007e880280804ee9009e888008083528b0000688012080077300a94c80580800239068b44807e08023a7000ee8801808026dd0037988054154a100012,
  0xb7bfc00100801ff30d0b24800c080020b0116c48048298c140030084347500009c809808214cf000254838868957401ee08001cd0cc458806c08001df06ed708148086196f0000c080a44ca738003a080038b20f904805a0801b2500087080180803feb000f60801a1fdfec00d26aca4800362cdab40024080310301151c8036258db800b8026028002a08004a91086b480540576b400ba04369800e0056048001208ace6700001c8012080012509d6c080220800a754a2944801e0800de50018c08074196108013025cff801be08020e7010324813e080103900f70080f40832b930007c8802008300f50000e880100efad8006e258dac003c08014710078648028083a3a300012c8200673ccc004e080071f016b98808a0e6194004c08011470020ac80ba02e8d8008408b1149000090808c0806d3f001b2880061e5f9c00c40e901c00cc080fc40038,
  0x804ad5000b4c800806cd3c00460bfac0061e08002ab00af5c801468cac400400811a2300027c800c080d20d0007a4802408410f900003c804e080078b0e9e208084023f280018080136700f79880440475a00070079740001402f138003a025d94001208057ef000780804e080d28b007eb4801e08023330057d8803c080092511d6f080020800281007c9c805a08000c508000df25eab9001e11d71c0016080010d0bce508084080032b062c88801e4dd4bc008c352ffc0042088545100005080f00800f7f03ecb0805a04d0bc0342060de8009036ca48008e056b4400ae080003b0800049a08d810012082480f0005948066162cf000362e2aec026c16f19c0022d813980006dd9724006008005ab002f7c800808002f90053cc80064b81e000a201acfc00181cddd4016602e1a00026083486500035c8022080247f000d50801208004b10083dc8020,
  0x25c5c003c6699cc0066080024108003290171c100323309bc016e08002a1080048b009b0100a80206f0004008126490001508042403524009008000bf0283748006768a80000c100003b0c898880260852b590000c4805408082d500dfe4803a080014b16080080780800ac19b77b0800208003d720c5ac803a0810da700241880840801b730054908050832490008e13f8fc006c1af184006c085f1050000b480181f8504048e0800355093b48800a0799140012081ca510004e08038080244d000f10802e080157f09c2ac802c15e31400100800c830103ec8084a9236c010408037ab000f04804c080079d05db6480e08cd004003c0815d49002f5c812c0e844401ce264d8800ae03d4740022081bf79000228801e0415440026080032b080038b0119e1000a034a1c002c08011a7000e8c80900810edd0001e480188309a400ac080dac30050048006080043f39abc080540804b6d004728801e,
  0x100784005807d43c0048085aa9f00003c812c065d9c00307016640032080149900b290803603d51c00120806971000aa0800a080b17f0005648096113be0002c07a7c800046e7240008c0800a8b05f008800608017b3001d448046081d3930004508012080035b37fa34802662d860001c2e23a8005c1d24500052080bbc900090c804846fe6c00320407380090805b080046080193300ab3c808c3390d4003420358c00804e23b4011a08003d10059d8830608019ed07ba9481c8294eec01800a61fc004e03c980009c0801655001c28804008005811760b880420800a7b00d464808408006231156d4801208022bd052f388066170afc003e149e10002808021af0c3180805a09f9cab00000c8012024f18000c080bed90001b0801e1c30ec0024080552b0248648018080146f00242480d2080006b0358c8802a080c6a10086048030,
  0x3111d8004208042f100c324800201fb80009a0880dfd0000fc803c0804fa50006fc8018329cac003808018c1016d6c804c12258c0030119fdc00380802afb06150480460d6d40007808b5e4300003080a80800b577a2800829c081181b00101882a0171ef801e001b90802462d178c00060f9d30001608002cf00767480200818451000a34801c0803c7101f044802a161f280042049854000e0baef80004051ab000140b8b68002208002ef0063b4801a080018504e73080c4077ce800b4330000003c8473680042080281f0444e480120800761550da080240848ee30003d880180800d1f2f4bb880320f586c002a081b6af00023080120b6e2400e21f43b800904b86e8002a080026503762c801e2b75c800140800f4f001270805e02076c01aa2ab8e004d030dc40012406d2d8004e023ed40008,
  0x22e7c40024578aa4000613c310002a080061f025e74803c08000473c6c94806605cf9800220804f7b0004d480180801e8f0007d4804208031c306ab6080544609f8006608024fb00b754836e080153715de10802e081772b001bfc8036083eb2d0004c881ce0b8c740078081290700104480c21750580048080085f1cd51880162377d4004e0801f1b00f960832a6df8e400020800ae5838868809608000591180f480300d7474003603265000580805e8b007c2080020800095d0240c802408c7e8b00008c800a08009d9048e40803008044230245a08036080332501d97c808008068bd0118dc80de080042d00600882b808092d500186882ca0810d230000d4800a0807a05002fa0806008002c50aa2e0800c9d636800120809f9100048c802008d7ac00543c36bc000a081600f00076880380801e25050398801c08001b70d7b8080180810769003b7080420823c1100014480ae6bbcb0005c04a3d80058,
  0x209e68005a0802a65046ee48024080062b21cc6c801803f2f40036080e9d700321080360805a770020c48030080024b0b5dc48066b54c880074080119b005b108022080618b018aa4804e3ecf1000023ec53401200ada5c008a08004e1ada898814e080046334e00c80ce05666000480804459002530826a055b1c01782c13e4004208011a1000d98807a3a9bdc00120800bb90032f08016080011b080018501911d0002080103d055cc0804c08023b10f8d18805a4aabdc002a08002ab080042700a621003208000f1080010d0126dd00242080c4007c750264000608005bf046830804808030fb004ce080300803f41013200800c08001f3011b98803c080ce650002d0807a0822da500040483cad4bd280104085f5fd0000e080d0348b40006eb7f82c001e080564d02e838801ea97c8400640816b7d0006cc80980800ad9001714800a0807bf1016c208260080313900a96080045e8ac8001a0802fed0007e48030,
  0x70ea8007208ea0d10000248372080008b01f4a0803c08003cb02f5088008083fc3100026880520f40ec0008080081502804c802a081dd23000370802808000952d0780803e0bb8e61000004812a083a07900069081864b5604039076244400380830efb0009bc80040800dd502c4548024cc936c00205b9c94004e0824e51000248800408097eb0031e080200453a0003618868c000c080239503212c8082080187f00f078802c08020b1000a4080300879c9100002080160804937000b948038052724006c08c36c002a02d5c800340800043080007f1e1e9100200802cb300661080dc080621d00334880381a3588007208ba75b00001c8442085730b000060814601e17c000a7cbb40003e0800115121ebc801c0809a4f0003fc80fe08411af00035080f614bfcc00a808018b9060b54804639c1f80020080064d00c7d8826a080b75500013c8040080014b0bc334801e053aa80044080073708e9908004,
  0x80067f02d0b4801408016e101320480de0cc8480076be0014001849a3940026081169f0020008028236d90001245a4ac006208004c123b5c880340556e0001e080148d000fb48080085028b00021480ca0801c8d0e7db080120857fd700006c808c0474f400040800e35001e84801a1ff85800280393a8004208a8dc00240800bdd33fe6480840bab7c0218081285d0009ac806608021af01fec882ca08005fb0216f480820800359006d208006052c7400ae0806d25000948800e080bdeb00018480cc08025130414ac802e3518e800660c2934004408551ff0001c4800408293bd000954800c05771400369d67880056864a0400b2080022d06b95883f208001d301a4ac800a0800dc71cd700802a0826a1300009c8024081e83f000e4c801408010692d99d4802208007cf00a308802ca57660003c0801d7d01b6f880240805b0100a2e0804e080023b012104805a5eca500034,
  0x20868000654e28c001441d23c000c19af7400120800a75026e58800423a93000d8076020003cd6864800ae08003e546f68c80300800ae5004644806201c04800360f4d3c004cb0241c004808216af0001d48014085684001e8069b0001e08041f9000efc806c0800d030a53d4808e230340006e0800fd308c3cc820a080085f00f49081d2037e9c018e19921000040811b2d000498803c035c1000060800f290b67b4805c08018a7006a7c8040080fa070037d4828a036b9800060828b01000064803c08009d90741bc802808038c9002db48044080086901b124807208030230054e8802e09c98b500000c804a1f130800f60800dc7023ad48010080cfd1000114807808055ed01511480180800cf700951c801470744c0064080048b51e634800c0800eb71b858c801e8a6a3801220803bc301282c83ea080055105228081d403d29800160265a40030,
  0x87293c0088080586d000bdc8072080013d02178080aa08000f107f37c80d015974400f20800f070012c880d0c50e6800180869bb1000228804a24a90c00040806ca10010448020081c0370004e480184cb014000408026c90b82848024080067918723c801a0800f43000ec880cc0806c5f00377080c49151f801dc08005991ad5b085c807fda0002601a00c00188ad774001699b29800c80a0408003a0800f7f00392480ba0824a250000c080180802ecd00105080620986b11000014800c8b43d4001013fcec003c081cb730008648074166154003c0821e2d00093480460512d00008080356f06f26080a6081b6350020dc800e38ac68001229bef4003c1c64d4003c08069a300ab2c801c08003710097ec801a08519a70000e8807e080019904c8c4801c1e720c00d8080b2130002dc814a021e40047c0809e5300062880c4c12240000608b35fd0000248096,
  0x33b0640522080077955a7608038080030509ceb080a8409be0004ca2c618003898d968003c08023090062e0800608003a100d4448084080010f014504803008013af0039bc800a0800067080008b49ca29001e08000718da554800802a52c0022333828003208003d1005da480b20800cb503b88080861b994c002e080398b06cd6880b40f735000860308d4001008003e534b444800e185ab8001e031d7400600b944c0084033b0c0042d055e0009c7c577803c6100fcc001208239a5000298800410b7500122109bac002e08027c10d3410800602127c0078b3ceec011432652c0158584b1c0118080026901ed2c806e07e2500004061f38001808008ef055038808a0802f8300cabc80264b4648005a08002a50297bc805a08011810079708022080521900476480e6b69da00046080055100411c80f008001c101f4948140,
  0x84d08900008c800a086e51300007880200802b55000818800c080348101d35080280a710003bc05e448001205b534001e080023b1ab138803c1158b0003406fe28002002acb8002ea6f53c0018081d00f00149480841327740044903ff4000c08010a300178c80360800d1301e3f8806a0800f4f0e47bc807e062ef80084080096b04d7908048080059fbf9400801e07d1e4007408006d9006964815c05a2a4052019aeec020ccf2374001808015290224bc80180805f2700a5bc802a0853e8000402ead0000c080224f000f78800e0811ae50001c4804c080007f0c4644806c080a09d000ad480060800c5b00a2608038080031d006d10800408000ad074778806c080be9f000ed08008080002f2a620080460801b91000ec4806248c0d000c40803ca7004788808a080ccd100423c8006be288800387ab718000620cbdc003c637c84005808002591fd70c8240,
  0xb9f629000004800a080006d0350a081160800209061db483001f67b403c013b4dc00220856629000030800c080055d08009e3002c59001e021d44001e080015b020520804208435a900003c804a08dee2d00003880648ab7c0004ace7a9c0016120c0000500f8b60001808116590004f080c40d06380054080240b0045008060080038b10a7c08030080001f0f7c20802a080788500443480200800e7103290c80f03cd74400f608001df00e48080220800c313c327c80020b631e700000880100848ec3000078805405c4300054080065b05aa68804a08064390189748034080049db4768c80180800b5d0018b48042a06bd8003c080ede500042080440870feb00018880c4080000b080026b18def101aa0816c2d0020ac806209e34800b2641acc01a4080079f0113dc815808040450022948012080044f00a7c8801c08000b3049d4080500800241114d6080e40800259d70138800a08471230003e480fc080049307829480a808001330294cc8020,
  0x761cf0008269734400380848d400d20801c4f00d4188096b05c24023a029228022c080011b61c68080120800f95096f24804214f56800063804fc002408016db01fcd4801489042c001e08008db0030208034397ea8005a3b8a7c00f2080082900cfe0801c23d6a80006d50f540054a2969c014a08014210011a082e202547c004a36b1280042144844000c08176270004b4803a080089b02041880cc038ca0009c080094d020c88806e0802011003034801e081e3b9000550800c0800e590062d8802e6d7c1c0002081b4a50005c88052080085f008c1c8042081c1390006f080060800449739374804a2a8c90000a0749c40002080103d020738805a08003c70097f480580801b310f2dfc817c3f78f4002408016f703797c813c04f95c0002080b0bf001dc88034084f25300009080240800f7f044d18800802b888000638959c006c,
  0x80279b001b6481d20801777119c70824c08059ff000f1880c20411c4001276dbd0009a1d8d7c00122351e80014079210001e08021c10072bc806608001af03f928804208004bd023b7c80580801459006abc800608001b70fad588056080025f005f3c802808019990de8648072080245f0007c88062074a1c0012022c40001202b4a4002a1682a800be08005d56ea564826c0213f400300801e6d03c8b4810e16a7b8007e0803b2301b13c800a08069e50014e88012080d8cd003eac807a0800871027a90801cd8109802b8080fa9d005e9880140808c1700298080b80800449085a10810e0806e89005e14815c0800f3166b73c800c080023b036b1c801add49500024047a88009008006fb0061b88004080033d008880807e082fe4b00005480ce46e008039608033fd028a5c802a088e38001c0801f9d0ed9f080060800841102f2480020807ca3000e608004208ba8001808001c900dba8802c,
  0xb8aec001e088e74d000028805e01eda4059609d38df00001081da2eb52c000a0b2a88003c0630900002c7310c002a090d88000a1aa2c4000c080123128175480060808b21000b408030082d7cd000ae08024335f28004e947f040006080158f01ef30803233dc8400400801c13066cfc800c1704b400ce0ad27800ee7af55c015e0832e550001c080340800af100b928802c17e780001006342000300d8c00000e080d46300011c801602cbf8036e01bcbc020808007ed0059dc805606ff20009a080988100aaf48030085e9b50000b480500863eab000154806c16f4ec01245aaa64006208011fb0030f88072080183b04021c812a3761d0017a0816f9d00138c800c0800239016ddc803e0384f800780801741008ed8800a080d159000b3480123eb3e0006c080052f182da8805c080036d009650801e086caf10000648090,
  0x8013ed29c538808413b1e000ae0801bd1000aa48018410c0400360c97380008080a69300485880280809203001f68800c080017b0c3b708008082e95b0000a0801e2795d40084079594000a0802635003d08800608118610006248090182c9400144df05400fa06c9c000ecc03bc8001e0c2bc402520800a990027e880880800115616ed8804808002b32a49c8800c0859eeb000030800260c6ac0042080550d010e28803408001cf08001d301506101140808f8d00022880240edcf0054e0801a93014254803a08000b535cfa0808608300350000a4801e08041bd0004488004080f241000570800c080003b3690488068080033b00fb088042af6c0c0046080096b006a68802a0800359026cc48024dbc4ec005010b17c00661c01b000340801b3b02176880060806415000534801e0804d2702442080020431fc0070080227f001c4480080801a7d038f54808426b21c001211d8c00186,
  0x80161302928c801e0691200002081cbd9000104801c0800c6111e1f4803808517a900002c800a167ca00090080003504a400c0140801c130013288048050b1800463516b4008c0804f9100814c803a08000c5080028d123211004808045bb0032a080c682a544006e49b9b8009608085a900290c8060080cd490003ec851c386fb402da08000e5080032b0370e1007a080128f0016dc803008005776a277c80160827b450002a0809e0e3dec000a08005cb0ca0b0806c081cb49000168800808133e70005988006078d2400220800f9504f1b8801a34971400280694a40006080082723c238806e0814813001cac80041db0ec004e0800259012be8800656592c0014086e21500004c808208020c51122f0802440000035110c8c0b08cfb1800f4080001d1cb78080a40800841002458802e34401c0014080c9d9000cac82ee1163a803ac437b80005a080017f01704c801e42d5f0002639da2c002e,
  0x800071048d0885280804ad50003a880f00811f630009788002090c74002e080191501f8d8806205f5cc0018a6202c0012080050b20bc0080221f9524003c080654d0002f480420801a3500dd4080620815b7700083c805a0801a7b0931a880180806ae7000ad8800c080b413003500801201c83400280237cc001a49790800c4080011b1508708050b2b9d000c4080015d34f5a880a4080316700076082d60802593000c9483701c2b7c012e73d7f800be20973c000c031a34001e0800277012948801a08003710414ec80400807aed0037448086080166f020cc8801e0b4b14009a1c7b3800500800269008dc880241b9170009a266b5c0012080472f01b0a880bc0800eb9001c4080160800cfb3a33748030081a5c00d496d0ac00840800355005434825608018a700bbf8812208008331d76bc819008001fd015fcc80ea0801a69005a6082ae0861dc008a080080f01b290800a,
  0x826b3f00014c804c96c00c001897bc6c0038cb49d4014e0c2ac0004e229d7c005a0801ab102a0308014081a9a10003988064080009d0447008020051140004608121af0000e480740800679419174800604f340001c0805a01000a08800608004cf00600c803e08023f30e5880807808009d900203081da3adf3c0378082190b001484822e082830f000af080460d1e5c000e080071f0ec3c880280800ad9003438806008001e7009ee8801e080011b08c8d4808a0800493113e0880540801b3102676080080ec59000e8ddb500002008e340009a0800071020694808603b1800064490b4800200822c15000088807c08000fb080035b05dd810006080277300e07c802609351800340801459002040800608007bb1c3b6c80320800cf700edd0803c25f468003408011a5082530801465bfb80064080134f1ba38080c0080763f008a0080261a7b0c00ca0ba060022208006bb009024811a,
  0x8028ed09ff248014080065311056c807c08009890097ec8014080404300c2d4806c08114f50004f480480808a190011748042870c58000a0800e592cdb34806c01adb4007e0800c3101cce08060080003b08000432846a1000c01efa800800817e5b001b0880a80876ad70000f8800c08000e308001cf0209e1001e08e4f71000014808e7dee7801dc69adf001e008030fb01fe70817208001c100d314806608003a120ec2083680dee50008e08004ff002e8c807401fb44001e08072770009108028080028308002ab03cf01001202033400380d6e0400b202d4680012a73ab400128c22c0005c04cd380054031360000ac64fd4003008010f100365480320800067067438801c86b5f000020800d79007fb4803aaa1e2800783702a8003c0802149037b90818808005b3004720815c080074f00336880d21302a402e6080116f04ca8881141151d0003e27cd4c008a08274c90003808036,
  0x8089b9000900804a08154510000d480123dc958004e0c7c9400520800233080049d00d9f9016204da54001a08598f900005080b4092b357000028803408003fd1d54408014681148001608003010071648014036a54004c080010f0800407054bdd038408030a900290480480811e5700093c801a08048b9042020800c090268000c0800ce32bb950803c087504d00003880600802dc5001028802808129d9001cc8804a08e1b4d00001c804212379000840800b650015b881f60701dc00060801d89002cd0802008074b70056908162025d9c035858311c000e14a4c000960b0e34000603d658003404f3e000660a6197700000c80fe088258004c865bc0001a0805b87000e2480ac080002f054b7c8048080748d0031a4803608003970083e880060809f0500066c806c21309c0008297dcc0066080187d004b0880640802acd00369080aa080690b018764801c080a699000654844c0800617021a348028,
  0x80049d00318c801204d040000c080006702431880380831e950000c8802808011690adb388098495dd800641cb210022e02bdf401c408009ef208c64801c08005bf00daac8008080269b000c8c804208005db0800623002ec1000a0800d1301ac04804a10ecb8002808003d100553884d0080059906fce88046084ce6d00003c800208028f700cea88052086900b0001d4802482178400660800be13c95a080801a1760004852c6d000520f5f040050080094d208904801810e7f400420800e1d07e6888036087959700013c8018034dcc000a04d3580042081bae50000e480060800305078e5880385e517800463b9e44002a080088300d608807e355f4400aa08000a342e15883b808016eb012408811c0832ec1000790803a290664000808132af002a1c81080800b1501e79c818a14e2780150041958001a08012410fcf44801201be5000040800a6706c8e8806e085da8b00027480a6,
  0x8cb2fc004a0a3fbe1000010812008011ab013630801e08008e1017ca4821c6083540082080005308000610ebe19003c0817edb000420825a080d2e30059d48216020cc00028086bccb000030800c0c1ae800320804a450019dc802a12eaa0001c0802fed000708805021a4080004080303b08094080180822951000cf08042035ae400cc0808f2d000da48084091e80700003c806e0800445009b508004080024b08e7e88038082ac801f201da8c00160800db70080e8804a04ac44003a0f150000800800449008c00810808f7e35000010808a04b28c001633cc90004208011a500290480669e8aa0001a08070c3001d44835407556c000408601c009608014e30038708006080274d01638c8090044b5c000808023950023a4804608000711a61a8802a0508bc0030467ed4004e2b84c8000c080050331f3e08002154b74001008000ef030d2c805430750c0078,
  0x82d41b0000a8809608012410e30c4805608007db012f50801008001b71ba8f0800c08003a9004ae8800c0804dfb00dfe080260801669000a0c801208000c11b9ef08082080037303816c84620800eef0060a8802a08027e3008f948024080008318d38c80140235b4001608028d9000eb8808c988ae000660818d3d00055c8090081e50b00073c800c2e15e400120801c99005b78803c08001072798808042090045100002c805a0f10780012106a540064080d4050049448164068d8c02f808140210000fc80ae9408d800080801159001fb8800c08001b7088ba080280803341064950800802c74000220800b990de30c80cc06cb3400aeb8e648019240af34023a080b821005e50804203689400021290c8006c075a30005808000ad0436e080920808f99003614803c0822cdf0000748042085a3e500014080040790080008080e363002368815c0d7b90000c08003d10076588006080259f0019fc8034,
  0x5b2f7c00b402260c01aa080b6b1000898801608002bd2a1d34801a0800137062108801608e56c004408005f302943480340945fc000c6567540030269a6c002ab2929000980805c0b01be6080c406fa68000c080041901d340802001c90002c485308800be4a50bc002a08125090013c88024080ca000aa080178d002fbc800a02f7d8003663b18400140803eef0035748010088154d00003c80b4080505301f02c8098647494002e08017c917001080780802923000ea081580807e05000d10805219d4240030080334701713c8048080028d08002f50065c50068080f88d001a9c80220800305030e28801205bfa40044081254b0000d480ae04f400026a09200670000148036080015d080065b011ec100220802527015da4801e081ed030000c08020080001d158600802a1a989c009c080e525001d2c80100801bd7000d14803208013910282b08096136e9402380449f401e6,
  0x80009507c98482aa09b250009c3b0b68014408000ef080017f01d6110200918490001808030ef077e40801604d9f4013401cfdc001808272e300089c80160800acf011bb08018101be0001a080049d9b1524807c08004e10044c4800208018d10c959080120800119080034701067d0004253fd4000623b758004a08b06a700002c801c08008270102fc804e08003a925d43080662bfb9c000c080438d0426b481ac0802e2501da74807808a126900008c802a0826749000770802e866a54016808506d70000548068082324b0002ec804202e73005c808079ff0006c081b0080035f361e608008081952b00025080100800551003ff0800e085632d00013c80040800ec30218ac80061fc50000020217dc0048080355101de6c804c083334f000264805c08008ef04f72c803c01ec1c00340801ab1016f5c8044080582b008e1c80180825fbd0007fc80364aa75800700e3238004418b45001c6080130d28d3dc8188,
  0x322dac013808006f70fcef484da09c2400008080211303aed080fc070888004c12a0e00050080155f00ec8080a214d124011a0a4bef3000008803a08126f7000b7c8066062988006e46b1cc00166cd8c000320828cbb0001c4806007fb5c000c086047f0000c4800c2b3fe400040403d40054085adc002008012290fc2fc80fa08060e900ac38801a08037ab001dec801c049c5c006611f670006c08000e3040638802c080082183cd20800a080556f00791481100c913ff00000485aa8fe2a801341ebe30000a054bf40056081517500017080540803c65000d888012080028307010c800a08008db0388b080020e7efc00d03e79fc000208012df0068c8800a0802735008c4c803c08017630ec304806e080335b00058080be029c9400b608335210000e8802208000b508002cf02c9dd0014022604004201c0a800d6963a74010408150010000f48138,
  0x80207d031c98800896b7880006031fb400240462c40046c234480018482898000c10000132274008018080a8fd00ccf0805ab5ff44004e0802669002b80803e084bb7100028c8094080010f053c1c8008081002d000f648040080775f012594801208023ad0020b882d8048c38000c0800301a102a0801c080087103ce88806c080001730f87080062ec71c003208001150800151016661005e080ddcf00023481560800e21363fa881d60801e6d0030d4815406633c02a0038b5c000208005fb26d820800608033410169cc800a1e0b40008c39f6e80012db8b3c00060800a75002768805408005db2db3f0800a0809ebd0009fc80140801b9100090481720804d41036930800c08035bf00e718804a053924008a592c9000a038d3f00062173e3c00120800dc9002f7880180b56880006adec6400100800f31004b848006080006b9a9b608078080015d08001f301437100b40e9b380012,
  0x88844500007c80960800d3f007130801e080a5d900019c80b8021abc0020080020905c5cc8022194fa000b0087034900008080b2083b5df00009c802a0db46800240d548000360c227400140821ecf0000a4802808025190009fc804209dff800aa0740a400ca23de700012088f6ad00003c807a036bd8000c9ccd000024244bb800640800aa9360330867e08268c90009cc809e0801273333268804843e008004e08004eb004c7c80460800053080034705820100a408016eb01ad2880760800407041214802017a58c00887bfda400209070dc002808018c708ac6c802a08000890340c8800e0fca64002a0abec8005812d698003203d63c004c08008ad2e7874801e080040f271d40802408000e5029a18803e06481401480800dc914535c811c08aa3d700005c8100080c5c3000a1480decf010802c6ae73ac0204386504016e5688980028,
  0x800373111ec0804808045410008b0800613eafc005213f50000080802969002030800408007db02d7c880741fae0000cc02b088004c0802ba9004dd0806e269f4400540b838f900000480120aa146f00000881248420a0033839683000040804193002a4880240800955003c608036506664001402134400a00ba6b400500713e4003c0788ec0034084da7d00018c83f0080052f34170c80740800c9d00140c801e1d582800280800dfd47185880200838b0f0007a8803a080184d00d9ec8032c98ea00018128ad000060801fff00787c805a28c31000720800841093f048058074f0400200ac2d4000c080056500f5248012142a20006607121c00d008027d100105c804e0800e9b0028c8803c8228a0021e0800a21010834803a08002bd006f90802c03281801ae06117c008008003cb04f90480120800283a6af18808408111a3004370838a,
  0x5f0e00228082351b00073080ae08006470243dc801002f2ec000e6cf718001c0a6c80000808008830d9d508004282a68007e0801147000ce480c8080307900c544804e080056500a9c080220803acd00b5d4800c280134000e0804be3013d38800c01b0d000c6a7156c000c04739c004620d780001e0e16cc002a0805297004cb080060bccc4007a083da21000050816608001610b02ec80680802f4d000d6c802492d14c003408efbc008c14585c0012097c58002a080041b9aaeac80761c093801a408fa0bd000060800c082869d00016886600811d4f0001088006412014003608130b700201080260800607003cdc800c08527c300002c801619e900000608118c700012c80140cf5440018080b22d0023d4802e08004fd08c64080205800002b542eac0120363bc003408000b30dc23c80780b231400260801231006338808408008271054708078,
  0x8001cf10bef480123c6d08002a08068630071ac802a64e90000020cd454002ec6f2a0001e08084e3000d5c8030081f145000084801802fcdc00560800c951511c881ec04583000ee4b5e4400180801a2d00510c802a0800aab001b9080380800047080033b039f810018080454901e7f080a861c90000100ba5a00056080254f04f15c806408003df14244c828802eecc035c04120c0006080035b006508801e0805bfd002a1480280800851028d7c801a08000e90bd39880240803f91001bd08046d522bc003e02ba68003401bd200072b9fb4400ec082bf37000164814a05a53000a001d43000146dbfe8001808000590c878880283a20a80066182e8c007808002b3006144801808004ff0047ac80a86bb8fc003808160f7000d5480d60657f000380804783005ea0806666b1ec001e080029508003470298d900ac080015d0315c0803c086f4a90001088254,
  0x801c450057e480320802159003c28800a10b6fc001208059b300ba60804a02615c0120080052f89858c802208041cb007cf8804eb09a6c00124db45800020534dc0016092799900004880440a04601000010804e28706c005e0830cd1000888801e0806c59001d64801e08183770000c0800838abb002b008bdd005f408ec98001e0805c0900063c80380800b11025c4c800ca077f4002e0a35180002083b940030080148d04fb1c802208ea8e1000060801e0800617006bc4804205c0a0006e080d9a900265480280a5dde900000c81649c60f400360801565001c0080540befb8003a0877bc003608009f52385a880503f12f8000a08001df1552a480ec093b3dd0000148072080b98300b04880180b092ef00000885e80269a8003a75a6140042daae10004408012b300d2e8802a08257410001c4801e080721700c668807c080f017001800801e3a520400fc,
  0x67f5000ec08003f14e9ed88040090b1a9000018800604f1c4005a0883c4b0000d8802c031520000608005110718e48006080226309968880404b9078011cd890700060046e50029e4c6be400ba53eda005780800fa30c8050803c1330a8001e080128f02ca4c80c045943c001c1ce7ec001803117c003c01db2c004a427bb8003c0806a4b000bb0805e084fb8900027c80200800ed1003394800a062040000601d5ec00322675500058080088302c820808608011a70479848078a513f400940e211c002a08041f900046880320802a89005d1480a685fd280068080228505321880ca0f749400d8080239510faf481b20800b29589c0085b80804255001e708006080166f00b23c80940a0c20100000c80380800089080010d0453ed00d6080000d115ec08006080055d4ae77c80140efb9c000405331c0062087bb95000140807208000c5080022d0156350010,
  0xc721000780b5a60007808018df000b308012094152f000014803c0b02ac001208032cb001150804808005992bfde08004641508001e08675050000848006996150001e0552e4003e08009357f62688024978070002e641034001a0801693004600803c3c8228004e0b99cc0022030fa8005605bc04001608006fd0919b0804408016190065d8805208003f517712c8062089c7af000020800608019a3002ee4801e76e29800540802011033e308046080003d08000a304a275016a0de8f000640250f800860801d1b00505c801e081437b000380807e11d80c066a080079f0431d08116080577701adec801e0804d8100e858800a2b08cc0018080108500b27480140800685004cfc80040beeb4005c08006833c1c84807008055f3009dd4801e0804ee9019b00800c0818e830005e8809e7d866c004201fe58005e20ccac00a8026a0c00620d79480064,
  0x80018d15971c8018080d4e7000134801208008510973e880060800fad0371b4802e080157f005e8080ea08009c700455480480813c690000b4805a9449b8000c53c010000208032c9002aac801e082de050002b0805a0774f4007208021f5014ee88004080628d0066f080a26a63d4001a080125f001978803c976a800028081b97f0002d0802c0802065001378855e08000ef18d874806a080229f1473a8813a0800e3500187c81080804165006104803c3d604c00301b5d1400780803161000f14801c3800003755f3c801408011ab08bf6c803407b9e4001891a16c00380200e4002a57d0c0002e0810f79000714803e033518008e0800259c603b4802a08001330248b88096102144006c080010f011874803c080657d0027fc80200aab3400a6080808f0004b080840801d6901a6b880b4567780028830a89001b602262c034e0ca6380056080034706034c813008001a5120bac8026,
  0x8601070000e8803408000c15acc60800e0806b1100ac7c804662b0f800120800fa1017e5c80300b142c0032080139f00131080161d8cd4001a08003f505b730802208003730126e480028f6bd8004c08002f90298b0800808048ef000b80807c19e7c800443f4d0000462ef194019a01c3400412186a5c001e036660003c0801bf700460880201116b800b4080020b00d240803a08005cbbcb98c81aa080058f031a2880900800655106b18804408001d30da1108072080f60700019c801008001a50cf24c80020dea48005868503800680222f80004aaa9c000ba080099b005bd480686623d4004808012b30123f480280801ad7009ccc803208000c1040ee8802a08fdd2300003480120809805003d40800c08cf73f0000888006080485900070c8118527814047a0800c07004ff881fa7845ec001e0812289000b68804e08061ff00d72480220c6fd800c80a58f8004e,
  0x76584001419da5c0078081757300035c8034a9bc3c007e0f2e80007a080fcfb000104808e046950006c1901b800200848815000088801606a79408120800269138b4880368e8ac400280812a8500017480081d15a40006d98c10003c081e8d500015880160807a9b001be4802072182c002401daac00d695014800240800139bb0470800e080175d000cd480241fedcc0034080051711664c8026080170900e3788004080015d011cd08012080247d006b1c806c080083f01a4fc800621550800620850f2100012480820800f53002d6080080801091037e10801c05cce80038028b28013208015f7087ab4822e0809b1d0008f880100801c4b00aba8868a4be634002013018c005208093f70007b0804e1d5614000e080392f0090e8801c64e1e00006080040f0aead48002111070003a01e6fc0078080d6c7003ec4802c08e6f40006,
  0x800c3100943081da0e7934036623e7300078130a0000a008013eb0144c0802a089c61100003c80b40513240012a56de0000c08003b9a90f388018080012545a06880300672d8000c3ad4600008092b4b3000010800c0802267101c78803002e778010c021480004e08083e7000da4802a080099b0755d0800c12acf80014080474d00445080e808006f7002880801412c148000a36a7dc00b402f6dc00f0085ac400627a4b18020a1ff954001c081494b00033c8488080a49b0013cc801208973800304f8da800661c14ac002801cf5c0014120f3400180682fc01000800ed100198c80840803ab700041480b60804b0700035080820848e57000054803c6c1ee400380f242c004e42c3e8002a082880d000cbc805808526c00240a13ac00127c82b8003008013df067728805405ad5000ba,
  0x583140026179d28000c11e2a000fc37c778001061cf38000c08047cb007110803c080cb03002a18801a077dac003c08020b9003dfc8072548a38003401b180001e080317f00428480420805bf30120c08014b35538023808015430098e882043281a0000e67b5a405e00800481003b1c802602492800220801c990044048090081070b0009cc800208006a306b5d0803a080b50100024c8006bb63b0000e0800f6b0109c4800c45eb24003019b484002a080033b004c18801208007c900c2cc801e081bd0d0016e88004086b5870000c0808a080004908000950847ed008c08000e521030480180200a400060812af90005c880283e44c8002c08018e500b710806a080074f0570e4804a0849285000088801c025470000208021b500c7348018022834002e4b0d800092be28b400120c7f18001e24411400b80805d190006248014082801500070482fa,
  0x80ea43005c4480d008007cf013d348038023204046e0fc998041e08011810400bc801e0804729000810804e1f845c0002cef8d000164874c40054082f44100006c805c08010390b345c800c080563f00038c804806343c003037fbd4001c0876f5d0000b480540802d49002ab4801a0805c510002f880460806d9900021c801e0801f49006180803220b64c001e080020b01d1a08046038ff4001e8aee68001808012fd1d13d8801e08011c53a5fb480360f8640001e085af3b0000e4801a29d130007e1332c400de24b3380198081117100011883780472d802d6080772d01b77c805402b754008e08000b52904788054085119f000060800804375000340d01b8001e0227dc00ae08087bb001e90800c0800f59108a388012256b8400549a8fb4000c70d88c0042080002b100003d4f9891004808001379ffcc0800c080253d011ad88006055a64000c,
  0x5590800660cbf3400fe080034705e93081000802b69000ff080860800fa10b99a480ba08031c7002d5080ee46f70400066f0618005682c774015c080092b001d0c80a009f149d00000c80380807a0f00dfc4806c01ac9c00240aa18c002e1b61f8001e080c91900165c80060379b000989682400100080092f027cc0815801ae10000a5d7e0c005619ae700052845814024c08017f300c00c80060c07f805f608c564000401e7d4004a78b600001643586400260614d800060c859c0040081fe3b001014800e0acfa0000abce8e400307ee58c008058916c000c08066010008d4802a08000670800509047b01006408140990000d8802608000890c01fc80360802803001a8080be0801cf300b7e4806c08011d70154d480660800503013f2080680a17b000be085b9c100008480420f12f00096ab8cac0038,
  0x1079c8003a08004a9c226bc80125c4d20000c080651100d728800e080052f3dd144803c080413b013dfc80240803d6f000c94802a05cae8006608456e30002cc802808006ad0a2984800e0801391109ea0803408001fd0800239007d29004808000250f6378803802b298001808018671473e8804815efa8002402e310001c082098f000798801a15effc008a093a645000010803c07e1d80006084974d0000ac8036080363b06d0408030081ad590019a0800c1d2168001c08006d30ae51080e0a2e7d000760b48c4007eb148a80174080002f08000a7255301005408007d304156880f064edc803e608022630015ac81ea02f83800e4049c50005426b638000808013af001cd8802a056e9c0028082ea8f000084802c0800b034f9c6c801e08001e718b6208024080131913d7988058080179f0d94588008cfbdb8002a091805700004c803c03fd1c0048d3321c001010aacc0012,
  0xacf5e4006c0a6e0c0050091ff4002a08038d7068bf0801608008295ec1ac803e0800455056618808a02467c003459f7b400544d6a54005008b33ff00004c80180880a17000094804608008716f64f8801408038e1001a20801e023ffc002e0800d7964d4188006080b7cb00072c801862cdb400366e6a60001208019310994bc80440800a9f08f20481f80801b65084a0c8684356ccc00ae080d981002fe0800404a928000208021c7015d4c8082080002f13f0b0804a08476290000448006033b30000408009adaea39880180802897000e58802c08041cb00b1a08034045eb8004a080a4690001dc800a1ce57000a2be8444000ca803e400509b584c003a3ab42000122cfd3c00cc24492c000c01ec3c003005052c000808003e5042284803002beec00648764a4001408002b3016964815a4711c8037e081087d00015c8572,
  0x800665527798802a03058c0024080f709000104810e08001a501f720807008002331d73008020080105108c740801c0d75680084034980002409e778010808031b101732880080c5d980042080005933193c803c0dd32c0042080a03f0074f881f0756138003c1098c0003c080002905c8c8c0da0804ed700fd6c800c8c210c03960800c9d0102d0833a127ee400120974613000018800208001a35b6c848006080009d04364880340800089080010d0207c1004808003c7011430803c0801e6d03b7d8806001bfa80068103d9800943a1700000c0800493003c48802608eb85900005c80100801a931b4974807208021970902e880320688f40066080010105d1e880d6080033d02d024805a01e2e80092082925500094480240840fc10000dc810208053410055d8854c77a800012a0801b6b153e7c8026080c2a7000460808417a298001c08001c907e720800c725b080042080120d0037748084,
  0x3d7bc40022051228000e6f3ab400100805f65001b3c803c4bd73400062bb2b800aa114f7c001c0800c61095cac802c080011508001cf11c99d042c98a6ac02520805d410008a880589887880066cd6aac005408010c11d7b7c804819d4e4000e1e99c80022112e6c007805484c002408001cd33be148012bd5b08001e0351cc00120800095081fd8805a0800c9d0f936c807a01c8b00010080028306357080380846f630001c080300800f4f01b0a0803408f8c8004210c5fc00143f0b2400300800223007a0c802e0801a8705ee908018080675b0098a0803208ac7c3000074801606d650037208006fb4ec42c810a0415b8000408006f70c01b080780e6e20001208002ef01395c806208014e3005f9880de05977c0078081b877001c3480e802a6e40264049ca400ba08013d5004ec08050080759d001ae08066080018508002a100ed05001e,
  0x8027c100bb8080260800d810273ac8010080006d06a434809c0800c9100f8ac8014229d2c008a4b16a000462502e4004208028bb0031508006b8aed400444ab48400240be57bd000004808a1df0e0001601e5ac00300807f61004df4804208155e3000990800c1c39c8002a080035979acdc808c0803a67004294805808094630001a4802601ae300046083856900008480e607da680294080b0530001d085ce936a14003608d7a6b000018801a08000590800139373e7d000410ba14000c08068ef00119480140803a87004a74803a38f418002c080055d0d0cc0801c460c080062bab72c005409a6e4004808000f10800511017795007e058430007c0800623011c288014080003513f370800a080004308004cf0898ed0024082066500102c801208000a361af10802a08003cb0056f4801e1609e0003608003f50082ec801e08012bf027c488044032570000608072f50008e480c44eae0c0038,
  0x281a0c007e08037490029588038080085d0028e88006080044900436c80be146130001408007cf00854880ee14f70c0032047f480028084c78001a0c7c3400422599a000120b0bb4003407272c000c1e9e4c005a08009a31b1d8880a808004c708009590034f9005a08055ed001dc480900803cdf0025a4801a080011b101ad08040084acd500003080b008340c900005081a2080227f004404827608038cf001b608150080003b3c9e4080ce0605a400120825ea30000808132080019900eb24802e0809d27009240806e02c8e4003a080232701f470800c0252d800cc080060d0291c0800e0804f85000314802402189c0012082148003009cd88001c08008210175e0807a08000ef2757f4808a0800a394acbe880ac080004f2259c081d0080009d01e3a0805e0a32b7d00000c80b6dbdaa802140809ce90001b0830e08009c70a7a4c8024cbbf9c004e080629b016010804808009eb02044080a0,
  0x8000e508628c816808007510a96ec80d4084fb2900013481d4080217d1350048012080009d36623080221588ec003c080111512b70c800e0c114800ca0810b9b000e4c80900800a7f08de94800e089ec930000688066080a5970043e48016080022301dc70806c0800fb5066eb885348064900032080a76b00c0f48042287318000c02c29000040d8bb8002408000b5014dc0805c246778003008271a9000a28800c3c75b0003c0803c1706b8e88046111d74003e0800c250c7e5080760800bc3034b5480da0801da70063b0808a044834006404dfac002402a0fc007208006bb0102a881dc080c49d000a90815a0822031000ce48170083784f0000f4801004ca9400a4080258d00b06c82e808e334006c0802c0f0038a4804608000fb017e808044080045500de988022080030108006530076bd0032093afb10000108034063e8800a80935be900001880422d405c00ba080099b4b13e0803c080836900fcd88012,
  0x889f77000040802a03ea14022220361803d801f22800061ccc1c000c0abd84005a61b0e00042092cd5500004480220800be10a1aa8809630a0140006080055703d7a080ae0802a8b00144c804e04d3280018080012502e2d8809c859440006c08036d101eb88800608059210031a4801a0801b8301a608804008000b3172c6880560802e19004574829208003b3018e5880565ca16c0088080026b016ecc80cc080028708002c502ab4d00bc087453f00002c80a8090f663000014808402992c01f2b441f001b008002c500601080f6dda6f40028080357103cfe480020800b5700415080400946ac1000030801e0805315006d44807e080035f006c4880480dfc98003c4e201001e8080166f0028a0802a08009d9407c9c801e080afcf004f90803408023c5002da8800886a3980012080387d01ff5480040abc3c00d208004ff7d97d88024080137b3a4d00800c05fce8002a1daffc0030,
  0x90888801aa9a838c005a0542e0006602a9ec0210038edc0036d4bbc8004c080d2b3002fd0803c09b028001201d244000e025958000a0800257197d9c804202f820000c0800fb30660a880140325a0005e0829cc300009c80e041d70c00280800a7b0389c480d808000a70364a480680bc35c008e08025270324d8825a0918640010069204007a080033500d07080ac09e35800a8084edbb00007882880801b55001038802008293c3000118802235c40c0018080006508002ab031b5500980801e2f0033f480220800283005f10802408002f508005c900a75900982db548009c2532a0000c463d68008a080028704cebc804808013f900125c801e0809c11002f08809a08022ed023e8c80540802275076794809002d4bc00020802f830ad3f8802408000474239208064080018d04f8a881bc0ad5e000bc02a748004e080232700265c800c2ac6ec005a,
  0x80014b01284480180daaec005e0801ff300b2f8800c08002e708004d500e91100780803577000d808054153f48008c0752c001da080160703010c819608078970011a082540ad5d2b00000881a4080345500a2b080d8080016f675ac0816202fbdc002408000c116815480520800fa7071970800c080f1e70002b880a80801807064368805608004bd0057f4802e08034570062a080120800c9d0650dc800c2eb414001e776d7800320808d910064f4800a08001d3161370800608137a1000294803608004fd94c81880e0024e68000a080a6ff0001bc80422dd92001645e25180072036224007e081ad8016c06d6e0004a080277700cbbc80460805b670264c080ae03aca4001203624000207c13000010036d2000500800281332cc0800a3149ac003636174001640fdc8801cc080122905232082b203225c00061f143000384b4d80007008016d30458a0805c,
  0x1393e4001076d43c001808006bb033b6480068b88280002080ec5d00244c803008001c9059f24800c52f9dc003c08004a900334c817e08119530008b8806008006790291a88080080685d018568800a080c5090016a484880a0acc006008655250001648076178488012008000e3080019919e2b90018aa17c8012c082a4ed0004208062de1004003c10fc54000c080015b0bbfb48030084f0390000ec802e080555b0050708018080079d01926080080800083080024b215571000a0800727005c94808c080022310d95c806c080052f008fb480420800713003268801c092215300003080080800409006a4080640800b6f016b488008080150500b218800a08010a3035b448098080003d1995ec81cc0808aa300029486f6080014b00f36080080806557000410806c8877380004088e451000090804e1a6a6c006808002b306c254800a08002e32896b080680802203003a608022080015d0640d480801b0ecc00180be33c000a0806697002b688032,
  0x802c8100124880620801aad002bcc80820b7ab002ca080011b1d769c80b408079c9002fdc80140e8f84000a08012b90bd1f8800c07e30000320827b2100020c80060482b0001e32e9ac00660439d80064312fc000ba08003b30043a480020800115011dc88030533d680036069e4400a20806b0500b6d881e608000b501cc6481bc080834d004c94801c08135e9003ce4806608013ff001ad08014029fd8002205ecd400aab1aab000400b9a300006023f94002a08002870199b080963d1cc40026080015b0f2048806608024f50e92b4807c6b37fc0026080485900072880300684e800ea863c0c03ba0800827012a608124256ea8001e08004c71434e4800c08091130126b4805c080eb01000d54805e080179f000cf0803c08b445700001880325938ac001008020890b1e1c804210b3f00260452bf0019c08000c1ced3a88030025a28001a,
  0x8141af00025480de0802681000f9881da8665e40072094ee000300802c4100ed80810244c41c00040805d65004af48026042d88008e0801e2f0b1c6c809809800c00049f8fdc0096110688001a080078dcb897c8082080867d0156f08018b5adc0003608005d114388c800608014bd062bf880b408003d7260e2080a48f556800a808000ef044e5881f20801b31000e44822c1b522c0036080134f041ca08060080373f02a960800608005d50401dc809608006b92c3b98800cd5f8d000b608009856df0048024080bcd500053c80220806ffd0043c8803008b35df000018807a0ce4d400e404a6bc015a08007610cffd880fc08000a308000ad039031004a060a84016608000c508000fb1abef1000c0800b519a5b5880183047b8005a03f0cc000e0801b250008d8806606ce0c0072080661d000878802a0832b25000064806c7ce8fc041e080013326f640812006978000320802b3d012b9c8082,
  0x81482b000b4c801208006c588ab088018080079d234cd8801405c4b000100810c790002d0806e080207d000d34800c517f54000abfca78003c0c2a30006608000ef080086901676500060801a2f006d38805a08072ef000dd480ea492570004292f16c012608000bf11dba0800e03d9040048087057d0001f4800ccf566c00960800167027230801205c314010c025e6c01da08019db086400812e08e0b4900003482e0080710500909c824c33654c00cc0800133ac4d3c803e0804cfd000b0880283475f8002c08002ab00c130802808021b30090c0805a0801445002cac802a08004a32659088008a81be8001002e728003210b344004e398f38005a08828c00b204fdd000080800f47465220801e04a8cc0016080022d043d28806e0811e3d001414805a04517801363b937c032a080c29f000168800e05683400420800c41057f08801209122530000348018,
  0xa2abc002a08599b3000030801a05c494007c034d94008a080016100e79080c60802f8104353c804a08031450041908010080121d060cf0800e144ee4000a080073783a000801ab21e1c00700800101016ddc802a08061c701fde8801e0a9412500000c806605d6300798080413300cae080686695500070080023b156690802c033de80016080003bc6fb4c8026b574a0002a91846c00180801ecb1808b480361f9b700022080138b002c7c806223b798001e08000c708003c70221b5001c1e47dc002c8a80b40046089a307000030807a0a1564006008003a9054754801e0c1a2000180a3c6170000108004080130d0670f880180800cf10044b8800208038650089ec800a0810c4f00012080b008085090017c080460800425080050300846d00080af66c00660801f7500075880488dabb8004e2463dc005886f60401fa0b6498d00000881da080889300e64482bc08144130038348018,
  0x8000c108002e302a39d044424a6bc0378082425f0007ec827008000ad08006070150fd002608a06a50000508022080024b13299c804e1476f00024736c380006080061f39e64c800e0802629017600803c0801b47067828800608033b905608c807e0860623000280802a0691c400121c4b48003c0800ad900c2b080643440b8000208053f3000a04800a0865141000150804401d038002a1852e4000c24706c001208dc20b00003880300ff2a8000402961000620d58bc001008000b3077eec80360801da70026a0808001df600084080098f011588817408002f9a888d080ae5b996402d001e69403d8081af5f000284802a054af000280514e000540b02f8000c08009f71bb8e080c60434dc002a080002908005cf0681010066056c040008080409100b4148016080103941c0e8800c0819f7f00012080ba03681c002a08105e300013880120dd4b4005009752c0028,
  0xd3ed80006080085d906b04806c0800acf5c028c808c08008ef0257148004082287f00084c80b4a1cea4002a080ca9d004548800e0814699001c94807e080364f01e58080c4080014b0c2538801e08000f100fbf4802021da3c001c023a3c0008080a80b0003dc801608104390053e8800c025c50001e08699b900006c804e0803dab007e18802608010c10dc274800a080029524cd08805a20d354002a615030028a3a1f7403a00a4d24004a23d268006c01d650001808001c902324080a0080108700df80803687dc440054080327500285c801e0801529014bb08218416c00000a082713100006c80b64800800036080040704adc4800a0812271000600801e08012b90b0ed4802c0228ac002812a26c002477cd5400380800301070abc800c080024100e6d4802a080222513d158801808034af001f48806013fc2800a60803929016e54803c080275500083480303f15840078,
  0x1210b0005c0a24b4f000008805801d358011c11eed000d26187dc00600aa794000a094458002a02d81c002608013690a2f08803a0868edf000084802a2c00100036080c20300609c80180811440060d45fec00f6585c78018e0bf83c02280baf2c011208075b50013c8801e5222ac019402de5400608612b400e40fd30c00be2421300026d8746c0076073008006682c9a400141843cc001208028bb0018408004080b28b0035588012080085f0031748086075cb8006a0801763003bc4804e080134300370880360808c990050ac80062630a00086082db0300061c80d208044bf028b108120080038f0750d082ac189e1803f0026648001c08249070003c08066080038f016d348014022ffc003008019790831bc803a095bf80054080025702b6508066080281b024aec80440805f770076dc8052,
  0xd4ad800240803a31034fb08032080664d001024805408004e101e9dc802419325c002a6bc1c8015c080062f003050806a0804a39028434808c42f8cc001c08003df061dac805c7fa7ac0012094bd00034080085d0047e8809c08010fd08ff70802a1deac40060bafa74010e0808ec70036c0832008002d764fc008282038c0c003406f4440012080008305d390805c08f378001c080037310e78080d4081b9bb000088801ecc2fbc00420807fcf0002788040080160702c478801a8cb2ec00d208013bb028840803408003fd0082c8808608003fb13c81c80120800dfd004e08802e0802bbd0010bc8066699600001808001cd04a910806c1699980032080315d0348a4807e0800d3f14ac98800608057010039ec808808018df000fb481700804505010b1480c4080954b00033c827e1667380204035090002a0803235001e8c809610be90007c20bc08001808006472e1628800c,
  0xaa3fc008a08006ad08007550034c1011808004a3198d508186a2978c03c031b54c00fc81513c003614b1a000360800fb30e6a6c80505e010c007859ae2c005a080169f005a7080180801ec70007c08034533d48002c02b780013208024b50011a480040889dc70000248006080019900a5d880d8080238f016e1880260803923000914800c08015d700dad4808208476bd0000f08032080312d0073b4800a08066890219a8801464dc50001e0805cd102998c801208047bf01571080420805d7902921c813263d5f802a063b678008a068e0c021602480800c6080025998359c800a021d3800d4080035f00af40801008009a31c74608036024a8c003819693c00580800dc74bc2dc80188f6afc001e0800139c66fa8801e0538440060080011b0999fc8084d70ab400e4084cfc014608000a708002e701d8110046080020909dee4801e095e8b70000188018083a480090,
  0x800823002f24809a080009d02ac7881bc0800f7f001080832c0282b8003c080006b0537b080580e9400003083bda000f206fd7c00422ab7e800540801ead002b1080960374cc0088080230b001f148048168a8c002c61e0dc00060d08e000d00522c001ee05d9ac0076080074b12883880362bac04004e0803c4f002af080560b15140022068700002618347c00ac080033d00c74480d808c2791000024836c0dded4002404329c0014025594008a843dd0000c7cdbe8003a0802911002ab480180800359009d2c82e2080065b00933080667f7e44000209d600006008002090166c08054080df5b001e6880540800fef02227080424c189c007808011150029ec80220805fe7000378802008041770007a8800c226a20001608060110037d4800e08008e9001c18807c090960000208017f50014848004080918500018c8020,
  0x80013d08001a3014e61001608045610033e480140802a550533e4803a080011b19471880c2080010f01166c80d2080074f3cfa108040047df00042080541301380c8042080023b08002cf0412f9002a0800529013e3c833208002bd08004ff0087510322097ac401b808507730000ac8030080035f06c3a4804608006f1041910802c08732590000e8800a080002b15a4c4800e0a122bb00000880160802921000bf480a401a8ac000406950400060805bf100300080187a4c30001a053ce4001038877c00620b4edbd000008801608000490800059031b3d01020800e35001d58806618fc5400261615f0007cc91218012e47d71c0108080092b01e3f4810802c2ac003c0800abd00df6c80a80807fcd0009c4801c175fec007808011ab002154800e7840d000664c3144001207a00000dc0804c2d011268806c048b70000c404148000808064c701d948808a11aca4017820e6a4003017709c005c,
  0x80036d00b1d480060615f8001e080004f08000590791e5006608002f5009be0801c0334c8004e5d64ec000608041f9002e80803c289c98000808000e30113d8801e08186790000bc80700800b65002a9c8012080015b03f438801208003e5080044900864d00480800d3d04e3b4800c032fac001808003df014ae4802a080049d00a938806ed29d1c002a0802329000da8804c08000fb0316e0863208007cf021374800a080076d0560e880240398a0003008006533efe80807808005db039e70807208004ff007464802a08004a3004518803608000b301a55c8024081b3b30000cc8008080139d000d54801608008c300ff4880140800af100e6c0804008008e105f7c0805a04065c0006aec600001a08012410152fc80040800dd5036d14802c0a26940010493d94000654eac0008c0802f4d000a78801604c8840048080421901b1ec80861a9da0002e02e86c001809c15c000c25c7f40054080033d018d2c801a,
  0x6b2ac0006160d20005a05fda400de0800e35002ad0821c01bb48001c0800347056dc0803e1ad4840046083bff9000168802c08332ad0001a0804c0801fb50a480884140724e0015c2b5438010408022b7020020807647cdcc003e0802e6f0054c88016065b8c000e0503b0003c1db62800040800cc702fd90801408083e90042388088020568003e1c78ac001608004cf0a017082a003cab001140a4718002c0809497007090802208010e70d35b48018948a74002404074c00140f0764000608006490875608006272cd40040020c1c00080806475004eec80a86102ec000c08003cb0073348078080020b308ad4804c1dbb3c0038058894030c01cec4038e08003cb025fb08036b95fec00c801a5240036080139f01b7e8801e1b697c008e0802309087510802c0806c9b0009588082ba491400b0,
  0x8039e500aeb8804e0800c110621648010421e3c00503336f40016080469d0007808008080047f0a6eb0814208006d300495c800c08030a900d68c802001a6240006085b73b0000288066084ff930000ec806c080151f014f1485705c0c5c002408c9fc00280803f9100048c807e08032f304d5508006141b94005c08253390004848048083e6c007c080001f080010f93c1bd005629ae080004081c30003c080183502287880c208014bd074fb48088080acf7005c34800c0800bcf0214bc801e78d11000b4940908000808057af004828817e08000ef4ed37480124552f8001e6b165400020801271299cf880b80801d3f1c2b58807e08043bd028c44802a0800c7700163881e603ccfc0498080026905d1bc802cc89044003401bc9c000e0f952000821154c400140671a40010269f1c002a08000a304b600800608073e70005f4801a080295d02ec408064080848b0012188026,
  0x800cbb210c7c800417c394000208001b1011ff880661c57cc007608ead0006e2c37c4014208350db000150807417cbe80262a5912c009808013450d65c4803a0800269688d4080061da0cc004e02bc0803620805639000874816002d1a400fe038c780006080904300256c80040802069000f248032204aa000060800773597a048034352fa4000808015050085fc801e080138b00262080480800f17022c70804c031878000e0801e4d00dd5c802e08017e9000fc0801e024dbc00420800295128580803cd8e178003c02f6d000da484b04004c0f32c4000608007db0605588006033cfc001804ff5c00500c15c4008232614804380800b9302845881c20fbb5c033c11bbcc002605e2e000120800709461cbc803c102cac00160802c8700a578800e43294c001e0803703000b8080227c596c001a,
  0x43e648000e026dac00660800251440a40810e02e37c019608000b3080010d044b39000e08018e5019a44806c08653d700004c804e080091d6c82e8819008000a7554808810e0800397c7d6ac802608107fb004760802e056ae4002c46b2cc005a0818d1500012882ca01bfd400420836e99000220802e2aaeb400249090fc002cd10084004208005f30fd160800401da48005408008c3383e50802401ab380026050434004cc6f66c00245b6a04000e081b7db0002e080100800a931560008072080341b01e00c82a2080064100a0a880b20318e4000c24fec40020031594001e5f71a0006a15129c001806441c000808037f1062524800608002236c0bc080f409214801e208000b508004eb014b6500d04d45c401463ec16800ae091441b0000348066081478300094080a630fe940012080006706f5d0800c080112d00c0a88078080061f0c75d8804a,
  0x800aa912fb6c80b80420fc0026080be930097188076b58504004202c6b80036080a723005a24803208009d902ada88040081c8910000a88044030a7000940806305004818821c08004cd2484f0817c0806011007448823e0800b8d0030b480d4053cfc013c121524003620ee9002b82f7d80003c292ae800020803e23029e348006080204d0451d880420802ee70a01748036081257d000da88022ce88b4000614e098003e08004bd0208b4801e019f00003008006f70ce6608004080031d0087d880bc08871f10000a080160bc484006e52a61801ce08286b100005c837e080762100058080240800f3141b678800a45852c003c09e3ac01dc0f32140052026fd0004e0403bc005c02b574004e085599d0000a0804e08002332ab894800ab2bcf001440804d1b0197b8806c080023940eed0809066cd50007e09d83c008a3cafe0003c,
  0x895675000020802e0887fdd00003c80780801eef048a4480020801c450010f080100800d3f012f30801a08668bd00013c80362d94d0001035d750000e74176c00480c2dbc0036080789700d0d88058083b13b000558807a074984023e31ab38000cdd36a0003007fb00001a12c05c001e8b4090002e080085300a71c803608141d90001c880380800fa319601880b2080025700bea480dedaa7c8001e080096b2912c4802c080195b05005480be1ee208010a65467c00961dd788014eb9154c0068022154012c12413c00d2080b6db000880811a080166d015bbc801c8ae0dc0254080a4ed00cb4480601d72fc0064048594008a0804f8101b57080902f68b0001a08a92b500002c801008005150569ac800e0801a03005cc0804ca731d8001808d198100004880de08000c70591b4801408054e902f29c800a0800101080032b05028100200802ccb098b4080f6,
  0x8001a5080b2080420803ebd0004ec800e07f1800018029530002e0834be5000054801208606eb0000308006080094910a4cc803e0801aff00c41880040bc1c0004208002a501629c80200800b650728d4800c03849401f208004c103128080ac08049e50004c881a00444f8004614f2bc00120801381010398802a68a9840050080ee7b0004248046027c18058e08039e502b6bc80b008024cb0324ac80180800c9d107b6480064000002cb8d48c0400802ba9027480801208523790001a48014080050b267974801608000c7523bd880389fea68008e201264002a1874b80002080083f1b616480d218aa8000180800fa74c07f0805e17870400080800aabbae30c80221fd340002608b25770000ac804e0d2118004608001b1011bd481b6041a60064a059e1c002a0800cbb003bd8800c08ed565000020800c03ccc8000408002ef07d940800601a3940062305b700048,
  0x3288000260800161386e04803a08038350032408036080178d02c244804e080000d337f988036083bb5100006c803608000950a3e60802008035b70411e0805e0800053168b64806ca803b4007808c574007abe8ec80030393e08025e087aa1d0000448070080014b01efb4822410e65c00d806307c019e08176a70000b881aa5d83bc0006db576800040b87d00006340cec000e4ea46800d808030290643e8807208000ef143ddc8118626a6c00061ae3980012063f54002a08001c10866a08018080009501d2b08018163ec0005c0801b0500b158803402b620003c08158ad0001c880060800c0b441b4c807a081a0b90001b881c20802f050030ac803c01a57c03a602a2a00060080013d0b5c20802c08000a708001370c9f99002818a9680024080564d0004b0801402ac88000c080015d019010807608000c703645c8050080020b017534801c08107d100177c8006,
  0x6e81c003a0800065080009d22b4b1000cd0be28003e08190330000ac806a081d95d00016880da07700c013085047c007a081ed0f00026080100808b57000f008008085345f0002b0801604c644005a87d1100054053208003c145470046a54043c00240800923132c34801cb8574400560800c95001bb08060080078b00a87080fc08033350118a880d2095b6c002e06b47800f008005770269b88050080103d0067b880722e43a4000c0863d4001cae3f0c001208001f7009420800843c27000b8080507100e220802042a460002e8567040030080015b0e7dd4802a0825abf0000f08044086cd9d00003880040800a21a82d00801480a44800f6b6fcd401ba080c4730027d882123e5ef400ea0bd68000ae0d76ec0216515938010eb808dc00d008029d502754c802c080fc95004904801c0801c7300ad648048053544004e,
  0x8003b902963480200f86cc00280803b21002b7480d80801f99001734801e1a07480012082609900009c80323657d0001e08026c302ea9c801608000a728219880180b73a80096080905300072c8024080012508001df0c3f3d04f808002e3063c0c8140080366b00acf4804808004ff044d8c80400800ae500153c803e0886f9b00002880360800b2307e44c80060800509006d108034818928002005a3080064a7622000600311a000623b56cc0072080d9790060c8800a84390c001e08bdf4100001880200824151000a8880404d8458002a0800cf71665fc8018048bc4000e030ad8010e08043e10091cc80720b17a802760eae4403a80801f4b15c374834c2cd1a4001e38b6f8001208b3fff0000b48050086d1c00040800427260f1c8038080123700169480220848113000198803c0230400014080215b03a198802e52a544002008028c107c0ac8028083ccf700009c8014,
  0x80792b0002ec84a801ff2c0012a46d9000240fd3f8000e021194000403f8dc001208000e308000fb0e2c21006e080238f059e3480b408023ad10b97c8034080107b0019748032080224b0874d0801604ce5400720800af30bb5c0800e08014710c29cc8070b9ecd4005a08624950000308038080b8f9000320800c0800b47013c288028043bd8006e871a3c00e40801025006c5c83ea195f40010c08006a1020328800c0803d0000605e0a4000208000a7025d008078080047f0217f080ae080078b0393048396080088308a5f880420ba9ec002e9b09580006080005908000952262e5004e0800013080016f103e010050348ca000540c44f800a2c97724001c08015b5001cec801e08002d7639300800c08006230f6eb8805ad79a5400180808ad7007104803608002a11b9eb8800808004bd011828803a08001bb1deb6c800e0992a8004c08005292b0da080140800e4b0010e880b40801271015470823e,
  0x805135000320802a1aab2c002e0801d6900333086140905a80424081cbdf000c00800e02df7c0040057da4003c080076d0fc9b48020080085f002894802ea51ef0001e080688701944c800e0e71b800240800265008e30805a0801da5001a54800a0800241008ef880020816c8b000454805a3bcb1000120c95a40052089a78d0000d8804e08006f703a05c806208007b51538c8816c0800025080003d679a7101c408182b70007e880060808c1d008ffc800c080259f00197c804c08005f3011a2480a2046578000e0869440004ca68240050080048101348c83a808013c3022304810e111d2800c6283f1c00460818aff000ae080440a6ec80016081d00300042c80140816ac300187c80345aa7ac005409d62c300000c800c08a4bc00020584c800100c5fb800420eab34001803c174002a0800463004dd080c0046470006608023f9000bdc820c4ba16c00b4,
  0xbb76b4000c081bff700019c8058dd26ec0018080011908001af0b952d002452c95c002a050b080048080c857006528808072cc68008e08003010092c4811c05fa7400180808e510022dc80280873e230000fc81aa08018fd015f60802ab3ea34069c52659c000808001b70800233093ae5001e058408002212a02c0024063f9c00023eec5800b4080823f0005b080481681c0000a10afac000608062fb0005a0805a080001f0f59c48026080a49b000220802a061b5c000c81798400780800511105a34804e080008906b468807c0800115958a108008398b60001e079d2c000603eed8002a082f9750008848012081e90d0013a08064205cf800861000011adddfc808a01f01800163e205c00020801bc504c9a8800608000b5080092f01778d0004046cec002c85ae7c002e1057800042080047f00567c801495207c002a0324800030,
  0x28628000a080195101887c803e126178004008001df14fe6880301efcd800242cf49000920de8fc00600218cc003c0800be11c3004801c26e6ec007e0c366001d4080058f0058088096042d44053a4e43c800321dea5c00360804423000d288046080224b000bdc804a0279c80040080002b08001cd074089003009f94800300803161005aa880020cd514007c90312c000835dab4000c243be40042080007f01c70080e44693e80042043504001e080d5490003c8801808002b30c1b58801620efa400f8994a5c001003105c0056080078d00226080e408002bd01cfa881e6080116f001cdc805e08010c90021308002080202d004d6c800a08000892e0068809008018df030348825408008ef0d0d9082b00800da300f03080200df1b0007c08b0f8f000018801a1e125c001208000a701564080100800f4d069f60801206e97c0008,
  0x602774001ec8856800100582d80020061738001808007db00ce9880462b2e94000e0800493007c0080180801d4b00d670804840f640004c08003a1054a38819a0800fe90011bc800a08008cb369660806205a784000603e930001008002ddd6cb308072080b7350020f4802c0c756400180437a400282b2e04006008066eb0013a4812208011a70af61081087432600150082577d0001008018080102500635080d00801e17078690804e41b1dc003608004550241988002032c9c02260801a690249d881fe0735cc004402c23c006004367c0016733638007a01ac14000ab890e0007e077bbc0002080c5d7000460800c25c918003c248d5000580806f8301a5e08036080179b038ed483ce08051a300059880d8083d980018080035f028198800408000ef08001f3107a91001a12656c00400801fe114499c8014081ae510000f480f6,
  0x8009ad00663480360803bf50049f080a80452e0005a06d98400302e198400100800b8d00dc2c80263564a00006080085f240fec801e02133800060813e9b0032d4801e08005030b00b0806002125000485c09c000780800ae5038b10800608039e5002bf480480820d2b0003d4804651f108017c080001f08001c907d2d100e4d25e18048408016b50103e080c2040c6c002a081b565000848801c022ef00020080430f000730801603428400660e31a8000607eedc0008080040900dfe48034287b5c001e080ddcf007b488054080071f073290800e080f8210000ec80700804be9000ce48002080189d001030804608c1f0f000054803e08008bd0115d880040817e5b0003608038080443b0006d08030100003b57b7d0801e797d44002416750c004608233d50000c081080804b0d014a3080d808000bf04728086f6022524001208059e3015c308090448d70006203005c000c,
  0x80018d6b4000805408006a106c9d8804e084255700003c802a1b940800380806c91000548802a0800989082d5c816c02078400ec0800737002f44838208017330019b0802440087801dcd236b000a811a92000220802e0d00498c805a080016f3ecbf88002a6635400300810f5b00041c802408009a900190c800a0dd508007e1c58c4000608018c702dd208008080d315002950801e20bc0c000608013f30055e880780810b95000308804c080163301680082d008031f7072f6084621caab402fa0c6b58000e60dd740018081002b0005cc800a01cd28000675e844002a080092f16a328802a777384000211fb90001808165f70000e0803c48da18000608178c9000184803c03bf54003006e4dc000c02ca940018080e1590046fc8052334fc800140800bfb0039d0802252dff4000e0801f0f00797080180801b59001f608012080bc8f002f6c8030,
  0xb60cf4024807238c015a080067f38c10081d008080cb002f2080d0180000547de40803c08022a300fca8804408461b700004080723389cc00ee36f600003e05d3bc0030080952700265c807688f878000e5c3d74002a9f309800720c035eb0000048156096f4a1000028801c,
]

theorem S0 : RSFrame.seg 52999617000000 52999617997606 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110414104500411105501140411145004104544100154105441544510001110140104455040105140144010455114414404054515104551404504104115511444514505105110540155504104545104111455115114100154445114510504514454115145500410515114554144545055011545544551555114015504155045114415554115154515155550555555514515554554555555554555545555554514505545555515555545155555555555154515555515555555544515555555554555454555455554545555505555555555555555555555545155515555544555555155555544555555555555555555555555555555545555555545555545555555555555515555555555555555555515555545555555555115555555555555555555555555555555554555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999616991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52999617000000 52999618000000 52999617997606 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110414104500411105501140411145004104544100154105441544510001110140104455040105140144010455114414404054515104551404504104115511444514505105110540155504104545104111455115114100154445114510504514454115145500410515114554144545055011545544551555114015504155045114415554115154515155550555555514515554554555555554555545555554514505545555515555545155555555555154515555515555555544515555555554555454555455554545555505555555555555555555555545155515555544555555155555544555555555555555555555555555555545555555545555545555555555555515555555555555555555515555545555555555115555555555555555555555555555555554555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999617 * 1000000 ≤ n → n < 52999618 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999617000000 52999616991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999617 <= b) (hhi : b < 52999618) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999617 52999618 RSData.cov b hb hlo hhi
