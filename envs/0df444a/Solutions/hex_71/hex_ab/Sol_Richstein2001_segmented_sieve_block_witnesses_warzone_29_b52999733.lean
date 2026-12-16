-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999733
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:13.262497+00:00
-- url     : https://prove2.me/submissions/0cdba0fc-1cd0-4e63-ae6e-46e4b959fe68

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999733. Every even n in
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
  0x80065b002fe8801a0800f4f001d2c8006082b26500008880104c5c48001404f510006602698c000a8c8710001208025b10008ac800cb9442c0080080061f19157c80280491c4000e08032cb00d5b8802297e534003e15e258006408007ed43ad008044032968004808009c7014fc8801c087b90700015080a4080775d005998812a08000610349a481e81939b400280800a611973c485f003188c002a08006df927d40801608059b30022448008083385f00044c807617acd8011008003a9004808801608019fd0639e4800c08050ed013dc4800e08018d9000f588004080371b01ba50800c085864b00004880360800dbd004e9c802a0800239011b9880140801a4d03f6b0800c0815a51000508803a0800823002a6c801e4775e80068080657d005f188082080f20f0043ec801e0be3c8003625275c000c080057700a2e480f206ce50002a08796ab000044801808007ed38ce3c8040081ec4f000da4962a,
  0x255a5801060800a3d00e424800c12639c0044038fb40016a139d000860283e404ce02cd2802820800581313904801c0815bff002844803c426bc4004808009f50033cc80540df5e4009c0800b7b429a1480020800aab009dc0809401d538006201da5c00ac08020c3001af48036080074b02c6d080260800139080049d00efb50024080015171e5748024307f7c001c080013300cdbc807e0800d69001f80800c14c8c8000856e7480024080ff8b001d5080280802ddf00114080120802f0903743480020805ced005228800a0801369022e248012080004f031020801ebaf06c003c02024400143088840010088fec003608000430800101babe99002485d0d00056080e4d300091c80240c349c00de740b00077e18e994004e08465e3000048801e082d1330000548090334aac004807af4c00ea0800151080015b0177d9005608008ef0428a480360801d7d006490807c,
  0x3a9ddc00082ff9b4003629c36000b40984080510cdd1e8008808004c1017ce8803cd5b91001ca05789c031c089214000e080055d0229788028080e3c5000138801e0806809002394801a08755f90000f8802a080bb4b0052e4801ea81498006c0800815002140803408016b50070f88020605458001c0800097021a2080542188680030080059900f738803c0bfee000f02cb680003c01aaa800b6356014025808003fd0066ec805e0281100066080025108bc2c800e08003295470a8807608000c7c8b85480960800df3792330803c080686b000e28806c0800949006360858a080d8ad002b3c800c08001b115b38c80460802a5f0033188002bb3994003c082e4e7000a548046100000d6c07e0801e08031c700267c8056046a480046080089f6e6ba4805a080202d037968800609a56c0014261c14005a084110004c08001373333a8803608004a30141e48092,
  0x8014b7055a00801608014330105b480120a45b00048081f11d00036080240d13b80018281e3800420800c7300d70480020802185105220801803b35000400806cc70030f080b6080867d010d7480b20816e710007e08006c2a624007e082d059000078805c1c46e003ee05b1c400fc4cece40036070560001e2448240024080018d01cc8c800e08392cb000400801212f7c400060812c7700079080a201e33400a808004a30d4624815a080392502e4588194082c0a700026080340a0938000e01f7e400580416c400308318640090081b43300044480500dcebc00220801f9d104f8880782a0ac8006818a238002a1e39d40028080006b8c1e4c805408c0845000054801403800c00160800f25002aa880440805fc5000c208084080398b005938801808082f90017d8801c2dbf7000260800bf5002774803003fd1c0004080349d000aa48030,
  0x263cb00042080063d86bbac8024080015b06025c801802d124006c08102fd00118c807ed27f4000ae1b755c004c0a764c00062c004000ae28c3440042300000380b3a0801206225c0026085ed003a20800dab0806ec8016dadd80001a080a93100109480340800b2328044c80cc080076d13a3dc801822839c00a208002bd04c06881b008008cb1aedb880c801b1b800a80805cdd000ed8806c0800e3501e440800c2674d800300809bcf004388809a0800bb90f5f7c80060505380056080019125ba94800464785c00180803ebf002a548030083e93300003c817601fef8046808ba98006c08001b1022ab080700801afb01d310801408300e50002788154b53c80006008001cd0174c08014080030500824880180cad48001608030cb00426c810a08addf70000c881e41a51a0004e2801340038259d8c001e0801f750dd0f880067f166c0006,
  0x2140400600803491001cb4800a080007f02197880501a82f80394049620037e08000171e01148014080049387b8948024080873500262c801c082dff10000548050cc9b3c003008000c55131b48016081d6f300063080621e48940040b95c5c00082502ac00761ac07000320800d03007a44801c09eb49d00000c802c07bbcc00601379ec00281792d400540802a1305bc8c80320801e1716db008030080143301e0a0801808059d101001080960800eb139590c801277c8a0003003d0400052080dff100032480660801529003330805610000178e18f4800a64a9100044081d12b0004e8806ad65da4001a01e50002f80800287009c90811608017410262ac84d20894c0003208000532ad1e480287540ec0030dde974008a115818000e080047f009e248052080007108004430200890036187ac4000c0800ed50092f48020293cfc001c290f7c0026,
  0x80d96d0004e4801e0800e710014e080840801d890032c8803a0271bc000c0869d2d00003c8020080510d0003ec803402d144003008218030007d4800c08001b714f0f4800e080008b49cd50806401bbb8005684a18c001c0800199024384803c08033a30006fc801208002410c29e8806e054ac4001c08054e9005874805a02e8c00018056b500042019eb404700800abd005eb48268049a34002a080112d00736881ce08031210012e4803808186b30014b4803a074718007a02068400120801a1700937080100801f390017d0804e0672fc002646967800280852cd900016880187127880044457fa000120431fc0012183f98001602745c00801b388c0072080735b0066b8801008edc1d000018800e0cbce4002a08081bb0001d881720800dd500237c80d8149d6c000e1d1a48001802aea8002a080267b06d8bc803c080079f01a11c8048,
  0x6e55400360800851026a50809470d3e8020a08023a700eae48056080128f3a019881120801fe1097b3c815c077c7c00860800ec3006b608006080062b044f84803c0806193000a648028080010f16821c80a20800c2f001488806209b88400540fff740004093a39500000c800e080017f01613880160800ac101119c80da08001f715846883b2080003b080006d5c17a501aa080010d41ef20805609833c003a080092b002e8081040845c0b000088805a0866a9700004c800c080044300d5d4800427b04c008c26b924008853b77c01ec0805123000cb480028924e0001008000470f9d80807a04c65400280a4e74002a080016701bee8804408024fb00bf208016080f0cb0011048036080123101111880480800d3f12a908806c0c9ba0004808015650019508044053f08002a755f6c01b608019970015c8819608352430002ac837a08018a700582880ea02710400841a570c011a08111730000e8807e,
  0x19f84800120800737002d9c812609e5c804b60800779104a8480ea08001150800241042fd9002a08026cb04c494814a08001b708003df0165f100b0080042d01e7d08048083264700086080241fe818000a08000831566e4802009bf3a900001480660801ef7000a48801c08000114536c080c8080027708002f5005c31004608002c50373d480020318a000060800e270022f4805208004cf05b9508068080788300d1e0801208711d900002c80de2f26c000180800ac10058d080640361f8007201b5dc00f808028ed0078dc8030083a71d00031c800a0807b55007b0081b0088fe0032a0801a1706c5ac80022e6f1800962095940024080024b016dfc80180801df90010848012080008b08001df15bf81001822127000421b81f400660d2e000028033030001e080010d012ce481c408001f7061ccc809408016690081cc803e63c2f80024080096b0028008040b0e3800068080ef4500079080de094bff1000014806408b942b00003c8008,
  0x8000531e6758800c080011909d8a081b6080067f2fcce4802e08895af00004880b4461190001e080282101b744807408b90c0090039b3c00300801a5100098c806a5965680018169bd8002025422800180836545000278804608002b30bd96c80d802be2401260815c1f0003908032080925700187c806a08000d3321ee884a008010af000f08805a25f93c002402b4cc001e0806ef3000b60801808007d30056b0800a0863a9100015c805c08359b900008c808e09d9053000018801208062dd00030c800c167e74009c5e73ac005a0c4920001a0800f595ee004801c080491903693c80ba0804c21012b4080180a65f000200800269008ff08042141d24006c036fbc00a208005fb2fbd90815610e9f400b208019a90023a0800e0bb2ccd000004803c0803341005854807608065ff01f320801a086e977000184804201b8d8009408000592c9040800c08005810040c88014051c80004c,
  0x8069df0009a0807e080028300698c803c080bed900017c80220805213025308803208018c7009c8c804208004e1195c8081ae163a6401d6080059590aee880dc064140000208098b100ee7c8058080285b00c3b48098023774002a1feb08007234d32c000c799a3c02f21741c8006e053bf4004608000970266408036082220b00006c8048080059f0036248084080152901a22c808c0800b290124548052080e16100408080080800a81004090801619929c0036094aa99000018801a14f87c001c059bd4021e3bbed000400800a1f0135f0805408b4f2b00001880920592ac00f42120c40024081794b000c0c806637af28000e08004810530bc8054286a0c00540b73ac03dc080052900ecf4802c0800dc936de8c804ca6bef4005a0800d010088e0806c0801ead0db3d8816a0800c5f003d7c80be08a108700007880120800985001a1c8024160b54002c0810d5300022c801e,
  0x8019790cae6881240800773008130821003cff000303b96d001ce0842d9d00003c832a080036d07dbe080200801b6b007ca08028041bb0000808017ff0017c0801e310ccc0048a02c2c00280816d75000c248020056aac005e0cdc68001a6d2cf400060b94380052186084000808260c900044c8016080085f2936b8805008021f500662883300809d310019a88024080092500b6c0804008000711824c0803635e32c02f014d9d4001c445be4000225a36800780800af33229e8804c080100f003cf0805008044530018b082dc0b3d7fb0000088028024378000208003ad0cdae480040800713025d1c802a08008e106d218802a0800139069edc802a08101bf001b00803c609138007e081002d0039e4805a56bd2801ec0809f6d0003008056997e0400a009e54400320813e1f000b50802a12cc940016080170f0163b08080080e1bb000370804032907000c8,
  0xa942e4025607b90001a00800e87014d40802a0805e45008f848016320c40003008099310005a0803c7d449800180817d4700010880422e1d3c002a08041350004e08012702024000c0800a1f00270c80020f0d60001c080048100931880080801a690ec6f8803a080045d03386480380806c7300ded4801009c5f400b608005ab1327b880a00499c8002a0806f40036099828000e04a2dc005205b72800e0733498009c080554f000890816e0809b3500017c80c020df0404b6080c96b0004b8805401e94000e8100000bb1b0d08030dd8b90002a08005ab0063fc8018080156503a4dc803c0800af3001c14801a236e60001e08006a1015fec80dc081040900246c807e8432d0001801efc000680801feb00c2908078080083f020c00807ea7854c002215a740002008006bb0836808022397b9c003c09fb96100000c80380803577004c7c801e,
  0x1b7ecc005c09a6f404000806ee90004448002377c6000700831b310000c0800808fec39000050829408002ab2be328813629bd64000c0801f5100b31c801a08001c917ff30809008006a10bc0b08034080031d0078a880ea3be82400380801d8903eb548090080006508000a7028815008e0800107090678800208006bb8a3b148028116754002a01c1a000121060ec00480809c2b000cfc801e136a1000960800fef0036e4809e0af16bb00000883c00939e9100003883780802b33022768800a2548740008080040901d834801008003df008694803007e864009808693eb00004c80c40800125080017f0a4d6d00865d87b0009c0807ef70003e8800c01daa00034025de80006039e04000c0e6694001206cb10006c04e018003e18671c0054081b3d90005bc8072dcbd70000a08001b10e2e0c801e08691cf0000c0805c08001e708001eb0c80c9004604095c004e0eb3e003da,
  0x8336a9000080801c0802bcd005cb8800c1ab8300026045104008ac92ed002f808003fb0800685004ce1000e08054b30004dc802e081df80030179ec800860802173012acc808208000e3033df88048235c98007402a080000a082257300102c800256b538001e080178d005ddc80785144d4001e0e780000060802fe7001de4800a08013270017a08036080008b080028101a8d5401e328f38005a05f274003e080240501014883060c724401b4021c0c001a272ae0000c081f59b000818801e0800c0b007564802e0803275002af080d22ccb2c00920801253043a68807e082c1950000dc8030080733d0001fc8010080035b01d8ec807e080a37b0002d08036080ecc90036fc819808014b1104d3c818212f290001021d17000084e346000960becb61000004801c0808a41000b04804e0800e2718be20801815ba90003003e2b000503a54d00070080328d001230805a,
  0x80f56b006438800e118cfc004002520c000cc4d4cc0090080a97f00039c8054098064000208075b90104088058269bf800321da764000a26b8c000121527b40080020834000c08026ad01d4ac8030080092f0041d480665b812800a2533134000a080009d0723008014044848006c0800cbb00aa0080b20802b8d04845c8006080e56d000b1082402915d000b46569b806560f98b40048080097720d6ec801c6fb7540044081208300260c8028080006702d38480140b458c0004080069d307f74801223fd18000201ba9c0094cf584400780aac41300000c803e08042430108d08004080016f08002e702f9e900380da6f8001e080f409000f74806008008f901444c800a08078dd0161e88002aa573c00b4212554000a0806df7003b2880140becc0041201be4c01a006a66c00346a0b9c00063389580074,
  0x842ea10000cc801e080076d2ef530801408001f7d17ef8801608009f7028374805a3670f8000608102400120801afb000e28804201c8b4005435d2dc001e43845001a408057a9013cf88302040da400060800fad0020188190049c98008c080158f239ae080c6076694007008037010127d480801b3d4c01320800af3002d70805419e0c8001204eb9c0034537aa4002484f54c0042080215f041e508006b1f6fc00780add5400e60606f800a802c2d800f678a70c000a0802a2f05eb18803202dbfc002e0800a575bbbe8801802bfc8002408009fd069b408086080cd9700037c802434c5c40004086396d0000e48006358158003c080008305dde080680d41100022026acc041c080038f00611c80ae03f568034e0800c5b0041b48028080103f5ba7fc80362f6760001e083f9c70000848018080b6ed00126c8006,
  0x800577080062b0046d1004608000bf080032b03893500262c2888002a08000a302591c80420800313080037100ac410040052ec0007a1100ec00400800dff0147cc80480800ae502100c81940805689007a9c83fa08269a100012080083d58b000405260b0001e061d7c00264132a801140808fb9008560800464ce4800061fe9b40090124014008c61028c01e60801247006758814e080011b014db480020b32e80024081c3610012208034c27a08004208002ab12e7cc8032410930000a085d24500014480060801025002d3080b40a5978007410982001020803e810061f480b403485c02f4087c49f0000948022096a080054031320002a01d544001e080045500ae30802c080389901cce8800c08017f300ad20801c08042d301c8a8803ec39a24001e1ac39000349b6b6801dc3b13b0001068edd0001a03fdcc01c20805bfd0057f88016,
  0x8312e90001e0800c0829c29000a68805a711a8c003c08013f901c434809808062090006c480300bc5dfb000004803408020ff003ccc80d20bb2c0010a0817c63001c8481a809a3c0500000c8018029f640084080f30500254480320800dbd01d9c083e81713300062282604002e0bad5000620809881009884802eb0b7d0019e56ab7c00380802bf30b97ac803c080cab50044e480240801f3902cad480a8242ac4001020a84c0036080096b787638800c093ab0000608008a5100824801e0800e2f207d08801808003e5032d18806e0801a2d00fea48046080408700075080080811a910002e080660802773001094801803742c076c029904003801ba24004e04138000123fdf04007c045f5400d2d9614000720800a6f01f5b480360878be300003080206822b000600801b4101fdb0800a08003a1009e34800803ccc4002a080062313e8188034084995b0001508050,
  0x80109300273080a2d54aac0116084dc0003408003fd0800503003fd900900801e2f009558810409719dd000010800408000d33cf4f88012196824001406325400a20800cf7006ae880061a17e40040080187f0011348026793c400018080010f2843b0802e080637d001554802c0b1004001067dcac001e080489b008e808020080014b22cdc0801e08ed88d00002c803a0f40b0003c03b71800a82119c8001a02203c01a402a2fc032e08007456b71b0846a080018d080028302aa65008e0800c6101b3008012099339900000c801a0a7c74f000008809c878890004603573c003c080065501ded480181cb1a4007408021f100b89c802a0801ad700470080160801bf703837c8024080f8c9000294801e0800199080044300b131000c289ae80030d13c880050a8504800b4080023b03a43080480828a1d0001c08048080040702dd1080100dc7d000183aa9a0005008410f90004408010,
  0x8028310079b8816208098bf00d33c811e08178af00052880360287c40012a38ac8000c220e600090080f835004500801e08019b101493480021115c000180cce90009a0810f69000e34802a080023b16f2d880e4081b0b9000240807a05c77401f8080366b0029ec80dc02859c008c0817275000c34806ab348b800440238d0000a6d5aa4002a0b164800443b4dc000221a0a0c000c03eb7400900e9bd400181000071125004802a3786c0001a081178b002e7c821a0806a9101c21882840213b000a6080e09500267c800e08004eb012d28822203148c005e6fd78800120800287537a14805a0803f7904a0108048603000001205c10c002003de9400060745f0021c0806e9f0011d8800608341270006ec80100a286400c0180001146b12c8026080107b02e220803c08cd37b000028803c03601004f60812f770003fc802a,
  0xa576b8001208001670278bc8012084d90f0003d080d8d71da0001008001010a14008002050ffc0006080092b0099508004081d33b0005b88024148e6000180801c4500849080140800161073238801c1392f000666c5fc4007a0801639180d10800a0800e2f0956048072095598002a41240400bc5af40c01ea08039bb0004f8803205eb7c00160801d7100f70880360802a2509c45c80260805b0f00059080d20ddb84032808002e300ae9c8230081544f00049c8130063d2c001a0801d3f0a2e18801617abac00300d0fd40012ac7688005024fc5800420800761169934803c08804d900007c81b63181f001cc662778003c08007798ca840800808000b30800185035cf1003001e13000160db7a400300801d75006354801a1fb410007e517ebc009a082c20001808010bb001c50803e096244001e06e8e8013e12ae34011a,
  0x8064c70199e0801808008ad08d390804e02ea7c002a080092500c780802a080b98d0002f480740802c9300a21c804e0800f0d4decd88066080018508002bd0560a5014201fea800080519c8000a080033b43e0cc80c208007bb060a10824c0801c5516826883a80258f800cc04e170001c198e58002c08001856a17e0805a47ea5c003a6baa9800660801349067a1c806c213d5c0078080031308004070097ed00120800ed5007440800c089b23900001880ba080089f010bcc80181433c40066130cc800300800b1500544880021dd89c003c3976f4003a0812d91000288800c08003b3007ef08032038e94009a332988003c080082102c7c08054032da8001a080014b010894800a080d26100099080e6132b140066080103f0015b8808408018eb00a8d0808203b55c00a808030b90035ac80200800d0f08dfc4880408035e703791c80044baa4c0024098b1eb00000c80ae08000fb0149e88068,
  0x805957001184802a03ba8800180801145276928803c03d520000a05609400500807d090018dc81720802ce1000a6881d4979260023a02595c0186080014b1eebe08032a09c9c006a1f747800142354c000ac080003d0421f8806c8167b000680800b290a64c08006082d9a90002a4802405801c00360800ffb03b300801804e9b00030194bf00076082207b000174803202722000dc01e4f8000208000a7129ae4801c080f30b001c44801e065550007a08000c7080011547bdb500048b45740018149b44015e0805c33000ab8811408012c1003da0804010000c5057de080320759ac00a006762c00d2b5e0d800f6c01c740044080711500023c83942c0e8c001a0800935a10c088006c37b3400041f33a40096087468003008001d32bc788805c087d219000110805808002b3080052f00da41004e080625300029480d4083e29f00004c802e,
  0x564c400ea566188001e081cb250002cc80961c8f80010646e36c003033c57c02661e701800880802abb00f6d8818c08089110070e0800e0800239080044501885500ae08021a10019d880661c4da4001e08000e3080010f01166100a808046b10026b080e808015670a8180816206e5ec00cc0803b1b0006fc802605d098001805f978001c080008308000f101d611002a15e724004e0801ead00be80801a139904003cc072340036084c495000358800a775b540050839d940066a4c7f800ba04fb14026e0809d27001b7882e2429dd4005c044d4c00280c981c001a0aa5537000008801008013870015788056028c6c005209dab8016e080050b32ce8c80680801cc90021a48006080197921f1d080100804c670003f080501a7470000602c9fc0018c24e9c00043b2a1c0020028744005a06bd28002a080033d8fcf0c8024,
  0x800dfd11a318804815e838001e02cf94003608044f9002ac0805c0804e5300629880945d672000a4081c3800ca0314f40018080856d009144802c0805d05005df4834602c79005d20815a99001c34801c08000df08004d50110c5001a5459e00012020b04004c08002f50089f48054232344000c07b474004a1db6d00054080051704ea78801043318800b008000f1017288805eaa3c1c0020080049d009a4c80660807af5000b608034080010f08002ef09511900240801da70195f080480800ffd00216080b00ae04000d60809cc1003114801a2083a00054081e13700009881840805551011df0831e0d96ec02dc080146b0093e4800eba3b200042080074b09c004804602de1000129a52c40002af43f8001e080033701e2bc80400c750c009603ae0000143c4328009608076550092fc8024081707700051480120802a970013c0802e08002875d7fbc8014,
  0x58c8d80002080adcb0004fc80c48dbbd4004ebd21c0000602d87c000e072c9800526c10ec002ac656a0005608374090001c4801eb93488003c0856f210002c080540801127001828858008002651623a880cc080061706fa808006080037301acac800e080357100068881a2080112d04184481ac08000b5107d7c800c093149100002c802e08005d100583880241ba5000072080065b01479c80b403be74001a78698000106734a0006c10fe180020083f233000118801e08008c3004844801814bf0c007208000e508001c9010fe9000a080078d039c6c802c080010f080087100dc55000614b78000344e81a802760801a51163b54824801c934001208084a9006e08803c1a1b00000c0549f8005403e140002a0801a8703139480165abac00002031a14011e0800f0b07d280803208009eb04eb24800c08006550c18ac801010d874003208392ff0005808004,
  0x8006fd038de480422d5cd0005408a61800421ca19c00a44ce574000a4ab428006053eff8001208007130b0b7482126cd3400136c4eccc0128192bcc0072080015b080016104af210156372c4c030c08505a3000104804002991c009015438c00380832ae50001fc801c98eb3c00304ce99c004e647d48003608003f115b2bc80020daa28001e072df4000ab512980018080103f025ab8802a67ef6c000c19e2ac0042081725b000228801a080360700b7bc801c24171c0078384ffc00d4cbe834032808047bf00261c8026080089f0020f8814234a28c0008083157300008c800c1280e4002e04b9300078556e6000cc1164480024080068500abc081103bbfa00096083017f0006048036509f780004027c00003c09599110000188024080025f0b0dc0806808005650055108004,
  0x18f360000c01ff38000e0800fe93165d480280801bd10e44a4801a0c129800060807e050003ac8034ab4944000608002930372188098080109d006bf8800408006df008550800e0800b99002444802e080b9b70006a8802c08011a50078e0803c871aa8002a026e6c000c082765300032c80600808f690012a48024080151102b30c801808052c301caa4800c1ee45c005a8eee7801305a52380042983514003e08000c702e4a8809c0802f4b011de081da47b12402d00828d050001e480420801bbf029668818c0800167ab8f9081f80e8ac0000408013eb284508801e0800c25006cb4800c08004c70bb02c8030080183b0339cc80120800061080012532ad2100c6080050300351c80249043d4003608273a900006080380a3870003a1b4b9c000808008dd00c10c800ab8d7d80050080acf90010b880340809caf0001b0804410000358cade880580800295366d08802a29690400141593340004,
  0x8074800240801d89007f8080e60806fbf00dffc8028080210d004524804a083e76b00007080188f0ea0004c648bb802c605a9f40148060114016e456f90008c1f94a80096085fdd700019c80641cffec005a08002a108006550056710020080010d080062b01a63100280800469051cc0804e08062210003cc80a243d4600216080092500569480080809c9d00172480660800a7f012718800609555690000148090a1e534000608002e301cca080f008013df019dc080540801525068878810c0813fed0003008332032654009a0383e8001408005952cef40813008005db0dab208006080107b00204c804408225d7000194801c08007c3048d148008085b79f000034800609c5d21000008800625aef40082c3dcc8008c4127b00004080b381009fa8801a080025f184ebc8016080529300094880420800d3f02262c8024080059f08007cf00429d01160808bd500439080604d2c700130081c43b00039087da046efc001e,
  0x800b2308a35480440e23ac005e08031d50742388020b33f98005a0804d330006c4801008005ab4d259c8098c66dfc0028a2e1cc000608000c11681088006080094900b66480242a554400c25c5010001008014bd00dc5081400a7d50008e0808c890024848672081f37300009080d45b5c68007808010210047f8800a39116400066566e8008002cc0800180808c3b00398880520b0bec003801fc3400ac08004550800503006205003c0800e5d0826ec8014081542b000cac808a08f49d5000028801208150a70005cc80100812d87000144800803f8fc0076578898000c08005515f2bf082ae08050fb0052cc828610dc8800500b94e80120080010d080011901b0b900520a61e3b00000c803008004450144e480140460cc001e01e1a0003a08010c9122d8480f2314ed800968e4dac000604f07000400806a8d0012908006080455300200480680573740016,
  0x80122902d3d080e808002330471008008080159b00bc9080480805c4d001160807c0494b8000c3ec01000304e8df0001a0802a6b0185a48004080038f643bcc800e083455b0000b88060a0b6c800280ab82800c0080008b0c8f2880080a1289900000880464ac214009808388a500006482e2086d88001e046504002808001010800119034855000c818f1c000c081bb5100008480aa04ea58004c0800257032e50803608049e1018da4808a08000435284b0806c0286080038892d98003a080526d024f6c807e08004551dd4f88074080009505879080400619b00002080ee7300044c80468714a0005408012d101d328800808145c900059880a808001f300a6b880ac0800c89003540829603c2d4031e04730801a208001df05eac4803e0844a4f0003c8801608077350032048024323afc0036a694580030080c3cb000828802608003e50145b4805808003550505748002080116f020ff88046,
  0x80010701abf8802a8623a400305c1264005c0df3e4004208079d9000278801608078350008348084080010d7258ec80bc082e1150003ac816c2e740c0032080150b0d9db080964ccbf40004022b0c0018080017b00b40c80ce0a19b3300001081600803df3006f90814c0314180340b96b68001e041094003804ea0c00b2080151f091ba880063a23e4009e101d80000a0802e57000aa4805a08013df0501d8802408c50b1000030806e1d828c005e05f718008c08195010001c081840812d0d000168801408016550039d080ee01a73c0270100037108a59480208c70c400040804faf00c8f4801a0801d87085da8803619402c00220800ae708401880140af880014201e2f400120800d3f00292882d8080010d08004d5026549007c0b2bf0006e0801369001274803c1efc4c00640800d81002c7c82ae08011d1003cc88160097758000840c1f8000c,
  0x4e64fc003408038e1000f54801201ae5000360800035c925a4805016813c000a04edb000326388fc00460801e2f00222080740800f530cbb88800a081034500083480d20cb700014401f4880384080046900f63080605f95b002ca08038cf00147c8008080844f0009dc804e080023903179080040815a55000108801408553ff0000408040081c73b0006c0810a354f1400120800e95018c98801e16092400c008c01f90000948058ddbc8c007808062d50005048026080018d7547208016080089b004bcc8014493c6c000c080059f0b0804804e08009ad01e248801c08001b171f16080140812811004268800c08039010022a0801c08003ad0ab1f8805c867850002a0ccbf61000004809c2f696c00ae080149f00330883f0080609d0279f880fa06537c0038447e6c01cc0814ce7000594804208006cd050748800e08362d50001fc804c33cd1400320801f0d003df0801808011630018a080ac,
  0x8003a108cba480362cd96000620802e7900079c802e08018432412c0805608137e7000394806410bc6c002608007e102d10083fa3de47401ca08064850018c8819212f4e40082080230b014cd0801808001f36c5460801ac1cf3c001c08001d31cd9c4803c08093d700f2ac800e023560002ada437c007e08059e30016d0803a08023b104547480c0080061f00dd0480120db07800ce03a834006008001af00a49c801c0815f97000c24803608007cf136038800c9d70a000420f099c001808009f5001b84805616544000542652080010080007f027c18804e4f2f3c000e08000c508001b10d0cc10156a4794c0076080076d0042d88134aa8fc005bc0ba348001806dd28003c08024af000ba08048080035b1bc750808c080147100a19881083c9f2800880807a5700c8b88006119bbc002008017f30009d480280800c070b882480660d107000080803ebd018ee08012,
  0xfa5b8004808034c902eec8803015387801e408b0e130000c083a80801c19144f9084c4055fa800c0081ae310002f8800cbca650003a0800a6316a5448008080260b0054148006080055d04e8c0801002a120000e08005270a74ec80101a7bc4004a01b9d000120801b5500c3ac800a0804fcf00c528800208008e900c5ec801c1c7c040024020e44001496de7c002806a9a4001e080385f0037e08084080069d020f58807a0800a3900a18c80dc0210e4024e02d9d0005208034630156cc807208037750344e8810e080aec500363c82e41a3aa4002805052c0032034390000c08049ab023258800a3181d4000208002d7dcbc40805847f8b000a80802b31000cc0803809c5f0000a32ee54008c3ef2b4004e210148002a080098f01718c800662e9b8004e081f5010000948006038300001c0807b170003188024102780011a,
  0x8028d5001bc480304673ec06520fcfa8001804d118001a08032cb0069dc801293be70005e08021fb0034ec8048031fa400060f5028000c019f80008a26ed6400f808007f75bbc7c80100a9944000e0856d8b0001c0807c31aa4800140800a9f006160801609150c001a0af3c0005a0800e870524cc80542acbd400d088d79c004808006df002694801a37eb000054080fa3f00176880580601c8004203c1bc000208010c9001220831e08003b902d0bc802a08004690a2a3080c03de0d0001c180002f12cac882d008051250017e880e60827f5f000bcc80dc0806ae7005ab481f208001c9839a9080185aac200084047f5800380800709005f7880461d1ce4000e603f80001e43dc7400720804c990005208004319398001e080531d002fac801403a6dc004c080f9a30000e48018080d65d001c2c801408020ef003fa48006,
  0x9c3780074080410b0234d08010080b39b003030804e0806ac9008ab480203af33c0028038fc400140347d4003008003cb062114804c08118c7000e0480020834c930000a080220ac70d900000c804a080b7d3000188804204f79c009c07a7c40046080006508003a902814100a208008f904a2bc80780896e2d00005481ec080cea700053480f608ee180008051c8800180bb04800302d5b18005402b78000222f7c3c00680803b7101975c805a0801a4d0072b885740800b47439290800e08000ef080011b128d45001c0803e4102475c800e080039709e4e080220806e0300069c80380409f400221c6cc800600c1758001a080063d09d42c801e10000bf028a78805401d75000e408008270137c88016051e3400440c4ce4002e082e48f0004f8800c0389a0000c0815af1000648802a080020b4330d4802408a91290000b4809e08085870042b0807808060ad0005c0807c08023630006a881a6,
  0x80245f038dfc80240801ae30b541c807408004b101e58c801ed9307800dc080010f080033703b791006e08003131d46c4816c08113dd00489c809c08003b924723c80c605c1a8002c08012970615e0803a0885b230000b480a4029fbc0082108c60000808b975900007080760800f5b00a2e4806c082b7c5000a5c808c1182ac00340813bd10034bc80e608266890001408130c343e002840816ba10013788222c6cf9400180812be9003ae480fc086746b0001f4801608014751bc6c08026080082900724c80d0101874002a08004ff5d0c00803201fdec00a00dd87400120829ca1000af8801a20fc84002e080016108006df00aa29002c0800e5d007b10803c080223902ecd88040a0f06800360800a5708f6f4801208007c307f968805a444a44001e080003d08000f105e219002a080074564b864800c08006a105918480544e657c00060804043000a6880361d5584017c0ea43c01d8080092529e80c80b4080521b0045248282,
  0x7d9a64006008021350032fc802202a58800300281b8003001c6980054083372b0001208012080930b00551480b6020e3000c408007f74817e881920af6a40066023e9800300812b3f00025881c20800269006aa481b23134f0003608047cb001c9c8016080017f6a08d880260827b9900070480fc06f0f4000411e8b4003808002e3029c0c801601d730006e0b7a3c0048080e2ab0001dc8118080795d0029ac80180803fbf00444c803e0919d8006c08136130001d083ba0800aab00e0fc801008133d900033c803c3557c400fc081d44000c5a5e14006c0570e401520800ddb005b88825804ba580018080a2130001d88012080305508adf480726d115000820800e3523b794800608016000bc0b7fc800b80800233220578801a0531440024080ed5500091c80240802bcd00ccc48034162c84004461240c005208f4c510000608006,
  0x80010d01d88080020e03b4002a08046f900e7888018081656b0011d883720800b9b00896c84c60288a8004208010bb02892c805c088a155000064804608001014cbe40802a080026b0aa04c803ca198140066bc0c88003808008adc88fe88054080813b0004d08012084f3790000a4806408118ed00014480380e586400160223f8009008151e500154880261c024c00120800d85005b1880280800ac12f03288072080078d0363cc80180801f9d00098480500800de70b71dc805a08030670005c0802a0805d5b011e54812603806000280558f0019408075970049a8806a955af400500db49403302d8da400cc0268fc019808005cb008594806a02eb18004a14a74c00b203444000f86780d0007c21ff1800020800fa70792c4801c0800445011bec802a68b7b8002436f6000020379640002807eb70001a080378d0107ec80c40465cc0134,
  0x8002dd03658c80640800e7111f214804a08001a3016088800a080aa5d007c5c80c008002e3009d44802617da48002408002cf0054e0813208cd38d000014801608259ab0006f08062080222b01084c801c080142f04fd34804a0800445048400806c0800a6f0ed32880343435c0001a6d3e340028051744002402a89400ce2ec4a800520800f67013b5480120800de720fa30802a04a9f400240800133080017502138500144ab18400482ebd6401480804a7d00a4ac807808013ff003fcc80360302d0013e0800e9511f364813e047358041408006110158d080ce07b424001008006790551348042080238300087080028c786c0034148d3400500d7624005a8609f000241000011231478812c08027a7005c3080360696940018454ff4000c0f5b54006408001af0800241064bcd0036054f780024071ca0006808052ab02ed508072080029508005170075dd000a08001f307f188800c,
  0x849dd7000068802408020b900e6f080403a1cd000060801aff00f30c80360d3038006208052ff00169c8100080011b0709bc810a08001af00d820802e080037302f364800e0a543d7000008800a08008a500ed3c807208097a5006b1080aa0801e3d028cf483367c21d002dc398db80006080041900e65c803c01b9c4004c08020fb0124ec800608002690125708080080035b0f5a10800c080103d001bf8800c051b20005801d1f0000c0803c1f009f4880bc0801acf0ba5e0808e080bd410002c4803008030230679bc802c080035500ac0c800a0800e21063fa8801208003df02f3ac80840801d71000bc4801a02cdf800b85723b800600800827220998803005ba58001e08199ff000f9c803c08004273673d4800c08001bb57581480023b4a1800460800b031727348122557048006008204a1000248802e080e7cd0000fc809008003f1003b348024080059f017a6c823408072b3009954802c08001df46504482460929d8041a,
  0x45c140018080490d00b24c802e08015b5000b1080ce02b00c00a208007610027d0825815146000289cf93000020804d8100df6480400a0575700000c801a027c0800280800b2d50c028804e080058f012dd480565298800100080011b00d080800808013eb0062f0801cc21348004a089304300001c812c01a7bc0094783fb4005063d31c000a081ad1100039080240dd71800360800b1b9c2a9c81c408004cd0101d48096088f780028080031300a3f88120080042d05f4a8827c772c800056080035b01bac4801044631c00500f01f4001e1a9de8003608045d90078c4800408048ef001fd4804a0d8830002408410fb00014880461bbf4c007e0df800039c080332b06aa88800e0800b7b009e2c800657ad20011a0801a2d0cc31c8018077c3c00120800eed00b45880240222700036080fe9500250480780800371004a2c802e20182800b0,
  0x1b330002639f9a400460800ce30e23388084be6e900014417d48001e08007eb001e4c8010051594001e0d68f0001a1a438c0024093676b000014804059f45400b00808ec70100f480a808009890db54483180d05d400580494f40072045ea00002289ae40010082ece50005dc804a080a54300dd08830a07ce9c013403b18c002a089408001e08011d10124c480589b7774006803d37c0100080001d187b6c803608066f501b27080380801cc911abc08004167478004e0a79f3d00000c80320aea5800160800fd100b0dc8026462a4000780520900006081a47900059c803404a1b400660800be10f1230802a0800f430419f48038080152500466480fc09d2f4012a09d800012608010030058ec806c01e87c009e083097900046080281f9d70003018d050001e84ea6c007e028098033e,
  0x80035b1085ac80260800c310145408052082292d00075c800e092500008808002815d33f08026023704015006be9c00f608005fb03948880420800e3b001acc803c7cbdfc005e08008bf06a260801e08c8a6500002480360800071155358802008000a70844b881841000503003870800208000ef0dec74803a081437b000be8802a0801b3b05e43480020800d55006b60802e082e1ef00087c80380869e95000034804e63d808018408005930a2d508138082a755000240810205fa3c02d209e5280006bca1f4000a080020b1145e880060800c61007ca4805a79f84800f8080028d0e38a880b208002810a2f6c800808050030271ac806036b86400240804dc9015bbc800a24b41800180800f67002838803c080114700c75081ee086e7b900007480240507d4017808008690129e4802c080062f158c14801c06069c0084080922f0001d4802c0d88bc006a042f7801a08a0ae80210d605e800f4,
  0x8001c9054de4805a030a70003406f588009808006bb37893883820800043080023312cc55002ac6cc00001277b38c000c0804393001bfc810a08007eb03a57080480800c9d0024a0802e42594c00200800a7f3058548072080188515866081320800397d993c4822828aac400e8025584006008012df38868c803c02d4740036080099b205bd8803caa4300000e080035b00a4a4800c080015b0107fc800a0d900800442879300016081e8330000b48054080644f004f5c807e101ee0003e0800dff3792948154a31a3c00e40804dd700477c8044159b9c000a08133790008288066086771b00003c80aa080265300d6d8802809aa8800322cdea400460a49e8005408002cf01ef30803808485150003208048619d3000460801d4101463484ec3f048c005a0801159019878800cba9ba0008c404c68000a08176cb0000e4802c0821bd50007fc8054080004f08000fb3ee3e50034,
  0x80576100fc9c80500f2b4c01fe0803c11033f1081c608044ab018d748152d620e000300808a4f013480800c0800edb009538800a08008bf031b3c8054851d0c000e0801b3b001690800cc51ef8000a08cc94003608010690033a8803608024dd038b1480920814e73002228802e080081504ceb4807808027b9060e6480b60800d87001730821a08080bd0061bc803e27080002320f1314004a0801591040318814208000a3032334802608149d500114881308dcd080006178ac400ec08013c307863480100477fc003611e93800540804705027b40803e08008830ca3b480ac08021c70c855c80080800df30663648070080867500027c80aa087638002a42f70400580801319001df481500dfbfc02ca08b8c75000030827602903400020802c87064480800402cc28003c080032b055800800c585138003e0828fe70000d4802a0816987000538801e0807295003b84804e080062b0be540804e,
  0xdc4d200016610a94000c17169c008a023e380134aff42002d008011590c9c80807008005a757de6080122a0b94005c84be6c0048151c0400160808003004a288042080052f03062480120800fad00666080063ee23c000e236258005e18d2e40044080a23100071c801e0803091001748802a05d7cc00a806395c001c08070f9001dac801a1e9008000a080006b1ccb2480ea080158301fec0822816c29000480715e0000205aa940120083257500007c8058058b24009608007554d1fc080800801145002540800601fc1c005407adc4043c15326400ba08010f106b2208006080337f00450c8018060ccc0020a8931400be080084100796880200f0628004e08e8c9d000064802a0807b010076a8801e1100cc0006081b03700047080180d8e800042040fac0016081f183000a50800e0801b370008bc8004,
  0x800e7d1d4ef88016daabac001401c48c0016080033507015880082cc1c8002a080109300100c804c521cdc002c080135d05e7e48006080baf100732880161bc2dc0056af06f0000c0800c83002878800408057b5015f30801a76eb0c00549e3fd400b4080eb010035b481b60897465000020806408003a103d698803e2e064c009cb52bec00f40240240086080428900e3f0808408d4efd0000288052025164000823fe9c0004081893d00014480120805a95006228801a19bd0400223bbd1000bc087ff150000c884145e1d50000408fd7800c0082888b000618801408094c3000dc0803a0800f4704b864801808013450358bc801408001a3012544800a04abe00048065490002408004430cbfe8803e3f056c0078087f2ef0000ec8064a03b3c00e601d738003cc398b0040208034ff01157c802e095fbdb000030802408305470000788044,
  0x123af80008070be800fa0805209000ce480207fb2bc004c0800b291d8d4c80721b7a5800020e08fc001c05af6c004e221460003e0801ad7003f04804e080cfc5005ca880340812d9d00336080924ec77c06d802a7c40048080232f00cfd4801008005d500a58480240514a40012084cd9300009080560864105000164805e9ba198006208001333a1fec805a04bf50002808000495a12c0802a2bde74002ac15258004408016eb0388d0800a145d4c0012080006b0226c88066080010d080098500f0fd00080801271072e0c803a20f53800cedcc38400d005d50401d6c6d7e000240811eed001268803604163c00ee30e49000180800a9f030360804208df54008a10000251fc4e88348080052f002fe8815055f218004a083861b0000d4802a08001bb01243080160303e4001a42335000f60800dab046b14806409e4b4001a,
  0x2b9a800460800b93001374805c08051070034548406080056502d5888014080080f03f1f080060821b5d000dcc806602eb08000408068e10080d0802c0811aa10007b8800608049d300881c80580801cb700471c8048148b0c007e0800c9503129080621aa0ac000c024694006608021b5000e188058080b9e700769880f0080010f04e1388086080026b029b64806a62b4e800e0045a180004080274d0b0430805008074b1002c3080280800d2100228080481d817000180adc40001e0335c400080802cb7000cec80b201c6b0006c08000df024d0880060802f2900141c80560bab800112080071351644480c20814111000e988090b1c508023a02e9840288080016f0800209012765003c084ef05000104802208093550023e8801eafddb4006008005e700326480126acf08002a08009ad0173f481220800d01051a40804808005d50b02d08058233e80001e080296500b694805a08000ad255b70800c,
  0x80045d2477288062baf6d401f8a3f45401f605c9e800da17542c006cc4a28400a803e84c019214da4802620f846c00365fbff80038080037301781880525b80b4002405f544001802060400ba157488002c08006df002b4080a0083f367000300800808000e9169270801c080a98b003df880aa04ee140106a930f8002c0800a491943008078082227d00017082ce197604001e08006ad0320b8805608083a7000d048028080156b03b3ac8024085b0eb00006c800e06e6480016080160f037adc80120803e41011e0880142f2ee000160809e170024cc806802f4d4001c08b5b4000808f1f97000014800a0800761005f2880a4080042d25dec0803c081395100050880eeb30ebc00b402cf6401aa418d1001aa01b1bc000e07d840002419baa80028075858000808038530007d88058080020903e2388050,
  0x4d95d0003c05e37800249b14100012080489700824c800604fbe001a8080051711d630803e0914ffb00002c8018024c74001e080063d00894880480806e15000ed8800cd7d44000940800f17002e68820c080006b6c2300836c032ac800160afb3c00307ff6d4002ca0bafc000408393e3000084802c0563a40012080119b016e40805808007eda61bb0800e0802db304a53c8064080020901497c800216dc680010082b8ad000168805c08000a306c95080300801051002d5080280ccf600026080101f11c5e481b008c8ac00d208736870000508012080033501673c800a0807dd5001038809c028da0006c16171801a408007cf00eac080c63c05dc003c08199630002948054081cd9300071480720808ee7000210805008000a701d8f0802e080a37b0018cc80a408053ef01682c800a08045ef00b358804a18ab340048080cef50006bc80420800115080050902ef91001e027c040046,
  0x8001851f5ffc81ca085db7d0000508046364b24002c08000d308b4bc8004b893ec004208003472d20a08012080152b016ee4802a152fb800360814c75000c54803837fb8c00ba0816e5b000b18806609787c02e01324d400c008000b308008ef01b60d415caa460c000c080a4930015cc803e080009d261580804608004fd0e244c8080c03d0c001608057ef00286880d45af9e000540804ab100bfd88114090430009c080022303e918803603a7e4005e93a5f0004212045c004a08139c9000328800c0820d01000dc080be0801f1b0cda6482820802b97001440835a083c7390001a48018192324004a190df800100807853001bd8807444944000ae0a90fc00580801e2500768c804e0800a6720f5f88026d462f40028080664101761c8114080002908000652d5ea50096045d380026080015108004d502cf3d004e0800c5f00a640801c0800e3b07fed880e60232dc007c0801ebb026d6c801a,
  0x80010f0a5e04800e080adff0089f0800c0800f254823c88024080079d0db650807802bde001a408004b100d958827a08001a508001af0558e5008c08011fb0034c48010c331ec000270e118000c0a1e37b000010803c2c3108001e10170400100651e40020080667300077c800a60859800c0237678001205c46c00c81ad34c00486a5f5c00105cb05c008c08011690085fc84a4080387d004ef4804008008e10bdd8c80420800f31002520801e08000c508002ab0f8d0d007e0800a850207a8802608c0ceb00001c801e0800905009d60815c856cb80228260a0800840833c010004708004080397d007ae8802a01b6fc000e8d9098003a021024000c082b51300018c8012650418000c08020470ca7d0801e86340c004208002650149108018080392f0008a0805485ec18001e080366b02b89c8048067f5c0086087adbf00002080cc027a780252083bf7d0002b480a0,
  0xc9d2ec000a08000a303e4d8817a08098090001a480a408042cb041444801c0249fc03143a512404780550a400140803ee100077c801031c89c000808057890012dc804602a438003e080098500224c800c0820717000e44809c1d7104002408004690048ec80a6237648001808004c757db488012038544007408005d1a154fc803c03562c0018080003d080004f1bdea5002e0804e37000df8806e0801f49002504802e1809f0004208001010488dc822e08001a300c0f083ae74a41400500810d810055dc802a14b5a00058bf53b0001838fdc0028808008330029d08002047ec40006080019108003d702756100300800c078b60408034080018508001d30651a9000e08013f3117a348022080008b08000c104c219005a086a45300006c80020800c250422c080120a3954000a3099d800020804bdf01951480640560f400f808001f300d724802a2e3da8000c08030df006a60800608083d70003748064,
  0x3b238044a04d2ec022a58169001de0802ccf0005348006545ef8003e0812aff0000dc802a0a310f10000088016067eb4001e08003b30042f0801e03ee8c001e18e418008603a6cc003c0badd4f000004809a0800595b358c080207a660000242646e8001c080003b0800097048d81006e050b840024080062b00bdac81d40849a8700004c82403bce340022082ad21000090806c0374880036112554003008010e73577ec804e08003e501ec308018080010d01188080542adc68000606557401a0081213f0000dc80cc080307905ad1c802e03cf78007808001fd04ea988014089a8000dc08027370c703880143010600046084469b000474801e0802911001d88800c10e54000060d467c002a0800449d42ce080860802d1f0137448028080e8af006c248012c78d2000260805fbd005d5c808e08001e701792880480800373080055d005c89006e057f140030,
  0x80161b01060080240800233080055d00c6e9000a080295d043ddc8008100f3c000aaa0e8000de53a1ec0026b76fb8000408005810a0e90800c63a8d80018043f980002081fd3b00008c80121d210000be0807d1d0003b480240dd2ec0030096063700000c802a088a2d5000108812c52fa7000443e0108006608091670067c480a607f170002caf694800cc08082c7002ae086400832def00006080180800ae73ab57080665b45bc000802abe40012079130006422f7b8002a2f8ca40062080aa8d0018b080a208008a5003014801c08005b3014b2c80aa10fcc000280e21d0003c05d138001809ef8801440800971005940802c080097728cb8880340315000074080015b00b518802a08193ff00070c802e1509a80014080039706e84080100800a6308d420800ea575c4005a185930000c080026b4102a8805e08038d700174c8012,
  0x8234e30000b4800249b8600016080065b0026c4804407d5f400121aa7e8005e01f5840006080006d32f280805001a360001608016e100d2e4801a24f580000c08016bd008f98800c08000b304ceb0801008006f7113bb08072102bac009c0818b4d00126c800e02cc7800300801c4f16d9d8802a1e389c002407712c0004081695b00033c809e01bd28031601f3740590045a840042022d08000c0805dd30011508048aaffc0000608103e5000244800a0800c0b56e6e08020186620005a08152ef0004948016080146f001b00804408007cd34bba8801c0802273014dc08018080087100a770800e082a8d10000ac800428188c002a08026050a75c8806c15c9c0001e0802c09022ecc803e08003ad39b34880602400b8001c186d5001260800277006384809802078c006cdd34c40372080044305717880f608004eb0505dc81842599a40272,
  0x29ef5c001e02dba00002065b1c0258080021d020044833c08020e700f1b481bc081e2bd000454803a0800d0f002148829c08008bd002ed080c408394fd0000a8804208055630058d4803e604238000ada289c003020b6ec0014080c83900835480220800c61097c088024080247f005460801e02f1fc0030080ea850015b480a4c901c4000608103f90015d0802401a1280046070914009e0800a8104a3e080060800f590f5074801e080233500e1088016080ae8f0093e4800c0abb94700000c80240800611008484802a080055731bca8800c01e120004e080002908000d31fac350062057a400022a9adcc001e08023b100a7408012080177b0022ec804e804480003208039a7001894808808000c192df8480187154dc001e08003fb00a1a080361e1d940024080bc8300294c80068dd020006c095b915000018800602325c000e0801de1014ea08064080023300b5c8838c034300056e,
  0x42984007801bc54007808259e700044480122fdf90008008008ad00a37080040827a87000be8802c080074b01acb0802a08001c102db54809408007c9089fdc80b40807c19007b6c803802912c0006037c30001e0fc29c0028080143300102c805408000d30412a48074080002f0b95b480542d01ac002e0676b000149c84e800121326f4003c052da400182ecb140034080629f01f23c80800daabc055c01c74c029005738c002a0806c91002498804e080031300e164800a08038570044e880200808609010e38808408009d901f0308054080004f08000d3057ce90004055a40005a0801ead1478ac806608000a308000e90b06410018727e3000060800c5b24708c805a08017d5000ed0801826d4e0001a08117ef0015ec800608011c500a96080280805f5d0199b0800c0a2618003085a4a80068056668004c080504502eef0803ead9efc003a3b6dc00012,
  0x80058106d1dc8020095622100001c800a4aa840000208060f5000aac809a107208001e08007452f757c800c08006f164797c809808003e50338a4803c15c4fc008ec0dfb0007e08040b70017348012088351b00009080980b82e000ae080f2db00014c80be08000350d0578801a25079c00460e46d800120806e7501511484ac08013d902f1a480220807f610002b883ba080023903addc800808016cf08e15c802271ce80003608002a506bf7c801408003a9004124802a080727f007c88801210ec0400424e865000180801b9d01354080040800137024078804803463800800800c730045588028080abbb000a9880120806a7b000a148098116684003008669e3000244801c028efc00180cd89c0026037af000048fee480060080008908002d7043789000c080dc61000630804408007cf0c8348802a2fe9840100021144000c0a6f2c06060800199523b30801a48eccc00c4,
  0x817880001c02a468003c01ac70002c080035b006118806c08002572ee2608088080443b03fa50802a0800347da19fc803e40a140003c02e858005a0800b29001fdc80de0814d55002b588018ad0ff8003408001af6bb5c08012501c54005a085bab900028881d0083a3ff0003b8817e08033ad0021e482060842d4b000040811832f7f0002a75576c002c08033d3000d4c80160808249000348802a08003d70095f480260b8088000408020110479d08018080092f001b6080902d234000ba0800b9301b27c811008178f1000ab48096080056501e500805805553000060802beb00291c8026034e08006408000b57aa1b080aa9a401400240806371000dc4804264a8d0002e084d5cf00003c805a15ea00008a12db0c040a0814b19002a98803a08000e5085d048048080138b01125c8074063064000c23f834000a081824d001a40801e027204004a1ffa30002e,
  0x80712101b648801e023334002c0800b2300fa24807c53b8fc009c3800003a64e54c014080007198737c800408005d501080c8078080042d28ec24804208000590510c0804a0800e87009034867685e3c0015e08007ed05799480280803491001e2480080552bc0004059bec007e0800b9b9b96a0800e06685c00180801d7b0063d4806a0800ffb00a680808c08daa800246ac2a0003606de7c003c13378c00e401b5a40058080013700d32c801e0806283000bb8801e07d334001e084d2210000f08012020cdc000e2fe1f00034036408001819f9f8002a0811ca7003084803c0fd8cc00020efc980024084022900026080a008019810026a080cc08002a505bed88278032b5801b41c1790044c039008010ec5d58c00120b55e800288d94c80002080d7210046dc803a07569000061b258c004a08000ad0800529028c710018,
  0x8024d9008f64803608021f5002ce880480800815228ee880e008007f703b0c8801e080238f01c5ec800a08c8c9f000048801e84bc4c01220801087006da88024080e5250029508024d1931800280800ad9069e88802a1bb25c00140b4254004e027ce0003a02be24000214ffc8004608000ef9822cc800c4f5054003013d63400ae080022d0406388042080091d043d64803c0a51a40048080c46100018c809e09d940029408f337100002880ee08300e500008482e8080064d00caec813e080010100f0f0805c08004b10646288058036588000e080085300269c802e08004a300a5f0809808159ad0006a08060047ce00034080598001ea61634001202fa1800320800c25002a5c800a0802755000f6080500800577006d40806409dba8d00001880a4080085d0199f0802a0820c7100016c8058080103d01c104801a9e9888003627169c0030177fdc002a08a2d630000588058,
  0x806f1f00524480d4aa07ac01a2115bc002960541f4001208028d500091080160802f4d000e34802a8e023000080801e0700aba0811a080cb5900016c802208007610b3a48803e14a6f4008e1bc09000f8752ba001f8080193315a3708004080030500ff488014080434f0023c0807c46e978000622368c001e965b80003c080f791000318801a080043f003bd4800a08000b37da840803cc09ca8002c0836037000350802808008e9394f20805408005ad003288801208001b7013434803208002cf010e5081fe0826ee7000f8c851605e6580046080022304ee648006264c30001e432d2c003808019cf00266c8046080010f08001af012c19001408002ab008990806023c3f00012dc697c0016080221b00834080024dc92c00162b32300006080049d0070bc802ca82a940094065dfc004e01d26800ae0803b9b0005348152085c8d90002688606080254b0292dc807c,
  0x80031d1092fc801408009892187148028a6a574000208000ad080033b014b1908ce031314000e0283f0006009d5e3d000010800a080007116707c803608001b709327080020803b9f000dac80580800277080099b005bbd0122080f4c3003058800407b6f0002a14f1fc001808d424b00005480486dbb7c002a084224b0000d8800892bc8800cc0a2c80003008002e71b3860807e087a975000164802465d3d400640804c4b007a3480120ed69001dc0b06acd00000884e6080041b05ab3c806408029110005ac802a081ee35000090809e0faa2400c00818247000664809a080ed5b0061e08096080006508000e30377dd002c082136b00010c80100804fa900a56c800cc4836c00da2a66700066081068b0049fc801c080044307d9dc802a08008dd00e538801e080029508004eb00981d00080c25b6d000004804811a274001c0932f40014080fec0016080a83b0013b0801408005c9150ba8800a08002ef006144809886eba4010c,
  0x64737c0044086d6c7000064803c08000b308000bf437ca5015c6de2ec00880524340030080046900348c80a206e148000e08c6c9d000034800608001b700b5f0806c0804d51007e88803a01a5a4004437514c00660813265001e50808e098e5550000248002165bf0002208002a5016f74800c0800d8b6aae8c80782a042c001e07555800120800a93009a448006080ceb7003828808a08001a503d17c87c442e564017e08033a300dc20800621c4a4004a08004090326c0801223bc84004e080305b000800802e08654fb00006c802c0a9f6c001e0802bf9000f708088080048b01020080123a7dcc0062027d58003c17d5e0001606f06c00483a7664000648db180098030878001e0801a7d003794802862a36c0024046df4001e03efb8000e08018ad0009ac8024021844008202aa50005c382c7800360800617020d2c8004,
  0x67fac001608000e3867c78801a0bd80c0034063f9c002083ec64003402412c007202c8200246082425d00030c808403bdfc01ec081be530001d48036080080501405880500803ba5002588800c2985b0001e12eecc00782db84c00120800859001d80800608642f10000d4812008128e100385c8048080acf9000d1c810835f3740082080001708000652efa71001e1c821c000e088048001c0800a21004b00806c1cb2e800ba080023b03f5c480b00f5c4400120801ba70c8ad080820806d0d001d1c801e0b265000060803e2901277480680cc59fd000004805a080018d030b2080ac080013903c168809e08165ef0002d4802842c21c004a5040e802c808012b302c50883f29e0284000409348f700000c80ba08001610c0bb8801a0801795001f04801e08009f500822880220801a1106bed4800807c10c002808001af00ae6c801a0395f000b8034740001e,
  0x2de66400900800469089ba4806201ae7000300e3ad0002a788ac4002808019790063cc803e09d1a8500001080042f5ab800383470f8006a080025f0ba1bc80540819a4700078c804208004d500fac8807a0808243001d84803c34d75c041a0865b8040cad7e40000297497400520806f4d00028880300802b270153d8802008017e104a378805208037f1005c64801814f52c0036090dd3d0000188032122bac001203d4f000340eb2d8008a0f317400ea080d7ad001ce0800e363cd4005a080028300b7d08006081e31300055480820561000038080004f6c7e10817e499ca4006206cbb0011808008a527b82080a80886131000030803208ed2d100001c8034090454900003c802c0837b0100029c803c132fac001808008db0019cc816e080111500c89880b266a76402e2080550701c980800849b6b0000c080b37d0002a88058080c595000408807a,
  0x8077c500b8a8802a086f467000044801e080bbf7000268810c0814d410003008020080a939000340800a080493d0028a4801a0721780036080558500722c809a0800d8b00754880064f8da4001a1936d8004e02229400160803f3703bb50800c0841dad000558800c08003f1004c20806e08006d300580488460800fb52254788058081cd41000e888008080048101edb880060722b4005809092890000248002419578004e01c244002e080015d054cc0801e08009d90074c4805c0801c0901106c801c0800a8114856c802a08016390099c0814a080149f0866dc802a08039a10033d8801206230400c00801271000ccc801e08010390045188008046988003a08018710b65ec8020080727100076c808208021e505dcf08372080e3630001ec803808008bd00e1ac81f60ee11001100818d31000110811a026dac00b80399b4014c0800871c82d3c803c0800133028294802a3baf08000c02c270000408002b3005688802a,
  0x80254f0b601c806c01f5fc00f00800e4b011784806ed1fcf8012c08012370040708016081692d0008ac803e08072d9002c78800c0662f00004086933d000048801808019151f41a886f20800139813904800c0cf07c004c103b5400481f2624002003514400103bebe4001437d05400101ea6ec0006080107b03354080443d9e2800f00b2e34b00000880600802be700b69880221424c400480801613020c4c800e080076d013688804c0800607091d708008c07180002408006a310a528806a08000c701557c812c071a84009e039f700052080003d080041b0fcc25002a078b5800bc0800a490164e0807008033c1001380810404dab804fc08001a501a280801e030abc0072080044f1ee5e081ac70a4b8001804d8480012081008d000134803c06830c003081d6ac0016158070004e080074f080082700300d001e0800053080018d0ce839000e080cce50070c4808a,
  0x816efd0016c0803a08595cd00008480020803bb706c6288060080010f080025701fdd9001c021330000e08000bf134c0c801c080359b003714800e0807ef7007fa0805808009d902c4f0804216f05c007e0800295799950808617b37c00060800e75006598805e0867cf70001d4802015fa7c00b4080280d0405c4801e0801f9d0084f8806408286b10002d0803603af7400120800dc71227608020080152b24e860802213370400244fc0bc001406c244004008002570af49480060d7b20003c080038f1cdc2880d208045af00156c827e0897ff1000038818c7f1290023a0800ce500d2c480d805b90402581fd19400dc1d70b4001a2f8af0000c08004a3008f08805a08001a3052b14801e0803f9101f4388010085764f0000488036080d7cb006bdc800c0800a57103adc801e08b51c90000188006080016f07d85c80480800c83002754800c6ad6f400120800683ca9a10801e08090c10004a480500800d0101fc6c810c,
  0x449e500006080958f00111c80621d39c0009a5f46e400440c8b54003a0800d2d02e9b0807e0af764006e05c038004c08002e70050a0800c5d9318000c0801a8702637081f8080022d8593808228b4b4f002460804603000c3c819813fd1c022e50107800380807d450004e880120809f6d003d4c801eaa5d080006080446f00050c8016080018508002f5009511002c020458007e0847d61000064800c0801f1b04d614801e04ce980046042da40026081a597001db080163614f400080800959b23234802a33d00000060806cf5006604808202f550008c08001b1048b188072080239500f2cc800c080015104384c805a1004d8008209a0d4d00000c80ba0803e6302e5908138080855d004140810a08009e300a22c84e4080146b04419c806c08003a901ee34800601ff8000620801645008d94800c0853b6900002c803c08002f93e7a048006080009701bee082529f0cac001e,
  0x33a9f0009611167400040800065094d94806e7880e002041c31a800180805a4d007838802e13cf2c00720367c800906b5a8800b608025bd0051a48058294ef4004a0801ae30b57788012040f2400280800025075774801e081f37b00025880a83072d800240809bcb00b010808c08b5f8d000058804608009777dbc4480ec087620d00006480ca080340f02d6c080c80800c2f00719083ae0800269006a0c804c03f084006c025674003608010f3006288801e035c1c002a3520080014080010f8885c080600e0d800034080244d015f4880080876f8b00002880280808c3b004e48800c381de00020082acdf0001a0806052a4e0002808000d312381081862785bc01d012b19401f83f64c400a255e0b00040087b10001e0800d6903e5ec80120842d8b00027080080807aa5000280800c0cdda8003c080908b006850802a346c1c0046,
  0x805ebb00509c800663b290000423e4b8002a25df34002408000490d95e480b40800f071e3da4802620c24800c408029110008108092ac2c2c03ac084417700003c800c0938ca900000c802ad8ddb80044080357b0008008024099968002a01a824006c0800ad9056fe480821359a8002a0801b65003b4c80080241fc00840f2d6401ea08001b700c288804803a4b8005c66f100002204d49c01cea4d1200152080621d000fa4810808028d50088fc801e083b03f000070801008002570aa670804805028000361dd89402c408002230915fc80d81e0b1c000208000ef080064100ff29000c3ddb40001e080041908005570047b500481d5ff4006a080029517a2a0802a08077ad0014ac80140800f310a045c801c080130702e914808a0807169000df880680800d8b49c808813e0816c610005b4813e1f6ab002f20260040084048e1c001801e8f40002,
  0x80383300386c80542ec294035e08002c502db40821c1fdda80020080023300d6e8800c080004f02df708022080427d00147c802a080d9f10007f880546509d0009e080103d0b8a84802e08007d3021ac8802c08000b505b880804e0800bc30074a480ee4ffde800420d0884009e08070c70002788030366de8001808018130032d88054159d90026808019b50717c080ae080876b004cbc805a080ab4d001bf0802003e350003a080085f010dac806608170db001d1080620801763008a4c800c10e0640054652ce4022c0ebf14002c080042d006ba482c408d85c003008001b72ff47c8018093ca4004cc6a6ec001e01bb7000320803bd100f9ec80580993240002080b25b0022d880660800fa119fed480120832f11000578800c08015371af570801c08000d301e618801e16a10c00120e5de80054080092348a11081105606b001020800ce300130c81000862e4f0000cc8158,
  0x8000c74817a08030080262904ed80805c0a39a8001c0808f3f003510802a080244301babc80360b32b000087ba1c0003a08015370bf3c480200be16c00460800a49010980802ac381cc001a3a068800a213ab0c00ca080a12f000ea08060081a64b000d2080120801459157e24814a08002e3254c888140080ca93000218806a080013d0a97c4848c3b976c01147d0d54011404b6cc000c08004c707d22c803e594a88001805dc880016080bcab0003fc8032080042d1d9a98806c091157b00004080422d0af400240800fd30033f4805e08000df69e688801496619000100800c6111a7b080625d137c003408020ef04c2fc800e9680a8008808080ff00d9088014080169f1c313080280805cdd01b120801408010f12f7d588012080690d017be48088dde34400440807fc3000a2480420806bff002db8803608006c515cecc8150080010d102064815607c10000340813d81001ed8807a,
  0x3b11f8001a0812fc10009ec802809360c001e6ec9b8001e080016f413bec80181abf14003001fca4002408002c500dbcc814408009a903bc64853007457c017a08125cb000148804296ee6c006a2817c00036b6c07c00720800cf7004590802a02673c006c080046300651c801e080008908003cb0520c9002008030df0164188012078524000408003c705a354804802960400300a157ef00000c80380850411000044800a4401a8003c080135d00def080d4815df800120800acf0021048072080007108000c1056f01026a05a67c0108080c7630015dc83a256340801c80ac508006410000076ac980806c080120d000e5880240800edb00c2a08030081740100030080060874215000024800c051edc00ae08113db00018080240416b800300800709004188801a47a4cc0076087fe83000048801408024b5006370801c116d180008029c0800160806371007a1c801e,
  0x80094d0039f080564a88c4001678a2a8006283929c002202fbb0000c0826a9b0000d8800e02b60c00063b923000280301200056080fe5f001694801e0800a6100cd7880948c8470000c0800175016e18800220341c00f00201bc002a0800955a40c80800a08000430f05ac8024080a7570007bc800e0800bc300171880ea0801bc500300480600fbe9c004610b8580044070e20004e4fce14001e5d1a380046074d24000e080079f008f6080240525f8001e20d49c0018c7777401f008008a504374c807a0875731000188805a0842319000074852e0841ecd0005a880ea08014b1001dcc80e40801e9500364c80160811fed00138080320842fad0000d4804608001610d6b3080263e8d0c00c60808c5d000308807008000df0398288008d4ce58002e0800d2100231c80180800049985d7c803c1cd5d40014239e3c003404aed40036,
  0x802c59002acc8014095e940046074ac00006029b440018082113700024c80380800425013ed4801e0872080028080092b08c118800cbc5470006e03ccec000608098e3008248803c026a500040735210000608011634321bc8042026580001e08173d7000774802408013f30299dc805a100002b07cb78803606d3d400240d4094001208036bb015690800c35a228003c8878e000f20801367064d448394093c28b00000c83fe080026b00b4c8800c024940002e08014b7001164809603cdc800240318f0005a0fbcdc00380749b4005a08009e300426880580804337003ca880a205ed94000e54edc8002809110d3000018808603ea8c000a069eb8000e08197590003c480584cd13c003e0800a1f0ce5308016080152902256c83c60705a80050092202100002880363621ec015a0825d6f00007884321daf3c0012,
  0x85cd1d000100803608b3b330000348070080006702325c802476578c00486e5d640060084a4af00036c80ea02533805a813305800180ebb9800880802d1f00bce8800203d64c00120804be30076708072077f0c003c28b454004e0f29780048080071f437708804205db9c000a0802add02c1f0801e080788b001be4802c0800c251ab3c480120ac620100000880b403cfb000062dcb74002e0800061080018d09c649002c1e01f00042302a4400400b0e74000e027a3000780832a6100038080700803e41002ca0801a080017f00c29c80046a8fb4001e2e2b280008084ed99000088804c0800611004080800208093b3008f5c800a0802077083ec88012b841b40066080085d007f0880d2080080f00f654800e080007108000830694b90096087abab00004c834e08000a72891f081620e1d9c028e0a4aa5d00001081aa0803a4b00e9a480222749c800060800823003ec4803c,
  0x8017f300756c8372080023b006f6082bac76a8c00a8091ebc00e8080038b6d1334800c081ce19001aac80504c60b40006080058f02d328805a01c0240066149b28005e08016bd0013bc804a325c78000aa14444005c0800c0b080c8c80180ba1840004080576d0005f481040800bc308a96480040800fd3036864804808004fd054d5c80621a1b90001e02852c0052331d7000065bb9cc000808005d502f714805e01b708001e0801ca3001e9c80660d0ad0020c081c4630011188090129d58003c080092b0621a080c008b76004680802753001e708046082678b00006c807a1690f000248dd5380028080402503d9c8803008005651177388056080ae4d000634801c0804ea100dd34802a05aae0003008001af0c2a0080080800853090b50800a08000a308000b50bafcd004804adb40038080c18b001274809c0807d39013724816c06b0ac00d802406c000e,
  0x82090f0000748012032f000036080766f000364809a685aa0006008002772f7960808008054f7000ee081b608035bd01bd64801826e7cc004c084a4590000b48026c4ca60002a0d4a44011808009a3028bcc819a080240b00098883f0330bd800220801d390263c480143bdcf4002403cd24002e4bbd78006c08001c10d82a08002395674000a02e7580042080131900abcc8008080749b00889c80103746ac00780807beb00b7e48006080927d0047b880360800b2d084564801e504570004a0817803000cec801605271000846e79d8003201a56c02f408024af012c74803404b30c003008077b90006b4802a0801fa500b40080904799a00014022d180022536bbc005c08f15f5000014801e080002b080016f091781001c08001a3010878803601e8dc0098080142f008fec801cc038dc001488d5e400640dc0d4001a038ad00106,
  0x6e7f3c00320830a2b0001d88082379284000c0800a8b0d1d9c80381029bc005203d1e800200fe8e800420a07f4d00001480042cc6640014080017b0422ec80060801ca306de98810271350c038a10553003e40db0380004080c7ff0001808024080036d08005cb005209001e08023c500dc1480c6082e96d000990801808058f1000540801e125ab40032080541300f4a0800a0a3b0c001a02f8b8000a264624004a0a38500024080e3110032a88028217e1800ae080b465007974800c0802bbd002a54801e080230b0009a880180828f610003a8808408089390004b081d00d9c90002408071ad00057880520809301005c7c800c09e061100000c803c324fe4001e080c31300238880b408002a104d5b0813a080e0530007ac841e08021dd0e61c0803c0a03f800d208008ef00786c80300800065080009d3447fd005402813400060801741049a7080620257fc003c080389900910c8018,
  0xf58f80018083d9090000d88048080040900a518803071dc18003e080469d0007ac8594085bee300002c80ac583c740012d88748001a08005a7042e5c809a073e00000c0800949697ab88050251558001817fff800debc5e940238328dac00aa0804f6d0032188004080d4dd0014d0800608021a10007d4801884f84c003c08001c103ebec800204de4800060800c9d00256c801cae591c00020800fd90023f0800431d9e80030039a380066083c58f0000e480b00ece64021621e650012631168c00403696540024080682d000414803216c68800ca080a4cb00021c848208000b5043ac0811e08010215536748032081f5b5000320804ec3ac7c001e0867880070080eaad0020588012115efc0018606a74002408009554dd41480c008004fd1750d480260800fe91b2900811808002f562fa30807a69ca9400280556a40048,
  0x80008308000976398050014080035995590c806c09f02c004608504b30001f8800602badc004208058df0241f88050b8b75800e40802527004ea0811808008330055b0800e01e134001c08ef44005008782dd0000dc80a80800481003a9480f408001f3992904818e08149590016a8809004c0e800d6038d54001e089055900012080380807027000790801204ff040034080094d003b34800608545e30000788090626c8800749b41f0025048ed300080080016700df7080be081aa8f00111c8062080732b01a2d0805e1d1b940026439888009026b0b8017a38c6cc00ba25dce0000a02391c0098042e3c00040f141c005001a294004c01cee4006805c7d4015c0d78c400e42a6c6401a20800b2d0158e8801e071c1c00060800de50048c0804a08043a5001184801608204e9000780802c0818a2b000358802408100f1000460801c,
  0x800737003878805a08001a301806480100d143c00061d4dc800382eab58003c034d50000c0800511005048801c0807e91000d2080300800409a632c0800613e2f400122713b000421efc9c002a24871800a205b6d400f8080009d41a794800ab0b17000780804ec1006180818808fd1000340801bd1001818810a080743f007954822e080174111c55881da08026f500f52c8172080006102ac00800cb7b688003c0802881007c5080240802ce90009d8803e9634c40070028f5c00e40809e8f0053948024080028d00c36c807e084fff30000c080380cbcf0004eb84bcc0028084a03500014480380802a83007c7c80943ceeec0026021e80001ca00ba800680808fc9000338806608033d3001b4c8094083bea900008480f008008296e4f0c8012080003d14a78080f0080050b01a9a0813a6fea94019808a9c33000044829203c8e8003c080309106a4a0801e,
  0x800a6702a3348070080134f0045fc806c2aa8fc00300808ac10007bc80500e810c001c0ca8240090794cf4002a080a943004548808602f7d4038a90bab80400191c8801be0f2164000608007bbdd11c0801c0800985859128803c08019ab00a3b080140800c890045f8800622f9040040080009508004450205ed0020080a075007c4c801e08152a1003160800a0800017080047f0a17fd0080236984001608001c9034260800802ed9000287e0b400056081fa870005548094b97dd4003c02663400121f9410002617afec000402f5ec002a08004eb7f9d288008080d1170002d8808a994f6c0118507c2400da0801c13001de082d0080002585720082a008004190afb408288081032b002090805212807c008450d95400080801a05000dac803a0827635000180801803c2700006080028100d68c800c0a9d94006c08007bb0020c4800c089c47900003c8002,
  0x80019963f4e0807208003d700606c803c08002b301a40c8042080023300eac08006082cc350004a4800e08a7a2f000068800408005db1c8ed08060080b28b00015080660801aad188bd4802a2579d00006090054003c0827b210002f4806007e6b4059c091309900001480764a356800f00800071080010106aae9002001b7d8001e2b9094004e0800d2b003e90801e0f4d2c00280834fc001a086a77b000170800608008ef00337c801e0809e2d001d388004035f400024080021d008fe8803e0801c2b004f6c805801fe3c009608097b7005fa0803008002dd06354080c8080521900a75080240800a211542b8804c080071f09dad081d60804393002044814e0800373137cb880242d4740020c08104cb000b7883d20c9c7bf00000480c408004ff019134800608007370083d0801a01e2e4008a210b08002a0801ef701fbbc804e2350d8000a08016150060b4800e0235a8000c08016450155b0801001a8b00002,
  0x80151f00186480101578b4004e080220f007b008026080022d011a1c800a0805cf9002ee080082ea330002abd8fbc001e0370000082043a1c00020803bd1000aa880240c85100024057ae800220229ec0036080580f005da88042080047f011fac80961a4df800500800107510f38802a080139f04252c803c080b38700026c80120800eb9002e88808408020ef0156d0801c0800977072738812c179be0000e101a34001c74d4d40014080013702452c801808001eb080024b03017d0054080007108004c706d92500ca0803b9f00052882663f16f400120844c93000038836613d96c00c6983870000a04b294001418b30c005a08000e5080020b022241003c38afb8001c0eba100024049938004e0803067016f148002080025103c598815a0bdb64003642d668001a04593400360842e17000098800a080021d3853d48194080443b00217c80340800025254acc8012,
  0x3175e0002a02025c0038080179b014f9c800a0804ffd001488802a085726900003c802c08010b1001f64800a08030e5004c98800e080046904b944800a080016105c088801a0800c5f02225c806c080038b235dbc80580800d21368e2c808c0895de500010480b8080017f21b8d4845c08001bbb846c480cc0202a400aa09f9279000010805a080b92f001f94804c080005907371c80023b6020001e2dc884001208051a301414080a81075100042036d84003692f380000c08ee6800f07392b8001207550c00b80800463003b3480380df4b4000c044354001c0800fe9105ffc800208000596e0d70801e0800f0b01a50480220801b2f00a2908024080022306d6c8800c0800fb332b4708008097cc0002a08838630000bc8010034ee40074080052f09c21480ae0800a130155a8825033be68023c049f3005b602757c006c6eddd4001408068710002fc800a0800a3107d310801a,
  0xb814001a001fa800058a29f30001abb32ec003c080051500496c804008175270000e480480800cb50cd50c80446afe5c00105485d4008c11135c002408228c700083c805431cc9404f2080438d000b808010080582d01482080140ad098002a024134001c0a33a4003c0800f4f52a88c805a08001cd01ab80808c5eaf38028e1bab2c01f0b98ee400540ef7b40018080033d8ebc54800e037cb8004c080033b23232080062fde34003619aa4800f208000490637f4800a01a310001809f6c000680809a130001f08004039d380020a9fc48002225284c0036453d380008084d1fb0000c8811204ad8401b803c19400300855481000034825e01d458016808003a11c2e4880040800943003c6082f608be0070000148004080096b0020c48074a04ccc001630d368001e0ab7ba300000c813e,
  0x4475400320802881019e2880780f8b28012c5785900004355518004e0803b89005f64801415688c0048080708d0069a48030080094904fc54800a08027b302382080141df5d800941eb6700096704d0c0018873edc003208004d50379f0804c03b928004a080994100cdcc80c09f4c040082080102502d7e080120802e9300ed8480260651d000dc81823803ea08044db00957c80502c86cc02ce080481900ba1881da0c1b6c002603deb8000608000bf0196248036080326f0016908030080151100d9d080164a070c0038491e04000a08002770239a0806e6cc6d4002406982400224bd3f8000e3cb1d4002408be10b000034805a0800aa9adf5a08064080031d57ecb8802a084ee1d0001a4806e0800955b76d588046080136720c1b480200766ac006c08075fb0009c48072232ca000c608003d70ced2c80e203ced00168,
  0x33884005a0804bbb034be08258297550000c1d808800100800b8d1e2f58808408037ab03ccf080320800d1f12fb6c801c0407f40018080b119000804804e087655300019880422d315c000c53d75c00da416a28001601dd6c0012080100f0029e8805ca101d0003c08092c50016a880a8081b7c10002388010a5268800540800107080022d0161a1002402be18012008025010167e883da11d184011a01f4f00220081b0d70001b0801e05276400060800a39044a48800840898800ac08017b329ec80800e082a2890002d4804c561bac002a7f72380030a453f80036081a5930012b48044027fa4002e08000c50c0438803633a67400261a0450004e080006b0434e48046087b29900013881281e05a800540804717000710806a08009fd01ad84815e4ee92002ec080c1ff006918820a08439a500009c802ca18624001e0807f150009a08082,
  0x191ac000c808022e51236b0802a93c31c0126506e90022608828190000fc81faa6dab00090125bf000062a1e1c007c0804d8d03ad4c800601b8a0000e08d0ec001c0741cc00120e8d28005408000a7102600807e080062f021264803e08000ef01a758802a02e7bc002e08003133f5fe8800c080016f0800305068041003c33b088000808293ef0000c880220807b55004d6480360807e4701843880240800bb90015c080e0084145900008082e801fe100282080135d1fab648454080042515b4e480484823340030084d78b00006c802a088dee70000c080383c0370000c084aebd000178803a08ce45b00003c8012a9bc600032085e699000074800a01a5f800203b52680018dca09800880808fef00025880784a1618001808008e97f9a28806809072801081233f800fa08005ab047c4c8002022a9000ea32555c01f801a80c030c,
  0x77bc401740801a110f8e6c80544cd3a4005a0800151018260802e10917c003c58866c003008774c100008480b02c2864002408012af005e9c813e0888ae90000b8801001a23800540813919000180805a12f8dc0006080432703c540801ecfb2ec00080d35440016023658007206dbe400360800d8b0d4568806c01b4e000fc3a2d680056080c2110005ec80ca0805f570134e880360800503081e1c82189ae034009409c9e4000e3b604800420d937c002e10bb58000e083fb0f000214802a01b008007009502801980800509007f0881401da9e8012408be3490000608182080061f02ac7c80d80802a65000a6c8036080c8cf000440800a08029c30010d480e601b5e000040817abf0001088044b46d100028080003d0d9800804808002330067b080120800053075c9c80086d7c44000c088b5e5000064801208000e909610080a0,
  0xce8e08002e080016f00c14482be0c5df00020080121f0016f081900802b9900459080300809b6300ef10811c0806e33019628800a0800c7300252c800608005ad002c88802c0837c5b0001c0800a01caf400740807b2b000c94800c8d19fc006608001fd12ffe080648ba32800380fa5c80022080040f29a06c80180800d211bd404807a42dc400072c8a274002408296b10008848052080015d2d723085a60874d1100005482c667da88002e5425bc00d80800acf0033cc804e0800fa10321f0800604092c00140800c9d0026cc80401d3424000e080b5ab002f20800c0803029013d3880462605a40042080146b00520880c208000ef39ffec8006080047f30c39880220a7fe1700000c80080801d89000ed480162905c800082a9e0800520301bc004edd80f800980801e8f0e6ab88030038cc800b408020ed0aca60803a0800469060b94814008064f1002d6482e20800c9500549881c2,
  0x4cb80005a47bbac003a38fd4800240800c950239d080080801327006200803c2a5338000602080400640800d13007f5c802c01a17c002a08d4ce9000038802207485c000c45090c0032080103f013ad8803a081c0370000fc8156022b78000c0800d810aa49080307e09f0004816dca0014008180d700176080a8085cfa70000508202080445900141c8276dd6d600012a2b15400ba08003010055f8801a0282ac004e0804b3b00056880de07666c011e01e00000d208008535fa0b4800e080c613000bc08012590314003008ec99900001480160e1810010a0876ba3000134801e080049d028040804863ee3000b24bf45c000c11f79c004412fb0c004008024670df5b480560f088001782770b000360800eed0a8aec80600800b15029094800e0f6bc8002a02515c00b44796cc024623ad00003c,
  0x9a938005622942c002a0348c80012967744008e080da7d003a98802608006d30031fc800a071838001808160090008588038081a7f5000368803408012c100eb50802a081dc1b00018c806c2803d4000801f12400460254e8000e1166fc003045356c005803e75400aa08004a9003d88817809862800088c32b8019808004b101f0b885f4080472300761080ba0817a7d001acc80040806c7d000864801e060e880018080223100ca68800c080008b08d810807a0e251c010c087db4900003c80080804be302de6c80040801f0f0007a48006080244100b460802c0e84d800060800b1b018454800a08a3b190000d88090260da8002608000b301f14480e80999fc000208d128010019b1f800b4080095903ed008098080050300d91085560800e75001fbc81fa01a0b00040c6f330001808606d9000180801e2fd36c0044080247905ca1c801e,
  0xb4adac001e083db250000788030080d2b300265880cc0812d00008081bd79000320802a1241cc004c081276d0001ec80140c5af4006608008dd126c40808a0584ec02400800223068aa482202ccc7c048808003e5016e6480344dd4ec002603101800604e8678005a0800137015adc8006145a78004008016f7075e588042277374006e0569c8001c080e0d7001110802008000c10151d080640c7e480030080b26d00bd18801a08d52ad00004480240800ce3001bbc8016080040f1f0b0080063bb56c003609289ef000018803c08018eb203070805a08001c9014b44800669aa10002c0807e410005988094080042db7c69080b4080036d08cf28808c0800241027bf080040a82580026073a24004c080187f0028ec80482514e4000e0800f31008dc880a60800fa301ba4481101312fc07cc05091c001a044380002e083f55d00021c80320db4c00034,
  0x80130d01dd3480b40800295d0ccf480400880a170000248012148728003008014590165188032084e8390001ac80160800d0101d268802627c10400060b3c300040038af0004832ece000500800071027880803a0800c95343434807478d94c00d0080045503180c800c080025101e15c8062167db8006c08115e700055080be6024e40026083ed5b000508800a2597dc01620800b2d00261080bc08091bb000398801c080048b09bb8080fc0800cb551ca988062a8382c001809de6400420818613000790819c45ba7805e40800db70a85b0801e08244630000f480428466d0001013a9700012a85fc4001a2e21b800120827af90000ac80300803bff04818480760468d8005a0a356c002a08014a10122a080e02485a0001231e71c004206f4a8000a2958840020082f5910001f4801c1a51f40018085ed9300018c803e74d2c0002e,
  0x83b74d000384802a4b5bf800240800071080007f208201000e05ec9c001c0930e4003e099df0002a080229d0102ec80041166f4004a08efc0001e0808e8d00515c80d0080163d00f3fc80023162a00078080cbd7001ff080420803419042db4828030c324000c02ad14005c0803347042494806008008332351d4801e08001850291e080ae0800209006ee4803a0379b0003e07704401fec47a3803b894c5d800920803edb001a2c801c0557040018080065301041c802667caf0001ed7727400400a66a400780a07dc0062082e32d00086080240dff58001e02302c002e081cc0001a08140f300010481c017f9f4005aab427800180801147000d088014ab008000164b8c4c0092581c900004080032b019368802c1f0250013002fa9005a608023d50c37ec800608075e501c3c880260809a8b0001c48024,
  0x1742fc00dc082f9ed00011480660801bc517d9f08012080024b006d44803c0c2bbc0002077dd0001c149c8800068cc04c004a0800241038b7880461c4afc000e56a530000a0453cc00800800907073b2c800a038478002608510c002409673c000a080009501f6e080061066d4000e7df3c8000450745000a4248248005208003f10adae48006297138004e0dc7ac00187b22ec001208043f90009d880120d590c000e658f480070080abaf00028880e008c8d800280804fff02d3788038080eab9001a3880be0b3094058208005d106a69883980a56ffd000008803a08030e50194dc8026080007f069118808a472024000c08024fb00d96c8004080064d072e7c802608004c101f5588048087038001008000e908001cf088609000c0800bb7346ad0803808006fb004fc0801008095050002a0801a1612b400162bf4400012,
  0x985b0300000c80140801b31001fb48010080017f1262f4802008153e50010c480880800095080015b0ea3850056080191b026e10800a0800337576b6480443bd8bc0064a1eaac003e085ac070001308040083d90005608006fd08ea8c802e08000f10dc8488036080d6c3000f0c806e0801c8b01cd20809008023b1040780807e0ab6040010080013d0168b4800c01f8e40032206be8001c082b6610002d0836608025bd0aaeec859a08003fd178110803c24ca080062027e54000a0800b11b92f20803008016d900b400804447f948002408037f700079080420804f91001e148058081b295000084800e4809a0001c287f58002c656150005408011a1220838807e080057703c43c80228f14f80108080233509091880080804c9301c4a8802a0807901011aac80a206b930004e0997ac0012080091d015b308094cd2c78001408033c1005360800659dc1c0046080043f07579884f44fde6003c6,
  0x8024d70dd460801208039ef00756c824e0800eb1000fa0800c08084f7011d38802420188000180b5bb0000a080b8c7004d04801e825300002608003978d8eac800a080121d04c86080b60803ec3002794849e081f7c9000b4882fe0803e33013d1c807208257230000a880060eaf24000c0823d37000084800808000a302847480543ecc8c001c1d472c0030071214006208097d9001ba0800c08000adcc530880bec6483c0030182f4c00484f464c0014da44cc001e082b28b0001b8808e05b47c001e0800cc7012ba080660800aed097f44801a01c16000cc0801145085358805a08006070c7ec4831c08001c1212334800222bec800640f41100006080107307da84800c07acc40002080a1c300062880a608329e300006c800ed21240069a0bcf7c004408500ab000104801e0800641006dd8801c0801223015f30803e0a138db000014801e08002b300e6c8801e02312c0004,
  0x800f25020fc4805c1e1a3c00421386e800220803dab00cbdc800e593948002808012fd00b9b8800e0803bcb000674801208007ed396f9880364b73ac003a05a018016a080071f002d0481200461440192080bb9d0006b08006080bd1700017c80580806bdb01e33c80022cc810003a0804ac300cd4480d20fac6800360b3fac0062043648001606d0bc04ac02d214001e2751e800823d431c004808005cf13c4dc80120803aa5001230800c0800125226a28801e0f2544001e2e7520001408000f10cf008800a37206c008a0839197000330809808007f7004420800ab6f5bc008440971c004205ae40000e02e22c0046396b580074080014b0255b08022080efc5004f44800847e654002874976c00aa08002572b90a880a8365978004201e07c006008004d575ef2c809008044bf04453c80240800d3f002cec808e,
  0x265380004a0638b4017208010bb04276880320802593000734803008001670c1cb480521a8c200012080210d0f7b8480aa0b3a88007c08066c5010050813408043a9000bc8803402442000380800649029b30803c08055e7001dd880c6c39b54008208e278021e06e7bc0246057020006001ab60002a08018e51270b4807608001eb12dce080481c6a10001802ee60003608166af0000fc80726b0a90003c0f7158002408000290b439080480326400078080028101b2108020080e4a900539080481f6c00005e08028bb0a9bfc805660537800580800dbd00136881221848c4002e08077d500103880067b10a4000e0800757009aa08070061bc0011008b433d000020828c01ea68031e805f44008cc1f8ec00480c4474f0000048072080006108000890334c100040802987000a6880300dfea80018088cc290000d880b4081d9f500024080c6,
  0x802f0502c098802e02682c00840a2b64003c080009704f62c8006080392f001ad0880608b234b000034800a08824810000308002080896301000c804c1b34ec0078080229d0115448050304454004e08dd00b00005880844e86800016080d2bf0006b480020805f3500089080901fe610000408007510054a88020080009d030c68801e05cffc002e08001670197d0807a080767300077c802a0801d1b05c6c88082117ce4002604e7580070080097701eb28802620aa84015a0a0e480006086955100009c80060201c0004a08004693ea394802208000e9058068806605e1dc004803e3f40002087f3d90000388030080065500d20880e4080034708566081ea0fddf4013a08006852d9058813008016c3003af880200807d03002a58800a38d4d4008c0800c11090f748030071eb4007c1903ec006001bf3c000e0801b41050608803a08007130022ec800895beac000a,
  0x25eb4007e08010690a6cf8802c192e600034080100f1fa5088080080416500bb78802e0aa189700000c800602c73000060800b2330eb5c804808020c300b664821c080046900354c81740c0ad4001a5fa0a0003a0621540020080062b08357c804e080acf90078b0803408044db001068802a6391bc0002026c90006c29346800760868afd00003c80a24aadc80024b5e0c00068841db0005a026e0c004e06d7e0004008018e5003ba080740800b9b312ec88112c39ce400da08007e10a072082fa064b9403ac0a1c31900000c80261174a80024080510701fd0080a008000353f3240801e080194901643480060800e7d0db168800e1385fc00540802ea3010bd4801635c4a800382c6a2800dc080003b0f6ea080c008015cd1b0ea0802620f60c00580808f71011214804808011d11d2914800e14a7e8003c080188f0010c08010027ba000a4,
  0x80138100db54801812720c0006080004308000a70674b9005a0a3dcfb00000c800c0800d4f00b34c8080127e440016080026984f3f0c08608000df047a5c80762774e8002401eed0002a9af7f400622269b800480800757012fe8800c025b50001c2bbee8008a080f4450001d4803808004c704f12c80e40ca699500000482740800dbd0260ac82100ec03403ae4c88580068080223100f9b88054090cc85000010800c0802d1d0198e8802204fa94000e0996b8002e2025b4002c08078a100b00c80700e8cec0002275140000a0800d3f580d34804866dc740032091fa8002e080153d0bed34806819982c012a0802ccf0a9bd880c6025cec000803a784004208016cf001028807e0d618c00c0080cdf1000bfc804c087864003e08020a100273880180815dbd0000b8805408001331b9e9080fc1ba648000c0800dd3002fe0829a0f6e74025c,
  0x8040610109ec807e0800425063d80802a5f61cc010e0823ced000e70802a8d3bc400060810f5b0002d08018b09e8001ac029b4801d86f3258006808202c10006e8802a08e198b0000648012c3af3000e8080112d03fde080900800d81166a40802c08013f9003bc88160080098901bcd880c0080023900bef882d63e2194001e080007103c0c0800e08000590800067b6760500100b8494000208005d5022d80804008077b9009f0080380881c73000050801e0801655030fac8090020e4c00220800115017f10800e080078b00352c802e082faa90000a8803808006d315ad78801c0800b29001b908042a131e400500ad93c00660800329009e20803008036b9034180816001a04000aa080082166cb8c820208077e10024d8808c0817300492080af2b00020c8012080038f0d6be8800c0800ffd002770806a0466a400668ad4700030080050b004470801808060cd0026408044080749b004bf8801c0800c95001e00804e,
  0x80a1ed00063c807a0bce580034087bf83000090805c080125f2f74b880c419749004c4073028019e0802fdd020024802409d184017a07a930000a173754001e01b5a0000e080184900790c8016150648004a080015b075064802208004b1a0eb40800c0800b2337d26880423a7424001203e880004880e8f0001278aefc002c08060c002e01b7c8002a1dca54001208020e30430e0806e080154100169c8040c5abf40006080f373001278804230737400d811f544005a080003b08001b7070e9100903b33d000241a79a8004a0e7bb401a808001d300b4fc8338c021ec0028a59e04004434c75400540803f41002e3480280802eb70005ac8008b3426c0024091488100002c80360f0200001c01c458003c0800503003b10803c01a9280018348dc8004a024f1c00183823fc0034,
  0x80759d00033880663478c4003a02ab580014080259d0068f084cc080092500dbd880960800133080013d0e4a5d005405acfc016ec19878010473f0a0005206662400062f56b000200a6a90001c03c01800a4073d50001208030bf05909c800a377aa80068080612d005cc8805403f8800016080115f01593c805c0881c9b00004c800c17db3c0004360bf4005a08014210012d88002116df4010824b0b40006055bb8008e08036f706fd2c803c080076d19740c815ecc90c800c465871000b008000c701811081bc01b938028673eec4001808190070000cc802c0d121c003408158c3002f4c80500820b4b00034c803c080006108000672647cd001e080128f001ac8806a0803067000a8c803c0801813000b04804e8ee3c000b402b48800324f0bbc002e08001c9146328802695ccb400240822a5300040480c00807b9b00977c801c,
  0x1aff20013e0809bcf00040480640800125080013d027bad004e08030e5000f00808a081d02f00131480a408689410000f4805208001bbd392008036080afd50003cc803608009e3004cc8821008001f701876883b4080300d018d2080360c0474001a0800347213b00800a0800067080011908fba5003e0800d2b07f3f0804e08000710a0b448070080088303bcf4800808074b901af74800c08049e5027b3c80362092a000880813b1f003cf0802c08007ed0626c8807c02ac00011c026b780046080052700e46c808c080981500536c803403bd9c0062080496300a7d8806a08005f30d92cc8032020ec0001e2832f4000a0872a27000030801ecf6ccc00f01657bc05340726b400020800e75002158802a79ecd4000608107690008488082081f277000474800815f76c003c08009c7002824802208ad03b00001880300800a57038298804e08006837ed914801aab912800600801fbb0cc358803608000490800061120d6d000407c0bc00fe,
  0x8085e1000560837e08001252515c4834e0801ff3000b08800c180dd00012026e34000c347f24003a7d4000001e2f364c00540802abb0720cc805a0201a80024089531d000060801808225fd000090800c08009852fce6880a808018a7009798802608311a100035c800a0800097028c088014080035b1bbc00801c4bdb48002a080042d0043bc802014533c01f2a33090002a03c8ec004c103bfc001a3f6b300006080238f03dd74804008033790014ac80606c74c4006e1fe7a80064080085105514085f0080102b008de08070175f80004e78cc24004a0806c2b007190803a08050ed032a8480b0080173300a5ec804c34961400180807a59005ebc806607da7800440b0f20000a08003f51c6cd480060203400006080dfab000294804401a8cc00100802597002fac801e04abb000421cfb9c002a0802e5b07ca2880304949b8011c,
  0x80360700bbf0805a08005d102432c804608017b3002190800201e11c00060800be901b800803a0805ea500c1748024bd231c00380800cc70079f4800408000a7086ff480320d64680024080017b131e6080360bcaec005410691c0018444c5c00ba0a26c800fc5bf450000a08028d900506480180822dcf00009c801e81de3000682406a000782d1df000fc2a8e880082080480b000d5c800e01f0d804a40804fff00a25082920800f3100155480300a8c6c008c0793840024080006b09d18c805a08001bb1b8308802208001a504f0d4806e08000a7042898801008029bf003f78801e3b124c005a0ae3d80018034d58002c08039a102678080280804c5701b930804e080017528d5d4804808014a114e6d48012036420002a0af434001a0852f690000388034020490007a08002e30074bc8102081f2290002f88022081a25d0006b48092053ed00198,
  0x994c210000188038080349103a40880780800dab0023c88030152378005a1f03840040ab650400a208038650025e0802c178fd800520203dc00d2a63ec00054080021d01ad18801e0828d3500036c800e08002f524844081085b9d3000283632a0000815d6f00054b48888001e09250c03d80801a2d0027dc80fc01acfc000a080022d03b3d0803645870c00082bb7dc007008004e1002fc4802409347f700003c800e091130003a3120b4001a0b2348011a086524b00008c8070080327b025584821e02fd58001808011a7012758800c5241d00028299be00036269ebc00300800bb7570054834e0800c95009438832a4a333400480801ee30246e4804a0802e0300718080280b7ff0001808003b3171c00800682860c00ce0803ed70030e8801e489f04001e95f420001c9be4b80024080033b00b1608008,
  0x801b41077b7482ba0777b8001c092280001e61b90c00060823ffb000198803808056d5004ad880040800dcd5ddec080a41a3558008e9315fc0138080642700033c8026082957b00046080ea0800e9b001aec808803d284009e08013ed02518080c0154a00039c08001a5008b2880cc08002870ae350804c24cb580030077478004408018490034308082080023b3453b4809603f480001e08008530039e4803009525c005a08066d1022710803220ffd400de0590b00016a2a524003003960c003c080594b001c5c805a06547800120814f5700011480540ce6f4001a8c5eb8000403ba900008053fc000be08009350512ac800c5da3740042080676f00049880060800b99007adc802605665002680803b5900d8008338081a69f0005b082c20a41e4001833a7dc000208001a3033da880600800f0705da48800a0310ec0036,
  0xb7e03400080600d40046080042506f120801e07161c00560800c6d002038805a080688700d8ec802a086c60500005080660803ea1029c2c80d8080f2ef0037348376084d3f3000198808c08010e70108708364bc5878007a080483d01ba0c801208112390038f080660801d63001a24804606c5280012080ba0d006084800c0946c8300000c801e57b940011408015cd00106880148725300030080052f0043708016bc3d2400363b5878000e0801aad071fb480de08caa00012ba37240066080138b1a531080fc02e0e8000a080030107cc14801207da00003211b5ac00480bf45c01ba080009d3c6c78811408184670000f0800e081b133001bc4803008068b1011ca480120801843005f50812a08000bf04df4c802c0800f4706e18c80ca080026b02127080e005c4d0008408012af007aa883ba33c9f400040632ac001a08038ff0077a8801008011470640c880542835300012,
  0x800e752b4620807c03826801140800a6182e240800808322730000d0808402064803900809a1b003e7881f008f18370000188002376b1c00220f22e00152029564000c96fcd400e2080011908001b7012de1004a0e8d0c00060816949002e4080340801a4d069108800c571440000e080e135000a54801606f108005a08d8d0d00003c80140817551001bbc80165377b000440865627000028801c02b53000900800a9f003810805008103e500329080340800dd5272f28800e080033d01c22c8048020d8c005a080121d29a388800c080169f00115081d87cb2a0006e082c825000194802e08002a1008868801208009a9195b6480200c93c400e408009e3039fd4820a0bf248035e2f133c007e0800c5f00903080d215ad7c000e01d27000100800257080039702fd31009c09af08008c0800d2d095200802808039ef036b70800e080063d00d1e48004080b069000f84804208002f5007c088006,
  0x818451000128807caad8700308084a5990001a080d23341b4004608001c128c890804e080002908001750f20dd003c22eabc0030491394001e08000710b34c0800e043a140072045ac000040803dab034ab88008080291106aa6880462cf31c000e748e80007205654c004205ed68004ed65284001c1340ac0026089072500003880180802a13000e7884b60e089c0126909df0003a97613400301e741c000ca6f55400720803d030393c0802408117130009d8807201f9bc0018a0e4bc00b00827043000f9480d00800a97010e6c80560ac708007c0255c00062302cbc01da0a8e5db0000088042080005329ece4800c0bc6bc00105a91bc003208061870004488046081a96b0001bc806e08c1f1f00004080460800d2d00276c804808066e300cd8c802a01d85000420545640066080023b082c808030080089b4ce7208020,
  0xdf200003e081341d003b0c80948cb3ec01ee0800665013b808576080134f09ebb4806a086e1eb0000c0801805d810001208001cf0800515010cd500d2051978004e039834000608442000080801d09001b10804201f7e4004c08003f1018d2c803008019cf093d2c80020f69d00004080138b245a78807a24395c00123d6970008e08006410893dc8054080014b010a4c803215bcc8007e0808d410003d480460801b7f12f840826a05187c00320aaea80010a4f77800320511fc010808003cb103f54800a0800e8f278ca0867208072fd0185ac8036080163309225080780751e000500801d2302c300800a08005110180b48020094e5d700001c801008006231f46f480080800bf5010024801095c6c4001a032168000a01c5fc003e2224d8000c05af800018081005d00239080160802653000834808c08016a9145b2c80360882aa70000208010044e80002c,
  0x92bec001a080159b0107a880f4382ef0004a1a9f4400ee0800089b53ce0806201c2f40036052bd00024080fbc30001488060080074500af588042080158f000dac803012d9fc000a080045500d710802408072b3002778801246119c000c08111a3000774801e53349000aa08098cf00538c801c4fb15c00320821d0f00008080be080013708003a905bd6500d4080010f0800151014f8502200802629034d04834808671f900009c83180b895c000e080139f04f0408010080055700906080480851edb000030805608120df003a7c80060805b4b01f958805808000e5060eb88038427b6800180b19380048692de80010c28e1800020800757ada6bc80c60800fd90017488028080015d782f58810e08008cb0a0b54800e080b755000740806a08003fb04151480300803055001cec801403feb4002e08002810800527005ec9002c090590d00001080deb705fc00040800cb500177c805a0810337001878808608018f5002b048016,
  0x2084000d653234400bc19760c002808004a3044304808a0800649008e988060d6c5a80006080a00d00099c80900d54a4000e080024b0070f0802e0801dd700ee14809005adec007a0801a4d001040801e04414c000408006f1015b0480320ad9217000008801e08188750013048064034ee4009c4c33440080ce56cc0034080289f006dec83c2081381d000670840e2c063c0064080001d0a2bac802c080990d0052b480943f8484003c080036d0306b4802608164ad0016a880341414200006080163d00942c802a0801025002580800e0a601c003c046b74007804ba5400220801ee30a321880360800ed50211448012080178d09e598800e080166f00211c807803682c009c07450400762dbe68001817542800020c7d0c001e025d6800dc04d130006c2ff4a800c808007d30093b8866a3aea8c004208032170033908012,
  0x9649401080803cdd00046484ec01ce14002808002bd2ef854802a080c59b007008801e080015b06212480480806f1700320480300d938c002c0af8a400300802add01cc54805ab500a00052025af400a8211f8c003e0816dc50002f0807c2d1968004208022e100153c802c08020e30022dc8174080004f08000f109ebc5001c08020c3008b8c803e0800bb904a7408070087536b00006080060e250c000c080026b025b0c800c0800b47001c8c80440814cfb00242c8040039e1c00363789f000cc25c398017a080121f001a7c80c208004cf132ce0801c0818569000b88803008039a10245b8807a332a7c01ec0446bc022c080010112375c80cc083b52d00006c801e5eb270005a15e82c002c0800679350ef48034080f03500021c805408006d31ca7cc8030046584005618b2d80052080e16d001284804a23d65000220a499400021fc86800d205440c0102,
  0x80047f360a8c8092080254b005b1880040811fdd000b108024080087151bc88800c08068c5011af08008082fa31000a00802a110f140066433e20007e080041b082924807208021dd001f00801c205398028a15ef5401cc35552401be0859ad10000e08136164b8c000e067738001c08015111cff2080de0811299000c24800208000df01576080b208b53c006208006fb10d1c880161330d4004e0ff870004a0d1b34000a0517f8001a33598c0046114798013a08065a100519482c20801ab90584d081f49cad38004e0260e4001008002570091ec80186fa224001408004eb15fe7480cc080bb6d0097ac8046080317f097c5080d8048900001408029f3057b0880400678a80002084b6c10000ac80220815997000d50809227a21c01301e7dc4001a08002e7014a08804c08063050111c080442272d8000a12ae54000e0a358800a2,
  0x800067080032b03ae3100300893a3d00003080600801ce10185d0810808001bb00b58081a42adf380056082285b000134810221c0f800ba102154008e2ca678002c08031f700062080040835cd50000d88024098f70007427d418002a05b89400460800259081078819a767dc4013208000710702d081ea8b013400860bdc50002e0a6683900000c801801c65c001a0803dcf0007f0802e8ae2a4005626fa9800be5b61340090155d840194084dfcf00007c8172080da09001aa081500800043080006b0774010062d9442c002806cb34001a080c6f1000ce8800691c45c0004080157f00d4ac8068205114006c0d20640022080a5610002b88062083444b0000ec813e08113cf0007a881020815bef0001c4832208023950e81708152080025100790c801601ad60004e9e4f0c0014080b1070094cc80a6084b1990000908030ce5890001206cffc0018,
  0x2c0234001e0f62f8001ebe46ec0006080001da6dcc0802408aa580028080136d010cf880080800f590074d880a208012b90015c480dc0a69ec022a028138028208019ed0c5d6481980800329006e5480340800a21372594800c15c8c400020801709145f70801004d2b0003c0ad86800c22544bc0010080046918d0bc803204a83000227b7134004e08002e304f7d08042080a21300a494807808056ad01c9d4800c89090400b40800f2500c9cc8002080003b1d4358800a0818e1d00117c80c603031800200801181004a18809698512c0010080187102417480ba82c4e8001408000ad080019101f57100d2082bb4d000254807c0800dc70d635c813a0a8a4000581ef870007a1a26fc001208018eb153f88807c08105a1002e80812008005d1af4940811a0801297000f6c81f4080151100558480d80a046e500001480b4080152b2f344c80f43de39c00860801997000b988034,
  0x157c7400620801c73007af8800a0e5a4c000e0805999000da880640800a851720b08030080048108553080060521f400060810999002718809208003011806dc80a003ff0c003c0809f950017ac800808087b30005cc800a06fbb800a4080224b0c0f50801635b80c00500800c83002a7c8004052d4c0018bf54c4003002853c006e080841300929081f68051f400f001aed4004808015bb0020ac807223277000cc08016d327b59882f415051000d8080098f05f700826a38655c00081418740030085014700022c8028080247d08c82c800e160570004c0801a69000d38800236a6dc00120804c21006b9080180cdde0002a09ff5c006a16b4f800080800dd500360880640801229015660805c08000a708000c70a9e9900540801e2f007900807201db1c00240804d6b000484800a08088610048c080860c1d7400429941f001a801d520000e,
  0x80586f00b35080280b3d00001e08055a90026f480180800e7131ad0c80123e11b00044059048000a080150b031b54800e3cd628006a21a734002c080163300662c81d80800f31022d0483740800e2176e5b4806a080007f0e9820805408006a3028db8803e0808c8f002a448108080013902b33c8004a2cedc00360839095000048801e98283c00ce228ca00028080035f009c30800e0804e5f0043b48058027984000e1350c800460803c8500168c80060800fef0040b080da9c4d240130080032b2fa75c803e080091d12e240800a2743bc001a0abec8001c08000490800335041f41000609dc74100000c8008080a5a3004ea482d6045ed804140816403001fd0800ab0316c000c3f3eac0074080011b02a29c803a080032900d218801808027e303a66880661531740054187974003c08001b705a5c48056080003508000490f838100cc0800bcf80a56880340800e3503c7808026084429300011c8004,
  0x1b3f7c001e0a537b9000008805208003d7005f3480ce080012508002e3011919008a23ccfc00060803541017c48800609973c004008029d50079d480560811f750042e080040800607029d48801201ff8c001a080224f000b0080160800bcb00173481bc02667c0198056b74001a080178d01cec8814e088aba7000054814c081a0a100064c82da0855f3900003081aa029cac001ebe578000140800b8d010018801607545c0032080a53b000188806408002410138008056080cf890001c480180807f1900406c8012080276b0f9b00801e080db43000974800408005cf00dcbc8030080019900f95480620801693002ff8806606dd5c02a00612440172216ac800b4048b40004a080004908003a907a7ad005408e505700001c801c7ca13c002c080867d0047fc80040800df30016ec8006080041b01296080b002f80000ae0804ded00133c8384084566b00031c802e08016a90288c0809654458400200845b630000948042,
  0x801a3500c2988030047d38007c08001010153f0803001cd1000620c60ac000c3cf47c01a23f435000de42d76400500800599218e24803a8f9ee000bc08017cb01d638811e01bf9c017c080762100550484de0802cb7027858800213a5640006080139f002138805e08079730065ac8002568988002408005e70116208016080402101c68c800c080224b13890c80080808d8500466c802808009eb01fb5480120800d3f79f518800203cf04004e827cd800660ab49c00300902991000014808212865800261b29a40024b08cb400a0080050311205c800822319c00663eee88001e080511700082c80a608005095325f08032841f0c008401fd8400a002c5d402f48ca984017c10a494033ac1e8d000740808f23001bf8800c0800cf10d47d0800a4c34f4005a0801a3f0036a88012080018d0800359010555005ad467f0003e,
  0x800fa30025b0801a0803e1d01bd7c801208003d72edcd88010030ca8005c080010d01ea00813803d21000700804e0b0083108026071474000a042ab0008c65b978011e020a54034408007cf0d8dfc807c0c0f3c0006080004f080008b04071100121c34f400060808f530008408084d88ad8032008c5231000028802a0808735000a4c802a01f21000ba0800151080031305e755004e080166902fb40805e43e0840092080003d08001bb10472100280802773000cf08038640f6000280df530000805b64000060800f432058448016061e18008408000ad01890080960f0c2400321802f0015a82347c003208004cd00d2088040080229d0bb33880302fdca8006c27c8a000c20800283080064900708502143dba5c038008002bd05918c803003f81400481f3b8c00120d2760002e0546540018bd83f4002a0800011080031d23dc01004a0801db301139c8012,
  0x80690b008e5c801e081707b0000a8800e4448a4001c0411cc002a064290004807398000180800151148470809808005cb2f0120803a0827adf0002ac817c08082490002148124140424020ac177180056081446700030480640959b6b00000c800c06a19400780836d5b0000b4805c072b5c00a8098887f000014800c08027b3005044803004dc740004080009d547dac8062080002905e5d08028086be730000c080a2172d4c017639137000240806f17000a18802e0812b350004ec809034521c0056080939500136080185f981001860800b8905209c81788983d40086080722f00b8e8807c080018506fb10810808000df0541e082640815349002fb8800608009a91dd06c8002317fa800060803cbf00784480280800335009a5c80020803aa904080880940802ba3061e00807408965ef0000e8803c1510a000105bc980000201a0e4001008060cd00027c8020080e755000bcc8076,
  0x80f2a40006080028300ec88804e0c44c40026080151f0997f08118080013d018f60817a08001a508001f306faed042e080658d0154308048080008908001eb0ba7c100ac08000536b2578806e1fa474007001e60c008008019450532f481b0030ff400120e9ab8000a1df03400480805c6f00045c802608024d70036e8803a08d415900003c80180e6cdc0038cdb0040058080207700a5e4800c08653270001a4806e687b800016080014b02f37c801a22b5600052080048b03de3c80b6166910001278a7e400dc0802f4500378c80540e730c004e080147501bab0801208000671ad204802c08051b9023b34846e04ec5800402d0b88002408001cf00ba3080240802359032658801208c0e99000024800ccac7ac00300800f6b496cd480262ebee0001e080004303616480b42afd3c0046080041b01fd108002080782b00022c8030080083f00a33480760e63a0005c080127d026458803a,
  0x8adb28001ec28dbc001e0826fb90000d0807c08071630062888086085b26d00005c83dc08033b9013164806e08004191e0d488070080024114acd8812e0804cf30172cc803c080285d02bd8c802e1c2bb8000c080166f0020708008080db670056e0807c259638006c08005950031508192080632f027e94803c080378d00171c818280fc50002a0800fa7011234803c117be400c608000d3013ad88052087a75900006c80020827563000470805e14efbc001e0800c73010ae8803e095f57100001480340804db100183c80e408007e105c10c8386088668300010082b8086cb000ac2f42e80032563434001c080354105331c800e3cf3800088080517900a83080e60815d2b001814811a0800397023f50805208030fb00bfac801a0801f0d001f7880180807207001088808a0800481141fa4805e8881f80006082dca700021c80120801cb50805f88014080029517f7408054080dd6900159880340b3370000608020b109f90c8030,
  0x80fb2d00096c806008005950ca44c807a08001c903306880c60803161049a8c802408007b500455c804e0801c19010808801c0802bfd00b13080d20802e9305fdfc80360b71e0001a1134c40004080078b014094806008026ad000e4c80363d05d8009047f4480122085f0450000f4802e0801d95179388806018fdf80014080244d01a95080cc08001670307d880be1d6b4401be0801c3d0e5600801e08001a504cc848202080194500114080f808066b9001df080580817e0004e0801421000e0481e0081a98f001404800c0803f3d00297c80201b372400100800b6518e5a4811a35c98800d2080025984338480fc1084bc00200802033026aa4801e080055d008000802449e7d8001807c9d8005401b92000ea08017330575fc8058080009506e244801e3364e0022807d01000381438a001e008026050126e0804c0800f7f01474880120805c0b000abc80020861ea1000160801008001fd515040802c,
  0x937c5300001c84f20801b47001a3080a208001df080038b02236d009a08034bb03a33880ec08002e30069a0812008005ab0046608004080dca900262880021dd3f40046081f3eb0014b8801a080026901299480167eead8000c0840417000210801808003fd0064208048080017504ffb080180803925007e60807e0801df501ca34804e082307b00058880240804f19000600804e7c3e6c002a0398700030ab19500044029d8800a0080008323b428802c0993bd900001080240800251036ad883d80f03680198084127300006880340ddd0000360808a7900117c802a4383c0002c0800c6102b29880d608009f5bef3a4801ed9740000060815f9b0001d4804e080015b05a918800c273540002c1b272800164710e400200321440010081dfd700023480e608150e3000430844408193b50000c880e4080138b0020c0801008006c5006a2080240800a8173bd38800c193bc000240807e05000678801e3ef0c40018,
  0xbb7b5f00000480ac080337902d744801808007eb005db4803608006b9d00fe080065fe4c4002408000c16fb90480ea08000f12c5ff88122081692b000dcc814e0800745ddc5088098080f67f0012e8807c080c77f000bd0800e08000710a55748052093990008c08559f70002a880d602befc001e080249b0036f081040a0017d0000088012b639440046a198c8004408001b7102890803a083f9bb00018c8132080541100d6988440037b080024080166d08e87080363a1d2c004608012b307f54880a216464c000e111f58001813bd18004e080019103f55c8346d51c2000920885ffd00002c80b806207c00140801c4b00724480040805fe300060c803803bbcc001e0812b0000a08b275d000054800c1761b4004402da0c0034083a9bb00012c80620804b0b001850805208008ef26613c803608180af000180800e08004cd0397fc801e259ca8001e028364000690b0e000c6,
  0x11077c000a026d6000244cabf8007803e8c800140800469063740825607abbc004a0560800016086d8550000fc8042080102b0011d0803e0802f4d021e24801c080017b08988c80b4431124000201ceb000280800125080038b020fa100140800649005d58803c08021c70097c08088080050301a670801a493564003608006d30297d0802a08bb6f100001480d0080493d02856c80d4084e2c001609fe69b0000188078080043f349f088228080294700fb8883320800a1f0041d4820e0d99c8002c080b903002cf080100a7eb00038155320003608010c10d7f24800c2e744400c60803e3303d5b080360bc354b000004801c08034c9011cc4810408072fd000c44800a0800445003b10806808002f908004cd005201005e056c1c00420806b57000e40801a08e23cf000014804e0800595066370800601c294000408000a31311848056098c3000b2058b3c016a032198018033a9a800d2,
  0x64da740274035b8c000608013af00a06880020800445005f3c800a080016701cb60803e1bc044000cc5f53c008808000bf0184d480020803611009ec88028080eac7000888801e08002dd1c2ccc800c08013f901563c8026021b9800e4080008b019b408070d01fa0006c139bd800f20351bc01320811be7000440844207c734001879f4040014099934007008038ff002e748014632714007612ba300002028784000415a34400de08021fb0016f881760800a13493d5c80f60801237000d70805e1ff3d40054080029300b424802a55fde80012042204007a08009710543808030377f200006051fc40010100001f17f99480c2080016100c6b080280805ae5000360807480388801020800cf1763cf480400865e03000054848e08001af051de8802a0d6394001604f8d8003c08046cf00ac20800c08051f5021ac8803cd06f50006e,
  0x804b4300ac44815608009490412e08012080451300be8c801807aff4001208004fd01db688030080004f08000d34a3d79000208002410159ec8052080f2b100042080b0080130d06e00080724e7c2400040804ee900ad64802a048e40001e080001d0928ec800e024b48002209a74c0092080023301eb00802408000fb4d1548810c0801163001da081a608003350d3784806408234c7000294855e080010117c7f080081f6b4000300800bfb002260806c08003ad008768808808a6ed30000188026082d2a5000184800ac7f548006c0765c000020800b2951f6d4801e08001f7008800804809f95000760801b9d000c9c8014023c74002a08430930001d8809a0801a111493dc800e0800cf70cf30880640cc5d00096080321d0097ec80c008000fb023b1481a00803dcf00085c81d80830ac03508378cc000ab70de00018190a700008080169325bc20808801cd70003e05819c000c083659b00059c8048,
  0x331f88024c02048002081c0cb000126bae7c003e081500d0000d0800a97ae7400de080017bcb9400804e082e9310004a4803008008cb020db48026080d181000ab8800c3c4060001207b5b4007e08000433d9880802808000711996b0801e01a394002408310b1000474801e0800959b6a03080c60800f67319b6c803e06f9c8007608096fb00057c8434081d0f9000f04803c08006b91d4b14801019008c0032080d5910001b8803408db99100003081d60800101080025f0bb065000a4a82300032025e74021ac5de88001408008ad001e50801c080184d1bfa38800c02b7a000120805ddd0025748042379c080068080041b22d728803c023350002e2ecb84004a0800e7100f80080d208067c10013f480720803653000cc886361bf91c001003a28400380800a6fba26b4805e0826eed0000c0802a08003970189fc803001ef84001e08002695032b0803e084de490000648064,
  0x801aa70009e480380800b8d043904803c080033d0049ac8022a1d04800ce081a22d00134c801e08190510002308030081f6b50000d0801808006794f5a4080a2085394011802919c00064527c00012080c937004f8c815608000d301185080a8080028d6854a0812808007db3087b080040807e71009378802a080023b0107ac804408000ef10bd04802e08000e5080051102c07100380800599019460812a080061f0073bc805608445fd000520832e12af1402823f87c000360801bd700363c804e08023b1009d388026062e1c00180214f4005408005c905f59c8016546528001401a54000ac08004eb005c888044081ee4d000be08030080013d0df88080161e59c40044080051100dbd480883d93ec02ea39de3800940800eb70333c08032c2a56c003c1211fc002e09f408003008002c504d5c8806e08005cf2c449c800608002e306fd40800c149498000c17905000100800b470a37d080ec,
  0x21c598001c080092b1de980806808f02db00001084141b41680114080eb6f000620802211c73c000c0265d4003601cd88002608000a301d5e48064080305500a9a4801a080e159002090804c0807cdb002088802c08008a500d5a080ca0800685004e0c80360d4d6000544f02d8003808606e50001488010081131d002508808601f9cc01b6712990007801db4002b80800fd9002fb080d201a3e400100825caf00090c80a8083a7db0002dc801e0812e41001800800c0800257020928801e084863700009c809608000bf08003d7035281007208044ab0016d4824e0805cbf0011008022080006108005f30571bd003c080c4d3004b2480660c69d800560801471242df4803c124904001e080de59000398806408074e10055508002200384001c044c64005008026150020e480720882639000070803a08040f90003cc8078db260400260801223001ae08016080fc590012b483da0800a5702c200818008000490661008016,
  0x801ad5000c38801ea711ac000408002831abdf48092080e1ef003c4080a0080063d12ba00801a08393350000c48022023aa8000608736c00086c9604007e08009a9037e7080180800665003dc08124078df800180596e80006083ab400561f60d001180401a000c04f7520003808071830005b0849c0acb18003e7d0cbc035a43b74800662ad5dc000a562bd8002a08c6b9300005480140ca85c004611cbe0006cdc11a8002608326cf000874804ca65dbc00080800a75190934802e08072950053288020100000d878228805408005b30110f0803608026dd001544804004062c0060081485b000f548014080594b01d23c806408001bb00c41480140aa72c00480201d4012601bbf001de0800757001fd48060b9d54c00066e2728005a0803af3003b94813a08001857d6e4080a6086acc00680321c40036,
  0x475940028aa1c5400680cfb8c00be2979900030078c30002a2186dc002401fd64003c2d5964002a6003d8001408009f7306740801c25c8d800420800a9300170480180800d8d002cac800e083775f0000f8802a784ffc010c7133ac032c8bc42c03300e48a4008407b80c006c06746c00300238cc00280401f4004808004930071ac802a08e27a1000060806008003c700ac20800e02c17400881b30fc0018129edc006602d4f800123afe3c0012033450002c0837e7d000608801e080062f031bf480e28b9bd8000c080f521005d008014080092b002408803a083af0d00021c806e4ab8e800dc081ce610000f0809008007d343ee70814604660402320842e3b0000c0800c08003e500f8b8801a43a38c00940edc5400ec02d99402c408042c500054481f201a7980030,
  0xcc8cc8001e08a1dfd00001c80b408004194a8e14802a08002390e614080f4080446501c0088056095b9ad00001480dc0ed8640050154eec00462bbc180044080364f063140806408006530387d88098080046316bf98819802808800600853b390000e8812ca6d80002ac06ff580054080269f000e0080100a5ae0001e1b9384000c08001bb011814802c0fc5fc001064f08c01200831f0d0008dc80f257e3b001ae70cfec003608002510214988030b62158005a080397900a4f4802a6591c00012dc60d4002a0800371007ab8802c7f9930002e080ec210003b48018083b1fd00006c8098021cdc010e08e0a80064556b3001ac41e9b801800806cb300f2188156089b3c002408009550032b4800a080abd3004fb0800e08006cd058144810c08006d9002214815208003c70247e881ce0800241239f548058080085f10e834800e0800cbb0077308072,
  0x66fee000460803d7502763c808c0791e40046087935d0000f080d4b1e91803180800e710301e88040111f18003805c458007c080429d0010b0800c080044343f3c8815eba8fec00760802ec3000ed080aac2698400729a36b800dc082e3ff000300816a06531400eedcfcb0001a0800edb038a9480a608a810000e0813199000a34802e036ac8000e0800e59087e0c800608002c51ea21080280800269042de080800801ca5000e20802a080543b001354801c0801e4901407c802408003970041f4807e0800053080009d060391003892d1a0005208000830300b4833c080fee90025bc8324024cb400260667f0001c0800e21286f688036080a7290006e4803c0800c8356286c800e3d4218000c082349b000320806c2dd468000418294000020801105004c94803012ec44000a084ab6d0002b880302d52f8011c55b730008203eba4010e3d0890002c,
  0x42b1001520801813085624809a08a348002609727c00100800c7301f65c800c01f824000808380d50004048028616704000c0801a890186b4802a0800eb9012fa880020802c59007d2c80c408003b30066e48014094d54000a0804d8d000f008020080650b003140803ca09e38003c0801b3b1852d081c0b0ed70015e650d4c001c0803e05000abc801a171bf80012aba4fc001c08003fd4bfb7c800e080089b0042d080042dd488003c39a1d0001a0808a5f001a7480949f20c40032080004f080024b031931001e0a7aac008808079b70010ec830805e61c013608001b71cdd48818e0803d730065e48060027d3400400966c4f00002480965152e0002a1312d4001a08019a30079b880643d0950005008002832e969080580800a99cd5d80806808435e30000b0802e09e07c0066080027704936880f090b11800aa2caac4004808047fb000e5c8012,
  0x930eac02300bf91c7000004802808017c900d4c4801a542d2800464dd8c40032441148009a01d67c000e08c97c1000098801655ffec001408001fd008c74802e81715800d4080015b07feb08034038e68006e080521f000e5c801e0802e3f003f108006085f3230000dc804608052e5013c6880f8928a1806d2080586f00e9cc800a088d7a9000030801a24be5400345c1234005608084a900a478810e0b06b4000a5216b8008c36faa000640801aff076d58801e96b064002a5f1f1800180297a800082f6528001c0800b89b02c50802008000d308000fb1df871000606dc940066033f68003c080006b41b18080460800fe9005064804a08004fd0d0ea0800a75e0ac00120fd968002408ec20001e08004bdad313c80424b19e0005401ad18003c080004f08003df03870100ae784a64000c82f49402ae080a2af000b908520,
  0x802ddf020e98803008000c54741688002a270f4001203d310005a098abc001204ad68005e080399b0045b4811608001cf05da70802203368400ba0800bb70032288158183f680030073808004608000c509d79480061d5d10003205faac0196081672f00216080ae0800935006384802a0793b0006e080013905788c807208027c5005ed0803c20982800f608000ad08000d3026b9d00b20800fd101abc8812e08011d700d0ac83d6517920007408003a90358a8801608a67510000b4802a0676c80110080067f008be88006b494340052080036d00d1588048950a78003c0a54200068080401b0040d0802a04dc9c003a080043f1fd0b880aa050e0c002a071f200028905970016a086f0bf000044814210a80800800202b8000c0ef1e000ee080079d090ec4801a080e9170055d080823455ac001ecd5570007a0800dc7060f2c8238,
  0x8001011697b8803808002773345c880940ed45000c0087abfd0000f08008350500000a05c7fc00c0025b8400320a3b88008a0800cb9007b94801008030a300174c80624e86b0000608059d100c8848024d321f401080866775000094800608986000280800f4701cb3080261485ec00820800bcf0dbf00810e020874005086e88c006c080403f02d51480a0080af9900c954802a0801b4f0e38f883c808000bf0800199164979008a34fc0c005408095750002a4800608027a7003380801008055f30003608006080026902b23c8032080035f01fbd08058080016102b2c080ec25931801fc52ffb000240b4df800020caa6c00ea0803ba50009d0800a2536ec0008080991f0004b4801008007b505a15c82ca0879799000048801a14d4cc003408005810047f4802a0801cb702539880080803095002dc8800c0806f830106a0804227b0bc002a0ca198007609cb41f00000c8342,
]

theorem S0 : RSFrame.seg 52999733000000 52999733998360 0x410400000110504114000115105001554411155410104144100554511045150504115100554104041454515054450504155514514514155515515545515545514515555554554515555154550555104554555555545545555555154555555514514554115554555545554555515555554554555555515555555555555555555515545555555555555155554555555155545555555555555555555555155555555155555555555555555555555555555555555555555555555555155555555555555555555555555555555555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999732991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52999733000000 52999734000000 52999733998360 0x410400000110504114000115105001554411155410104144100554511045150504115100554104041454515054450504155514514514155515515545515545514515555554554515555154550555104554555555545545555555154555555514514554115554555545554555515555554554555555515555555555555555555515545555555555555155554555555155545555555555555555555555155555555155555555555555555555555555555555555555555555555555155555555555555555555555555555555555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999733 * 1000000 ≤ n → n < 52999734 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999733000000 52999732991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999733 <= b) (hhi : b < 52999734) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999733 52999734 RSData.cov b hb hlo hhi
