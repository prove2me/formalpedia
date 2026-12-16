-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999660
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:34:02.776486+00:00
-- url     : https://prove2.me/submissions/5a818b83-007c-4fdd-9224-3cbd523d656b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999660. Every even n in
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
  0x802e5b0012ac80120800445005750804c0800dd30068e8805401e270006e08019fd01b8e4803c080161b0014cc807214a9c80016739a94001a08016cf014438802a08041ef00e0b480242fdca4000c081dc8900139c801e15989800040fc2400024080029391e498807801ff68001403e4e00708080321d050f50813801b3e000240803edb008f688016dadd7400260801d21002060801e0691b40064066f9c007e38eda0006008007e1037e608020080359b04bce0805808254410000f08008080022d00b060809c5b69d8003608017772b0864801016a754000e13388000181b75d0001c080091d0073c8800c080017b40f800801a0609d40064080199702c3c480ae5cd6d800b40816f390000c0800606639c001808022bd0008f4803e080139100d4c880100801a3f0e026880301d3bf80014048c20002a08004c13ecca480300812811000cdc961a,
  0x1f3b2800300803f0d01368880062c521c002e0801ea101a4008020b9824000103473a000061b72b4002c080f12100124480181901fc00a20800ac1003b68804e0211fc02c208030910269e8850602b42c00240800685027c2c80e8028a7c01dc0811081001d8c802808001070800137059335002a298218000205cdd40028189e34000c82464c001a0803e2300db88801e0800427056b6c80480539ec001608008c3005b5080060f477c0012080003b0ff0608024027be8008c080001d0a1000801c32ca4801b80846039000098800c20cbc0001804f610003417dc480030082274b000138800c752010000e0800199126c5c8064137d0c004e066ed00084cea0a800960816f61002bec84e608017c90214b0819a08019ed05d10c81540a098c00027ab4300070b5d490006c082384f000168800208013f303d6f48030,
  0x800de70010b480220808f3f000948802a0817a4f000cb480720800449059a00807e0807fcd01617c8014084d70500005c803c0800151074aec80120800295420640800a05e464006202bf48010ccf1170000c080648d013e48803008ab605000018802a080c5d700029482c00807f7900b4a480e40812b87001cc4832abb2548002882d5f8007e0804fa90004d4800608043af000630808c0803215001268807c08000490dfc808048080314500159080500392b0002a32d40c00c63795b0003008006cd00adf08004d23eb80030036ee800c60833c0100006c800c1470e400080802e9d0326b4802a0bb3a0000408000e31d596880540800a4900a6b0838608001af0699748186080085309a9e880160d164c0006028c200018173d9000020805381001e2c811208002d701297883d40f9e60001608000a7059b14811a080430701ee40800c0816a230010f8802405f820003e080c641000e3c804e,
  0xc6100c00ae0805aa900439080160559140008c14d7c004e30ac7800dc40272000200a25200030080006b0a7a8080120803f6501a854802a08001f7248a38800a72207c00323aae3000160c9294003c08b211d000024806c08000e30800139017afd0068080044500d904801808134ef0026ec8070080aced0003fc82a8080018504a4ac826a0800161405c70834008007d302661081200b91f0002c0802c770006c8801cb0acc0001202d714001e77a3600014080010700df28800cacf8a0003c0800a85007dc8802a0800d8506e614805242a0500008585b20007808015b5004f30800c06a678005402b51000100800a7b006510801208086b70001ec803008007ed002bd480200749d404cc09188df00003c80aa4d512000a208000a704cd5c80245ee44c0010045b34005602d6b8003a4a3eec014c1a9f3c001e6d1c800102,
  0xca718c009001bd940006080a4f3000410800c7ad518006608033fd00056c804c0b5e3c002a080006b022800801e0ffe94007e08001757409e883e0145b6800a008029ab0039a8806e0800df3005294812608003cb005da0801264211c00880804ac50082ec803608055b10291008006080acd9004134805a12c540005c11d848000c08016f9098270803a0804b1f0005dc8026022eb0005401bfc8002e08246290001148092080cf9d000178804027aff8008408008290609008018052050005a13f554000807cd54006c080057751609481bc080652f001a7480d6080008b02367083180b02200360081e925000a2081500511800066262a1c000808556d90001f48022086ade1000060805a2ff844002c18ad24000c08054530028b4808e02fca000140800bc31ab528803c0800f4d010d80801c080007f1cedc88020080044f0491488024c62a40005a,
  0x14a59c00120873d4100002880040800b930776d0801408019a900105880960800ab5110f14806008015651456f48018087074011e17967000442948f80066080001f295234808208043bd0007f880080827b990000b880ca2c7d74005a40a8800002086c3cd000094803c10849c004608137c9000468806252ee8c001e08013f30011f8801610248c005a08055a901bf78805657203c002e08094e1000b1084fe0803d03063324801208001c901257081f8025980000809191b9000010808408000b320fc1880060706fc00700802c350017dc805c080a5c500178c800a08081df004050802c058d780064099030002a12d02c0032080154901dc68801208340ff00055480c008202bb000e74807cd4d1140038d1d79c0012080da5f000d58800608096cb003e0c8028021774003625806000b40a0e780014080115f001af0800a0800b652aa62c801e108f000002,
  0x80035502277c800208031db0228b08010080119b13aeb0805a080036d03246c8032088120f00003880603f69b8001e13efc400041004040036710328016805f23800a8021a980044081b66d0002608066080041b014e2480dc176844023a080def10043f882ac080208903b7f081da0ccfe4009808019c707d10480300809b270021f48004087eeef000024806608000e90294d8808c080004f86abe0801e754b040012102b00007e131254002208025ab0f7a40803c01e228005c08063410004908012080031d0e0e548084195574005e08000f10bf208802a0813ef100012c800c021e64003e08147a10002c080120801b7f000ae4805a080038f016ee8800c080914f00077080880801d4b003fc08020080023b0ba280800601ba84002a08000590d41208076080205100237c806e0267f803ac100001d12d80082340800af3002a48810408033790008b080346f49f8001408bf000012,
  0x1ae9c000f406e5380044080004308002a5272451005e09a47c001401b9dc002208003d10118088038053288003605c44c000a0801e4f03c10880740803d33000a3080821ddb040146080085f03b74081a208088d300d11c806663795002462400b4027c08045af00e91c800e0801cf900169080460802f7d0011048020080698900524c803c080122b002434803609160d5000020802e0803ed70026c48078080025101529481220800ffd04315080603ba790003408030df0076c880129e94cc00080b9354001e08001df0b45f8801e080003b080007f07dd2d008208009590023588110305ae8014e08056f300a74c8014080128f258c04809a0801c27000ea080748af57803480c5098010e08092ad000ea480e2080016f04c428800808925800520801bd70dc3d4804e083565d000318807803d2d8003c200430002a0808bfd00300c803215a8880016080035f023544809208166800ca,
  0x31608001408005cb0780808024080dae70001588078081df89000088827419056003f24285b40060080052962f4ec8048080006708000c70e333d4036081692d000340805e643c5c00060801e4903c828803644f27400ce0800abd006430800601f964000a08000bf1477b0806e0805713002e7c808e47257800260a4ccc00220effe8005a080036d058be4804a0800fa307d90080180700f0002a0678c400120800883015a48803c0800a210b102080104dc1c0004a08057af0156ec80104f86b4002008002a100f6f48028080001f0800043861a15018e1b11e0004008020c51127a0809802bdb0001008046c70013b0803e06fc94001c080121f00210c83560800fa7001010836a124434000608085630046b0806211090c000a1bb4180006a431b40014689e04002a26b01000a80823a430007a08006080110b000d1c800a08000d3133c80801e080013d02e80c80c2,
  0x38c4ac0024062ee4000a080004354ab00801808001191289d080140801aff196178801c0801d89183390814c0805a85000d58807e08000e9080023b0217650048118e640250080017b08139c80180c22bc000235a548001e080a5a7002c24809a30c9a801e60801a6b02934c82a20801acf000fb8806c0800151080043f00bde10052080025900ee44801a080055d645118803408008690674a080a8039b700054178ae8008602cc140022080b7f5000a38804208034af0025d48032080ff9d005e30800408007cf0e34488012081db150007bc803208004fd02012080f0080017500a6408022086cfef00002480f60801613011a3081b208010bb001d6c813e09db74b00001080b27cf59c000c08001d30311ac80c00801537274614829008670a9000064807c08000350c01148086080055714f330804002ea70004807a100002c23c30800460805c0501323c80d401bfbc003408010fd006b4c80200288dc00b80809ce30011dc805a,
  0x8fd30001a08002590080bc8004024abc000c08000a712fdec804408b1e6f00001c802ad46fe0001e0800ce55611248090080aee3004dd4801808003a10ee274802e0802dd3000678805cacf30006120805413001ef481620eddb800182456c8005a0800ed505d5a480520801cb500183080060783fc003c33b63400180821277000144800e3c9f40000a247a94000608055f30011a08012080337f000714807808003d1047eec8032080004f14a60880fa2a4dac006012b64c00ae080061f005148800808000b508006f1020e190034080028737176080300b07c000a415caa8021c08db54100004082a613c064001ca6b1d40020185cec001c08001a5080052f00b70d00a2080096b012780824694d79c00300800dff02ed3480500a064c00300806d7f000adc805a0800f670111208028080abd30002d080e02538d000280800ab500c78080622159b400c408027370016a480ec,
  0x8012af005b888060080078d45cdd8807809440c700002880362a757c001038f5a4000e036590006a129c9c015c084c9b700015c807208001f3019ce08098080032b02e5d080ba01d16400040800c0b218994800e0ea248007802b2b8000c0802b3102deb080842801f8003c150eb0005a0800e1d00897480160255f0000e09dd6c002a08000610a2440805808011830026d0800e082f975000194804e0800c9168c428802893ebf8000e70949c001e08002b3010d908030050450002a0e3104005a70928800182add78009a0802417002574803806cff400062dbcc8006008006df002c3883b81a97d800088b3eb8000a2050bc012e362908004c080051100e3a080c8d64b90026e04860c01440800e7100158480da080062b61c50880be0216b400300801139001284803010e1d400140c8f740022,
  0x80bff3000cbc84a406826c0072082ed53000068801c08004cf00f0f0809808b81c9000020800a08006d3007c5c800c071d840036080340f052c68805a080035b112b848024035d9c00140800e8f0023cc801808005d508008210031ad0046573eb8002ca4a0d0003a08007b52baafc801808267d100011480360801de10c7e00803c081f35d0000a8804808000f104b9d8800e08667cd0001e480d6b8a55000240801393047d1883f0d3fb4801380800f951c8318800605be3c00c608000e504e3008020036ec000940802353005da8801e080056500b9ac800c0910140048080014b0362c480060536e800020800fa30056a4805801e8dc0074675b3c00360449e00024476cf800240800709009b5080760800833006ad480324e6dc0007208008bf0457b4800a0997f800082eb8c800a2022fac005a080abfd0014c0811e51522c0282434b80000809b2900024,
  0x2c69401d6080007150011083a221ae34028c08000f10408e481100833ec500004c800c08019cf000b4480040800e6b0151ec800608223d90006488056080674500a42480524fbee800320800dbd062164802808006b901041c800201bb60006a080276b01f20c802008099ad00068c800a3fd3c8000c0e7a20007ead003400321f1f8001cc08016e5013f3880020804bb3007dbc80100800cb3008ba48036080159734e8b8804e0800c31034044821601bcf0016e0800517720f2481b00cfce4001e0804ac30088f880ce3fc07c003c05a124002a08000e90800139047ef1001646c1f400200800a8b02e7a480180801807000f7c8084080028701258480160800119090c60805a08013811e2a2480260807217009560801c0811f6f0013c8806e01ad7c00d80800329022f7c81c2026cf800a8811aa80016080c3110007ec80080c0450f000004810008fb47f000024802c1134bc00be17a6780062,
  0x800301032ba080de08058bd00063483a208001fd012620829a0db8bc015608003e5d8ae4080280801e3d031f508030080007f036c908008571000008e031704001808035c30084cc805608000df15a1a8803a092bac700000c802a0800be90279c0803c037a280012081a1650001d4803c02a78c00c0080172308c244800e1516f0005e0a2654004a019fc000ee08035d5061bfc802a0800ce311cd90802a2d5fc4002c1b43f400d687af980278051f3800b482dc6001b4080277707429881da080094302433c80c808002ab2a33dc8006450178001c08003370568508098035fc001980800a130035908052607df4005008555e3000104800a4c2d68008a08002c555e354803c0577bc00060801421077520801e0370d400060815197002b98807a096a84000a080a597000450808008000d3028730801c01c3f800c273ff040046080490d0058388006,
  0x8100150001e48028080566b000504801a080033d01d380806c0402f800460802e370af5e4800e0800af1006500805204a4e400ce083a55f000640800a1a096400c012b6ac003c0801a03243c84801a08000531c9d8080040e5c380150080a91b00442880600800a6100e9b880382f96a800120802ecd0028848084990afc01a208042910030d882dc08001f3b85d80821608000fb30a98cc18c080092f1a7ad4800805ed24007e88f8500006080317f08a4e48012aeb200006a4634340008080010f0341148006c9ab7000241e4a9800060821b09000104800c080e3fb000464802e83b3f8004a08000a3097a24802e08079af011ec88038929ea8002208207e900042c809808053ff001edc80300803fdd00e5548016120048006c58941000680800737008540802408031c7001ca880a6080033b0054cc810a3d9ca8003a036d14000e08062d500dc48800a0a86a5d00000c80aa,
  0x69932800a008004430131b8803220fc44005e04ab080036080332b000e34802044be64009a2bb8b80042080133737ee048090081c339001854802c029ec4000607e5c0000408003b302977880123fc474005a08008e1001c2080c6631c8c002a04560001fe4e6204026a8e821000380800305c04340800601f1bc005a14f000002a081c6f7000644807e08000bf1005b084b408001f30160c8806c060630000e092ffdd00001c801c0801bd90533dc805027283400168760f0001e1bc5f4000886bb4c008e230148001a08004c7014adc80a002ea0400540801ab1001704806c07d75400500b22d4003c0a6bf4002a0802c17000d18802408008ad247ac080300805ad3028ba0809cc32c48015a02fe2c039c086b7400260820eb5000170816837cfa0012001d420008402fa28002a,
  0x80b7d3006fac8022643248000e08004a9015944804e08001f7007ee0803603d2440046141e88002c0806b9f012830832208006790aedbc800e020e30001c08016e10018a8807a0802e930390f480a6080d261001338801208020b90106a4800208072550018b080280800d8b18f9c0802c0802911000688814e081a80d00042c810a0ae3e804720805453014b8c800823701c000a0800239383b50800808000e303152080360e21b40046163188001a080134300e5cc80042e2204003208004c7008f688078080016f01973880340800c7306cf308024080103f0fecb8801208002f9011e74800608000a30668b8803c0892b730000c08182a9d224017a08019ab00141880ae0804751017b0c801c0d85f40012080194900093080c0c38bb000aa0c7a24010e231d6003ae08eb38500002c8012081a6810000a080345273e8004e080f9310053ac800c0800199020c94802a0856eb7000090800e03f11c0006,
  0x1d648007c1b510000c60807a57014424801818d7f4005408072c7000bac801402548c030c0805e0d006484809c021734015a03c2d00014080166d006dd880341d17200080650ea000401043a000140802f8301a188801c080003d070200800c038e38013e0389340056025fc000040b239800780802b8d000588807a050f9c0252062dd00010080013300ce10801a022bdc00703668c400480800d853a55f48050080d2890015748010080013928a0dc818e080107338363084620800f43003584807808011fb001784803a0e1648002c08000c10c6790804605edc4004208001393e97008050080089b0a4a20802e08005930038c4800604ed68003c064c80005a101f94000208019b1005c68800c11bc70001c0f4398008a1a41a4000c0210e401ec080d393000e1c8014080050b003574806c18e5dc000c,
  0x1a317c00520800017080001f1ae50100320f5bcc0040080500300d77c805a0882a8000808002770d3fd880d008076b50046c8800c081ba15000360815c080064703e8c881620981cc00aa0800407003f1081ae080eedf000a5c837e01da78004a08004490128448010bcde1c000c080f8ab00371480480e8104005008074150090bc804e08001b100a460802a0803191000e848012080036d12ec38800a0800abd001644803e0802719004c78800c0800751007540804208018850052e4808411e534002e08169df001a28807a02aa94008a331550004c1024c8006e1863bc029802f16c01643788d400960824337000088823808022e5001a88802a0802581000ef4806e1ef5d800060800dfd2e93fc801608093950052e0801a080261502a5d480be812550003202456c0034080010f04223480361fa2080062080944b000194802804e8ac008c08019990b2dd480e80a8ba5100000c80c2,
  0x8003f1db5160803008001cd404e808032083f5400520265680032080035b02230c803408002830226ec821801b79c0220b6b164004a345c98006008046a9018458803a02157c037240daf0006e0b0d5c0060080011b08006d900eca500183cd10c001e09ff280004cb53800014106018001ec25d1400700800de70573b4806661473000440800ef9630808800409fde000260807f3300406c800a02358000240714d80072ccde9c00382306140100414a4403080800347ba9a64806408097b1000dd4807204c0f800860801549001b04802209feaf300001880981feaa800b80803383019a588086081caf9001da4810e0800cb50099d0813c080045d01e888814008023ef001868803405efb000860800a750061ac804608065a5006858809203f304000a080028703822080020800641192cdc805a0800281062b48802a082179f00059c8018,
  0x800bcf1a08e0810a3dce14014e0800167026490811078e33000403b1f9000140827c8004e22f7e400e8143ba400300225e400d4080bcb7002194812608005fb0538588054054700003403b4d80042081490f002544804e080156b05f868807a2c68340046044fe8007208015cd0810b4809e08cd6800120801d3f0025948022386250007e08080650057e4825a19da4001d20ae99c004a029cc80016c4e63c001a082b64f0009888076080015d08001df06054d0054080096b0ab78c80ce082e18100026881f806cf38000608014bd1f718c806a0fd1b8001e080514900b82c8042080914500061880140800281080032901f04100be0802a13015aa4801408018df0042f4803a077028001a16ffac000a0374a0002c08154f1002458806408001010204c0807a8add9c000408006f70c6f3c8024080007f021ad4801208d21e1000018813820e4280084,
  0x83965b00020480180800959bfa294809608029650dbc00806c08120b3000ac8801204afdc001e080562f00d96880d408aca00180080116300a9a0808ad81b44001608001a3097ce080620801541000ac4804e08020ab0b4c80801c9c11b800020811d0d000fdc8046085493100034880140bdfb0005808031db06fd20801827357000203115d0000661385c0028080026503537c804a475580000a08005099ab3b48030121b840006030000027c0800377080039700fa990108588198013208007cf40b6b481d4a250f401e012f9b401dc620fec005e080fa070003a8808c0813801003220802408a5fc700003880540800481179dd0804862e5e000100800fbb0078008026c7d1ec000a08002a50bda20803802add000240870d1d000028801c0800593017d308038080cd490078408018023cb000062cda7c0028080011b080024b04eb7d001a08005ab00ed80809438cb98003c,
  0x834c3f000204805a390900000807733000703cb670005a08025f7006abc801201e2580030318528000608f7f4b00002480c21522e800880508c8000ebe9b34037208007453c59d880583b8ae8001801fae8003065092800020567440048b88704003c05635c004038b0a4005433e4cc00060803e0500f7c880060b54940090022a0400b6083d019000320808e080098f0dc7f480d208003370118208038596e700034080002b0ccdf880143b2720000a1839540018085fff300006c805adbe508005a05e74c00140800cb5264c0480040800949015cb4805430f89400060800d4f724fb080060800e35005a0c800802aacc000c042d34003c1cd21c01b61be2a8004808002cf0b68e8821c080061700317080640805bd5000ee881ac0802033078c10831e029a7c00163bdca80006,
  0x80004908002950a11a9003e04f37c00100820aa900009c80920de6f8004e0802e9d000cdc802e3980d0007a080016f08001a506c8cd007077772c000cca21ec00240800fa3003bc4800e0800641008600801e046984001e0d8b1800540285e0006408152e100010880600800ddb008b08807e08cad7700003c84b04c94c4037e080004708001071eba01006c08006832a3c18800c080c9df000c90806208045610066a480420810903000f88800426dfc0000808db071000050803608012b30b149c804e0803e4100053880240cede000249ae8080024527330001808015b5000ca0801c08021a10b2998803e086da7d0000bc8060032b040036c0cdc0001ca54818006e213b74001208003550063888048080986f00795880100800b15001fc8800e058c9c0034085aab70000548036034a28011c08471e30001f080e20862f4b00002480b008006fd02e27c828802b1fc006008674c0004,
  0x89af540018080a8a9000174800808023b1023a8c801e064168001e08019ed002a1c802803f87c001201fbd8003c08000c150a600c092080160702963c86820802c59003b8880320805f09000974801603dcf80006080f925002f6480140521e40082264a5000725bb4bc0024a25934007208004bd00fc00800c42a66800444379e0002a027f5c0004d793040048080074b1587cc806c02bcbc00020802629002f088064081c1750000f0814008095890002308012812d44000a0813e97002568802c22f540005208005fb003c0c801208078530078a88014064630003483179800a408002bd009f20801e0800665daee94805a0805ddd008e908046082148d0010ec800208006d3006860803c06d85800580bb6f801e20802e2500d87c826a080c307000620809a03759c00f808037610060f4819e046580004c080061106fa6880e60800f4f012f34800a,
  0x4a4684001a0801105009f888094080408704bf3080680800cb3155120801c08af8df000078806e08000b501a39c800408004e100579c80420834fc3000780825a0800a610f9c8c81de08007eb02f67083bacd4e14001a081c7030000c8800423a120000808016d90033b0800a0b145c000808000492604bc801ebeab90000401ea9800380801b730b3768805a690d0c003a080253d01a550801408302950003c880c0140bb800460800551004c2c804aaefa2800222429ac001a08005a707727080dc080022308002ef051eb9011608192d30005bc814248bda8000821ba08001008006bb08006f1002959001e084c3c0018226e3c00060800295768f0080aa080035b08003c70177a500180800c9d009e8c80100801085001074801e07e960001a0803e5702e88c807e01b2b000c04d2df000300802e070016d0802a59fd6400d2a27e6801f22b6c540064070c740048080101f00bc64809c,
  0x2f126400260649c0004808003fb008a70802a2a9e5c00100aac4c00660852d7b0000f08080080eb6f00025080240f446800220af764000c041f64003008001613bcf94804a0801f39000a48805a080729b00590c80600804e5f0039c480241a5c3c004c0800053061a1c80d42f449400a20801e4f107398800a0b6eec002c08007c90260b4807e2b6250021608033d300997486121be4e00006080043f0197548016caa148003610b0b40006080139d0da250802a1242e400240800935005b74805a3bd4200018080009d0743d08006080be9300033c805a0808c0b0001b0803c08503bf0001388032031d14000aa90980005c082c5d900011880220237cc00420800dcd2c9700804e08013df02f55c80062e50a8001e82b3fc001e49d3a000060802eeb000564800e08002e741d208805408f0815000010801e2512cc0088080065b05d384803c,
  0x800985001d6080280802f45070170800c0808df5012be880500805da30005f8806602fe9c0022082c85100058880a20802e57005a3c801e08622db00016881e0080051101a298836e02285c002808028c1008394800208092e7001d3881543c339001b219203400940802e790a8a2c800c08013af029814801e03a290001a01d614003a3449880110321e780004d7ff40005a0f9d1400240804b770014dc801808000ad08001b104184500260806db7016f88801e08091030002a4802409de140064ab87fc0038080478300716c80f4044724018807d12c021c17681c00041394ac04b608008713b7b588018330468000e080013908001df00c5254010206cc40062080100f00de38800609421c000a0803cd100f108805a080071f01686c8006081df1b0011e8801e080508300114c801208afd8002a274a1c000e080009532d60880ae08000df08004c102db0d00a608000fb08004a303a921002a,
  0x800745915000800e14e2ac007208001b190ad00802a0824e330003d480121a3f68000c08011a1025670801e080240b00e90c804e0246b80004080b17300207080320806e450008bc805804c64400660801b3101c29084a40d1178001883482801045dba50002808008f9002520800614d87c001e0801349002328800e01e34400120806673002e888058082048500007880e0080dbad0071a880ba08030fd00c01c802a08006fd005720800608001d301abac80360808821000b9880480959a800427c6dfc00480b97ac008e076c38004208004937ceb4c80ae08137470008288102080145901886480ce0840f990000e8809a05112c0350080003d08000f15b9ba500461129980026282214002208003d7080045d003ca90042082a5ed000b1c82004fcf54005e8504b801b208001850218d4801e7cad88004251131c005a02902000280a8f3000260804207000b448012,
  0x806a750002d0802a080faed000504804e081040b0001e0806609585c002a08034bb021240806212aab4000c01d80c004c0a071c013e080a0d9005010802c2cd5c80078033008004808009ef00f5188006222a0400780815091001c8480d60800239022f50807807d9a000080ef5d000a808001018bd08082b008006df0121e0810e080052f10c3ec805c711cf4021a08001910278e8808c080035b013700800403ff1800aa0817a53001fe4800c0a186c00120861457000158801c080009708000bf0a07d1005a08004a903780c800e08d560007213db0400160838a9b0000f0805c08002099f8168801e3a4e34001e08001e70a0de08030150040000408065a1002bf880c602f874023a0530b8024c08061c7005fa081c2b5dc04006c08036e90342e4801813187400080254a4000c080719501451c807eab84b000105e61d003480800329729e408060,
  0x2bac4001208000fb02f0588054040980002c01f318013c1d421002a608032ed004adc81e008002d7061a7c83b426021400660807759000f908024206fb8001435e700002e118e8400ae0809cd9000df8801433e0e00042080107b010664803a080103935f2f88026082302900035c802808001670a422c802001e3c4001208321070003e8801c08015b518045080020b845c000c08165410000a4807009894c001a073dc0000c1daf98009608002a10438048114096184003680cb48003a08007b501a9dc80e608003a101c868803623294c02160eeb5001420497dc03ce0978d0004c4d3d48001408006410124d0801e080298f01a9b480b40802db50baf0480160bad20001a08018f502e8d4806623f96000340801cf9003a38803c0805f35000a8080480897db9000030805408001eb029148807e3a1544006e1bf0b00010,
  0x8022db002130801408010874691f880841468000004086c8bf00010881d6080028308004c7005f450034080187f1bdcbc802a08006550741f080080801b650bb580808e204714004e8a9828001207527c00840800c25125994800e021c80003a059d9c005c2a775c002408026f503a7b48022083e3a7000558802639637400a80818eab00062c801c08021a100bb74800208005b300e6f080480800bc30351e08060ce872000b8088f3e300003080c8c0b12001f2b2d3ec00d09abf5403ce36b080003a08001e7013d94800830755c01aa0808d9100047880f63025dc001808000e35b67fc806a05f208003c032dc00012241ac4005a01ec18003c08001cf00a17080140802e79006868800c07279000644b142800780801139001d8880181a69e80006080890900ab54804490c334002a08004090e10a080300811a91002480800408ecc80096,
  0x9fa28003c02cea003ba0800175135afc8060080021d03d88c800626c32000580823b2d0003308050080c51d000170801002961000302c6490003208110e100014c802434a2fc00044717bc000c0800191026e7480ba0803e29054c90802a086713b000024801a0248a8000a289cd4000608029230044b88038080007f4cb6e8806408003ad00fa508054080ed6b006828801a080172709103c84ce0802047025f58837008024dd0016f88018081949f0001c88006080015104644c802609c5f00024080c115000d288040080033bd4197881a0080088300438880220800a81001e548002044d40004008036ad0011408014080121f0300c880e208001fd0d10c4802a030300003e418ec400100800a85001f2c802a080011502c0d080060fcc0c003621e538006e0802195042b0c803a0802ccf01d358800204dca40006081a81b0000b8800c1a4aa003e80800e7509033082f60800815133574809a,
  0x68757002d86e91800016080671f000f6c803c0803d03008f1c800806baa4019001e48c00080800823011314801c08235b100024c805608b5e80118184308004403cd000006b3ebd4005a08000954861c080220804165005034805c15cd94004c082a3ef0000b480f03c16bc01220800287006b0880480800599019ec8802a0800115029434802827c294001a82352000dc08001eb1028b8807808003370c5f58804e05d92400381a5814002201a5380150080fed700010885100802a730c3ca880200800c833856e880240839379000160802e03fa2c000e094df800066dfe1c00060d3e50006408011c30016f880121ba59c005a081c2dd0012f0805a01b12c002c08029470130e4801e18aeb8007803f428013e0800c770a96b48226080fa5b0006908018080cf3b00048080684a1b30000aabf38400240bfd84015e,
  0x8a6d08000e9a2d3400129c24b800301376a80072082097b0000c480100804339000924802a057600001242db3c00080801ec1006b14801e080040900bed0806602c344006c08011fb010c6c8010080236b04fe2480080276f400a25fff480018082c31b000538802808016bd1f13b8800c724f2000480805b4b0018f080020b8924500000480c4080179f1617b481d60831ee50003e880540479b002ec113ad80302028964001208002950b9b9080404700d0002608112f9002edc807602d1680054082619d000450805608bb0eb000014801c23f3c4001a088a78004208007ed001cac803c080042d132d9c800a080028308365880e008021c100789880240765200022080562300087c802c39d324000a08006790a26f0805c08021a103414880460800841002364813e0807d8d010fb081100820a2900019080cc080218503000880763f536401141c599c00ba,
  0x92c30d00000c80020803577048b68801c1bde30003c18e8080038020f4800728662dc000c085d6f500002c85c2080018500a60880487809d800780842dc10001688048080001f0793c8805a0805713022eb4806e085ea27000148801e081a57f0006c4800a1ffea8001ec0549c016e08025b1002820801813e870001e64f1c4003204d0f0000a08d30c0014087574002408005db00b9848028081e4c10001d4800649f050006208009f76364dc80fc028f940006482b78001608bdf4007a6d80e8000601edfc00400978b55000024801a30dc48000c0802e25000890801e1790b4012008015bb0ffba4802808013910100a480a20812ed1000c6081c80813c79002a9085fc0800257022d0881c008008ef00b02880b00800f1700cb08803a0800043080020910f765000206d18000280807e6b0114f08012080028387d0a48030c0cf9c00080a30040052,
  0x8008cb008618804602b89c003c080052902a57c8518080079d0d43bc820a080041b080079f003731011410515800344e45c0000c080033d08003590254890012081244f00018c800809a0a1f00001480220801d1b002af08038085db5d000140808a0803995026594801008211af00006c801a170b88005208001a501a064800208002f502435080f638aa7c00042f2d4c0072051468000208095f90002e4809a080b6a5000ea080320810d8900059c807e288340003c08024c5116db880160800bc3004b6c801208091ed00dbd880120808ed300dd1c801a08001df2b5fe08024a39288002203f56400080801d5d00096480b207ab20001408007cf505b6882bc0801a7b00f780804808000970800455057db1007a08004ff002eac80300b8fdc001c080130d127cbc8054080ff5b00017480122317c800069869640002087c02100011880346682e00032081136b0000d48006083f24d00061080480bc2a0004e0802aeb002d34807c,
  0x116154002005437c001008011ef0065f480020807fed0013e8808401f46002880b3b7001660800fd9001c5c80b408c59dd00003c800e080010d08006d301804100040838915000108805a080016f08002a1063e1d0006080b8750021188006080013d014f6480720800d550011e8807808018eb010a5880ec08009d93b90c082700958fef00002080b80815ae70003f0800e080134f01b48480647c10ac002608005e70080c0803038fda0001608003a9007cec803e63f5f8015c641900024c080c0b30004588150081f3b100035880a608003ad0aa514803608006d9198db08078084b625000060801859eb900018080002f8ce5c0802408027c5065718802008001c1027ad8821c2ab20000344906980006080022d00afec8006034c80005413b04800740817f09000e9080e20803ed700173480480802abb00339c808408069970003e480140802807001c4c801008000fb4bba5480088b06f4008208000bf0fcf78802408058c1004d10802c,
  0x97d1c024e0801369001280804608000670b3364813e044778004ea1cba402a83ee10c00841a9b040016080077933ad58800c21e040000ec3652400ca080170f1707f080963ffa5c00120800ed1553bc08018080045d1df2508042051f3c003c2e37340002081d70b000410800a084592900012c801407aa44006c93cc34001893257c00489867a400602cd72400d2080028308003e5006299009a080058f00e2ec8050080746b00091c85c208000ef28068082fc0750e800302a195800907abd080006043cc40004080009708001f70347dd003c049464001e08009c7025a40805408121e1003c188002be247c00540801181000db480220806c5f01a598804a0804b0b00a88c80b2080017b14edd080020cbbcc003a0800071065ec880501c004800040801dc5005a90802c0a56c3f000008807810d0f8003408001cdc3c120801201cc440018,
  0xa32888002c08002a10182f081240803605000e58803c56b770023601b634027a080ee63000ab0801202136c002a590478006018283800aa080091d0025e4805e096f63f000018802c2e30d0000a03075c003e0800a7b0127a080d60812f71001e5480062b15380002080044f00cfdc802406451c00100806d2500246c8006a54650000e203c5c0054080095f054944802e52bb7000e4137ad800b668573c004c0839ea10005648014080c9790016e4804e08c3f5300008080289e553004b20ca4a4024c080f881000764803608007d3005e4880600404a80054080025925f2a0801001fd40001808002330067508030080021d058e3080180cc480006e72dd0c0088080393d00909c808672ed38002808009ad001f38812c0801afb0301e0812208cad40010080317300873c80080803dab0006c4804c628a6400860218a800d6,
  0x6fc0c0003e0621d4001e459e780024023fc0000c0878791000028801e089f9dd00008c807c05e3d400380808551002b8482740b613c002a080314300bce88018080078b015ac880320801139001a5c8028803a3c004a08001eb080031d00a6d1013208000a724eb34801e0812f0500313080120c268ef00000480240235cc005a2795500054621b6804cc08002831bee5080080801ea100db40800608151970000f4803a08013df0042c0809c08005fb1adeb88036080013701a8bc800c0800779327c6c80320273e000c40877183000078846a01e6040016080052702047880203a8c58004e8d04f4001e080033db38a008028b76ed0002a08007bb004554800618e61000020819fc9001e1c8012053e58006cd0f99000d60804111016dac80080e4dcc01d808000590cc51c801a603cd000246d6b58008202df84001808002cf0b229c805008024d7000d9c8046,
  0x8001017d6ce4801005ac840008080c8db0013ac800a3acda0003216da5c007008000d3170184801408137c300082c8004d5f1d400020284d8001cca79d0006e1af6cc00bac8bf60027608004d50118c4864e085bf070002188016080315d001284805c0f610c004e0800e1d01010880340aaa3000300804c070004b0800202b6b4001c9dba5c0002080003b312d90802807f2c00048085baed0000308006080a55300452480440805b0f00027480180936a3900003480a8084490b0000dc802808002a1015e648030080052701c224802481ccb4000608005c9011c88802a425124002a77eef00078061b0000180917100002080023b04cacc8058080565d0345fc80de4d706000fe08000d30136948166080282102e39880840803bad050bb08050080e1310004908088080047f05a960815608003b903d62c84380895a4001409c364005808010fd06c5ac8096,
  0x80141b001b7081ec080296901b7d883900a344800d82388580010029778003008135a900040880a208005c900d4f481940821dbb000574802e080045d023580801205331c001402a424006408018c7000d7481680803b2100861c80840375fc0018a7e47c000c0856de300003c80141e82b4000a0800b890087f0800e09a544001e42d978000601cafc004e027e50003687672401a2d01e20012e08012bf00389c81c803dafc03ba0801f49011f008012179f6c0040080009d3047948038082f647000514802208e3f80032080080507d65c8010100000b08000532da97500300800b9b001b0c801801b2f400da080c04700082081840804f19000378805008012730050d8800c0b77a000282d4650005a34560c0018024c5401b82491dc00580aec3c00200a633c000a080d709001758801e08006b9044d9c8012022f98001a,
  0x20118001a0cbbf4001208000e5243ef0801c94f9f8002c0673c0003c379e0802c208f037900003c82520800b990110a080300522c0003e31a7c400960210380006080157f019d5c8016294c600062080cdf7000334801e15c16000127f7384005462aff400840805c39000af4804c08012d10034bc837a32d980001e087d3400160801d41000a08800c0800049069c00804e080876b0003e480020807d59006820800a0804de100701480141a83540010aed6d4003012099c0056080042d010d188024080142f0d36d080a8080b98d0023208040181b60019a08c64400b2080091d006c48803608002412d96e480a80800dd30145ec81c49412ac007c08004cf01c86c80b40244d4000e0802bf300d05880100800115a1b4e8801a07bc2c00b41ba16c00100802467001644804408071cb0065ec80040800dff005454800c0803c65022134804a,
  0x800347080045d00d9f9003c080049300b7c080204f65800084041ee8003a0a707c0098084862900007c80100804be30003848066205038001a056cbc001e4d17e80004080051169e370807e080283d00a77c80b004bf440058080c4370091a4805605ee88006a080111514901c8068d5e3ec000c05a9ec001e1f4b40008a03310c02ac058f2400120d74b000041de57800240815b230001e0801e0800377019b5480260800b89b45978803c0843200078036fd000900258d000c484e8c800320c4183300000480a20800443018a6083ea4137c40006260bc000160801f3900189c803010d46c000681d54800728d501c00c2cdf6c0004c080183504b6a8805408001193bbf8080240721980054828b70003006a95000862193d4001e6fa61800c4cdd8e0004802f1900114,
  0x9357ff000010800608200e1000274801608000610897d880024439a4001c44622c001e084e40015c092bc99000018807208005b30036cc80120800139070f80802609f30400420ae7f0000601e67c00124b68800054130c88005205accc0050080a69300d564802e08000530c65e8808c01a0e0005e0800035729564807e07e1f8006c0847a5300009084580564a003c40800cf1007ab8800608043a902b9bc806804714c004c080371b0074f4801e08382730002588078080010f47ddf880140802777013510804008b35000120b921400560b1d4000164252d40002acd7500016584a84000808000a308000e3656c0d002408051a10095d480600803145002294801e0926b000e208007372f3334801408255f100015480a01e8fac002a08000bf080025116a191003208516fb0000f4805a098ca800a8b6bb3802500800b9b002748809c10d8b003cc,
  0x804ecd01de7080662aff740030080058100391c82a001f76c00700a4173b00000c806002187c001e08012230318a88008084b845000088809c069b2000300cfb800084bc5c5800820803599006d44804a0800b9b003c2080224b81e40002687de80022032fc400420800eb900ae9080b45ce4e801440b83e0014c083dc150002f88106082e0430004bc821e0800c9d08870080e40802ccf002668813c08065fb000fc08128066b3000b20802cb70040148030313fbc00300801ef7014e148032080d2b3002218801808584090002d8800c080062f1dc5a0807c08ad38005008daa8000c0800133036290800a032244001451faf400de080346300d2f8810c08003df1a1c608012081125500066c802a41cf5800020800f0b0011ec80526fcb40008c08001cd00f3f880820aa46c066802177c009abeba20002021976000300803ff1003a008108,
  0x80277f0029b0802a08006f100863c805a0808f3f000d288088034b48002c0856a5f000040802e0800bcb01827c8174297684016a086f8ff000178801c01ecf0002a0809739006294803c080bb6d0001ec803808137990001f4800a08002650081608008080065500b0b080240801e3d003c9885ee02449c00e408001253f0f5c800408006df00ad9480060810ab90008708032084b5c900008c801c852354006e0234c800161b7bb4002a08014d5037998808c0800df3001d00801208020770009ec80ac060fb4000c08004451d418c8036020100011408046450012a8815c8554200080044020004e08029ab001d6c8010025fa4002608006d3657038801022d4780180080eb81002ce8857e02f5ac00780800b23023d7c8028209a0c001a08001eb00ad188018c36ae800240805123008bf0802408012af000c0880340806539014760801e08069bb00d38c803008623c300003c801e0800d8514d048808c,
  0x2054001fe193e7c0046080098900e958802a0800f6b012d14806802e6cc015419334400de080001f0a45b0800e01d854001ca8d17c0002171cf8004602c90400ae08004d505b05080380802291044f80805e8b974c006e0803853003de8809a0804a8f002a54810a0405e00180080285b0034a081d2080e78900069c812e08029650217a08172454944003c080135d02b94480b408003470676ec808a080150b02f088800e0800edb00367c800602072000520801bef017afc806e01cca0001608336e3000084801a079640000c09dbe800e804b468006c0803d03001e00820a104afc00b0061e8c001008005b300edcc8008dc9e4c000669caf0002e080022d006d14802c0a367c00400f644405c60800d0f15e230800c18c9f800c6080010f1f22b4800409a56c001a12af700064080020900f7f88054080028d0800841005c410008,
  0x8004fd00354080a808c183d000030805c080f0e900086880240802fe7075530800c15936800a608011a514736c801e7574d00050bac970001e1e17ec0064080009708002a50187150018080195b0bac3c81e270ee0805fa7328540040280944000c440994000208006f11f34d8801c083e0230002d0801e08044ab00acbc800e6c1c28003c08002b305eb20801020000057ffe0080543c9ca80030080aaef000b8880380a6c7800525ac33c0036080007108001990466c90018a76148002a08028510073148090cb874c009c080512500daac806e145640001c08057a1004398800e080cf3b0006ac807608011f5028c8080080495d00018080043f00ed4080163ed87c000e080a2310001a88022080394d00681c803c080038f17f1b480260800c5b0090b080300800107080023902c8f1005201edd400bc082f07d00004c805204dfd00188080684b009940828c971c5800da037acc005a,
  0xadcc64000202c2b800160800061080006dd26bf50048040584004e084c3000020800a6300329c802808074a70004bc80961f78b000600800443370410803608223bd0014348122080177b0063e080ccad42980252052b7c005805885400e0080229f0d2614803c19acfc005a082ad2b0000b8802e080032b01d4fc800c08001f324f384800608008bd0365e880ccce40900030080004908000bf2b8f91000808002bd008f808046080083320601c81beb419d8016c090ae001a608003fb0079f4809608035a1000b688022080329f006dd480da416d700064b669b800120800cbb30fa5c80fc02643c014a0800529a4536880ba05a954002047011c003608010fd007078802e0807af5008304800c08005cb01a0c48098080150b178fc4800a0aae200032081c94f00022c801235fab800f64c072400280802a890048fc8090051894006c080008b08000b5021b4d006e0ad0480004,
  0x308bc00940801a7d08670c807808039bb00117c81142f3e4400ba0602b8028a17ec7c014426a85c001e080094d02f93080040719b8005a081dcc30004a4807e080069d007c98805c08000c5014b4080180210b0000408b22a1000018807e456fe40086080048104360080280802c2f00621080e60809287001bdc80f60a034eb000008804e02446c0028dc60bc001ad5f838038a0800d8d007414802869af5c003c08005cf018d5c803c0800ce501b7bc804208000d301a40080120801aa700186c805c086fc47000104800403bea4001e08046c9000420801808000ef08002f504a1310014c05038006008000c516a8b880a60823f990010a4804a08006470056a8802e08115cf003e1c80780800955003e94808a2e3338009602afcc00140803565061ffc8040083850700011481e814cbfc03420809a55002720804c08016d90334c88014080403100262080120800d691e1274800a488508001e,
  0x168f4001300802867000de0801408011390cbe1880784457a8004c0805ea5000270805a033a1400140424340042099cff1000010801c080043f01a7d8800208078a1004b948060081b4d5000e7480be0f250800140801af3004f108108085779d000160801c0804e5301720883c8878138004008000df08000e30f38e9001a26a7dc004e08112210025e88064080013d0aa4c0801e07791c011aa14c30000c086b0f9000048804e0800bcf0bc6c4814c01fb7c0024080246b0059cc800408002e32fd264801e08006df02db288020080016f00b2d880cc080831b0003e081600807e350018608044080a9a3000328802a080065500512c812c04207c0012032df8000408000ef19b480800c8bc0f800b0907798008408226f1000100800c080715d0006c8800608003e5008aac82742fa00c000e04448800d0105c4800480807a6500e0e8801e08001fd4c4f7c803e11a410002e0804bb5000bf4802c,
  0x9981c4005208025f900168080de20304c008a1bea9000a86595e0000e15b7dc000a08000fb0328b0821e0e71540396050138000608e6cc000c080100f00a6f48052082f4530003008042082803d00041480360b4cf0022408000610a8f98811a080020b2dca7c801e038cc8005208062ff0069fc801a0800581070580805a08092c500100480160223e0001a0805047010f6c801012d6140054023e2c00780818f9d0006fc801808000ef06a884802a080b327004cb0803808001eb018740802a01be9c003a0841945000168800c12de6000241c56a8001e08001af00e154801e08003b30085e0800c08001f727f588801e0800da310dfc4820a16354802fa0343ec000620d7f800800800e6b45e0d8807808005034f2c08803c0a20e0d00001080180800b931b1360808208016970772d4803801cae4001608010210df980801e08021c10be5b4803e26a2980204,
  0x122e8c00320325d00004080546b0005e880480838611000708800e08053ff001174803a0800313005fe8803e085379700007c80e41286d400fc08004250f70b4800648c6a00030080030101c640800c080457d00368880ac0800043080006d5bdc11001208003ad00a8848050080007f01f9dc80220800a21006048800608008333e18f480320803325007a08806c08314bf00008080100805e0000808003b305dcd0806a0682d401e00807f3d000cb48182081adc7000098805a080026b00d144803008255190010c48064221d2400320ce788003c080002912fe00803c08004d500bed880460800a63001ca4807a0801c190e69c88226090da2b00002481bc06cc9c004a01bcd0002a0808335000934804c080cff700549c8066051ca8001a04a1bc00040804091022e54802608000ad0217f0801807f3c00058080f35f0003f080260801e7102560c803402fe8c005c080035f1c223c801014dad401340853a47000074803c,
  0x1038bc003c080854b001144802a08001d3080022d0194f1001c080222500c46880080800a1f0044a88018080086963ac78806c08012bf00f320801c080080f02f8388002080134f1f4dac803a060870002408231d90000a8800e08057470008a48010359bbc01260805e0d02352080980a73500012080166d0551ec8040080021d03e51480020801021002c68801c6863d0001e043e240002c21fb0025c2455f8015e0800b5d01e314834e0800dfd01210081de08001c10365dc80480803fdd00075c800e08f9d8004006abd800560801ce10231448016113640002a043f2c0026080006b080015b02f261001e2b771c0076080285b0084d8802a08000ef080061f00fa15007801f734006208050d5000dd080520800ad90017ac800cdd5b8400bc08001a308004ff0153ed001808040f900061c8090080f499004834801826b6fc000c1cf47400588193b400060dc7b8012c257af0032a08003fb009dd483e4,
  0x50a1c003c0801b47002a8c80647a54c400a2080004904f038802a0cf35400060802fb30039d880321f9574001001af3400600e42dc001e08001f3038478802a081c3b50006fc8014080005930008c8070080115916ae8c8168080052f02109c803c268254049a080021d024250804c080003d08000e50b8069002c080163903e660802a0802aeb007f34805808132e900015c806e398b00003c5374580058080c9af002328815608724df000024813e2a2f100086399a24003c27b344002495ac7c001e08035e700075880040a99e000560801565001b448048080042d042d94801c0800b8900b96480122c30e80042190be4002c0800e5904c1d4805e080091d061590809801e1c0001e0802b8d00100c800603504800cab7c804009e1c3a6800120803a2b0056ec80f008000e36fb14c83166bba5801e263c964013660d308003e080139d1fbbe480a8,
  0x800133080061f00e8d10052080541900ac14802a688038004e0800ce500519c80327336e8000a3b460c00080ef2cc00a008ceec0090958ac40008037d4400300807f630026fc80221a65e000560800b57465b54801808001c1009544804ec80d38001008006bb002538801408013810016a0808408002930647f8800c8b5680008e01e17400563e9108018078f4e802c40801fa5003b9080b408008e1899c1882a602a88c00a21edf28001002557800500801073000e08803408002230384f0805a0800871007a948018083657b0000fc805a033a080008a4e46800280802b97015678800c0800ddb481e00809c081843f0025f8800805ce580028080030101fc68805a01c6d400d2096412900003080420e83bc0158080448f04dc5c8060120f7c002e1b33c0003c0803121000bb88054087947b000120802408000f10800233017fe9000c0800761070d40801a,
  0x8000a70181f0800a080074f7c149c80020f113800120269bc003608011811fe958804e082242d0000d4806a0810e53000ee8801a528c1401a2080d16900054083665912c400d40800f7f0f5a448388029ea4001e1fb48000c20802273007ed48030080160f15fa0480280800c952e8aec802c08006a10057c48024082d0c0040080fd5500147c80120800425007b18808008001993daf68801c0800089033a508006080163911d6e48014320b4c000408000df066e348056080103f44b8c8801008030fb070008801425d320004e09296c002a100005303d090804802c7a000840803d03026c388024080121f10c5708058080060d021c6081dc080035f019858811e0800295006b1c803208070f900075880040802ba5064bc08080033740007808017d5000a90801608032090008f4838c3d721c00940835e09000744813e0800151aea8d8801408008cb00fd408214082ba6f00007880080801f85005738807e08424d50002ec807e,
  0x80cad90005548216080158f06ab50802e7524cc022408d491700003480be521eb000140859880082ba225c001a0803df3017990802e1ea434003008123fb0001bc80120808d410048308068c829a000060800301005dac803608008590023988006080321d04b35c81bc0ee33c03e81046ac003866155c007208024a1000680801c0800281009e88810e0807ebb00225c802008038b700c80c805408007551e205c80280800a9f4b8e8c800608c71800600800c5b0027d8802009ba6803fc6d541000160800199023b8c801208d06000240800935571848800208016e101804c803008029a101bb2c800a080092b35256080020e62e4001c080309108900480780af74c026408003c704fc2c83b608d680004608004a316eedc8014427f34003c080004f07df3c805401d12c003a04fff8000c08011e74b3ba08012301a0400480802e85005694808608757450000e08048,
  0x8003d17061c480840800419003b1c806c0843ebf00003c80140801a21198aac806c0800cc7052dbc801078843c019e08004cd62dab080e03988f0012a08027770b00f480360800709003ab0804a080050b054d848046080059f0490b0851e05c374004808011fb0019dc801e85d158004808184a90008c8802a089d321000034802e8bb078006608000c105487c80260a1f90001c08059b30034988024080074f03bcd08006026afc000c0797dc00140c2b9c0012080003b080022306b30100840804297009938804c080143334fce08074486898006009dfa800a80802f41001a088286080011501a3f481c80747fc00cc08004630032ac80623b3830001618cb64001a080079d8953f080307e2dd000f01302d000ae08011d700fb448094093ee0900003c814a0a48f800c60f9ce4006e1c4390006423a678005408000530ddfa080143ce3d8004e0899c0700008c8090,
  0x8e28df00004c80663d9fd8001c080016108001a50cf8d1001a0802f8100223c800608091030001d080060800985038c0c800c829db4000a08001c9056b9880440804f8500f410805a0a873c0016080585d0206d0807e08000e508003df035f7d007201e8d0025808014a1001800823a0adae4000636e280001a0810d2d00361c80060800407015040801e0ae1dc0012688520003491ae38003e21e2940030534e2c004623055002646a69c800e60800a670016f48456080042700c4d0800cc91b080028080007f01cf3880b0080e6c50003e880580812fe9002118802405265000d20800e6b001e0c808609fee000280833a8d000750801e0800907a4409c801405f9140022092e0890000188048080086900b80880c80d1e18006c09bed000100800185292f50806ed40f0c0046afa928001408015cd006c408010640da0005403c678006008001af0460688006,
  0x80041901929c804a08012d1035d2880ca091a64015eac3f7803de022984016606d590003c22f5a80002080263b0242d480280800e4b013c2c803e02855800c4031d4000920800ddb4b5584806a0800a6f00b1a880805966f8007e05d2d40004080095901812c801a084d79500031080ae04477c006a080011b546120800601d31c000c413f4c000687a650002c089811f00005880063112f400701f84d40008054044004808004fd06ee9c806c2166ac002e3fa4b80042238f5c01c208007c3c4aa90845601babc0002080002f062920c0468342640062211010000a03edb400440802a5f00146c8016081eb5f000258800e080035f6c9ab4816c080027702223c821c08000c1029fac806816baf40030879164000c0b90ef5000004800a04bfc0001a04ec04007e0962f0003a0a2d5c0014,
  0x801f3900167c802e0801df5019d58802008001bb052328802205151c00c2080502903ab50806408000a708003f10258a9002404b0c0043e08014bd001a0480a2c88380001a088b18300011c8066080013d0800293039f81005401c508002e08003cb003da480080805e1b00238480101488e4000e080094f0058d0803403d608003e20432c00480c94f40018086971300013480963e6620016c08013190071288066c6b2ec020c0cbc84002a08001675f9dd0801808268d30002e0801c15b598001213d094004e080010704d658801a08487cf00007480d855e1b400e808024d700827482ae081c0910017a8830624ce14005876a46c00140800223022934801e0806fe30028788012047ce4001008015bb12c42c803208001df372a10803c0800727136c28800a08abcdf00005480181474bc00200806da50182a4802289c6100026080824f0006dc806a2c0850007221c4a40048,
  0x2452e801ae0eb8840080080215b00f0c4805e080010f1b5a9080080800eed00a2808018138ef0008a080103d06da44801c0803f3b000ec4800c08112e500147c80b403fa74003808199d5000c4c81c60804357003a388050080028d08003010150f900c62859ec000408025970035c4814a081819900024080080807f3d0035b080121871bc004098007c00263f6ac000585cbc5000142300780072080073700b65c810001bd8c00aa082e151000910803a08011c5000ef480364faf700102b6736c00c808014e711920c80ca0800f4d001008802a0817e4f0007ec806e390a1801f0080033d43d02881102be688004608625c0056209e40001008004070067e08162080031d1c986c80a409bdf4004202735001f6080715f0004ec817c080024102fd64800c080cca30024dc8082080060d00d9b08002074da4001808170e90004f48040093a17100002480028588c80012,
  0x8003590beb54800802618c0096080023306df78801609a59c00b4c74ebc00a23bcdf000260800a6300b7ac8022082caa9000060804eb70d140012080006b03eb20800e2dc40c002e0817ce70009d880680800c772a7478804008026dd0127f880d4080236b01711081681809200120080425b006760806a08059b1011c7c81f40d36b4038a08005e7004970801809af61b0000208072080035901cb9480240800ac1064d44807608add1700001880603580c8000c206d90001e080ae71009b648086080004f74f76880402d62b8000c08036230011d08002080443f0035cc8016080020b5110e0810e5aab24006008052ab0077c480d408128890000ec819008001d301d2d48048141ad4007410daec000a08000a3034ad080320e5b14001c0801a2f0b2a1c808408002a54943dc801276d05800181b91380002443e940288c516ac00966b17b8022e080033b025094805a,
  0xad666400120800745671c288014553f000082080834100039c81222978d803e81c1478021897bcc8000a0800925020d0c80120809f2f001380800c0937f8002c083bea900047080040810363000108808c050750001c5b9c08008c0802b8d0006e08046080994002a0806efb00024080660847fa500024c803c0809ce9002e8c800e08022730007a08052080077303906c8002024a48019889db68001c02d2100020080062b00b1d08046310434004a080008b08000b3197b91004608016e10015fc802c1add0c007008003733cffb48078081129900012c80325f2378007c08239870004e0802602ee4c04440af5d402c408df1c000a025b90003c18eec8002a0d2bac001808000c5018dd4800c08020330125ac801208355b7000468805404a730002608006fb009664805e08000bf01e8288018080025100d218800e089cf8300002c80161271100006,
  0x2efa94001e020298000e08016d3001b5c80160800f070012c0808a1fb27c000608179bf000f60806201f80400280804393022a34806c0800067080047f0aec5502520800107120bd0823435bff8010802e9980210080800f00241880ea0801cc90ecf34803c06ca14001e0800071284130801a6651ac000c272b4c0012043a80001801d9f0002e0810ccd000a14805008016f702f7ec801c0802bf30042b48146091124d00001080120802c93002024806021326c0036080016708002e301f94100a208102170001fc80245d08a40072193c70001c081794d00196882961751440198080085303a9cc813808efed500005c819808068d7000a54801c08014591296fc80180801df900f90c80360495180006080228700324c804473bd34000a0800b65051660808c3bf31800c6092cd40030080d12f0007b48016080065b2366d08002094ed400520826a970005e8805a08000290a07ac8024,
  0x800cf7037ac48032080078d2fd80880580495d80056150124034807e9c401143a4d7c002808f67f1000054801208000d308001071678e1006c0801777032a78801e1cfee4002c09028403b49bcec4000a0974847000018804e42309c004e08002b3009540800e080b52d00955c80120800281352000803a09968d100000c804208003b90140e880265d9d0400100990c2500002480367b6570008408007cf00481880244cf0e0001803063000180806b2d00048080de081257d0001a4800c04215c0014080668900c8bc801c08000c101b3b480180b862c001a0803d21040f888064080050b18c360800c02e72801701096b805d608002f5024574824008012790031c4800a08274490008e880728a0ce400060800a39dc7e68800205983400b208015cd031dd080020800f4f0016248048086601d0000948030160c64001c0a5c6c004808058ab000c24802a08077d5001f80801e,
  0x2f3b2c01fe0800653059088805008003b903e0f88018043e98005401cdc0000a0800e3b0017c4800c3e673c006c0800dff46a7b480064bd23000309a2210000609aa04000e081982b00023880c408013af0035a0802a07d76c004e1d9c7000f008091330005d0800e080082919ed4c8066067dc80012080aef500349c800c023f440072080028d0253a8807008002a14e469880260b26ac00960ae590014e0800bcf001b5482540807163001724845008008e917f4d480120eec78001e081f25b0005b480040800a992a56c4806008005ad00ff3c803624d69800360808bdb0008dc80ae4cac100020080452b00b350803008079f7003f50800c08000ef080055101d0690028084524700004880720c2ae4002a080ab0b000690806808021c70018e0807c08024670e13d8800c08110bd000870801e0815f9b00012c8048095f22d00000c803e14dbf8003a0bd054002a031e00005a,
  0x976e4003408000f1015f6c85f608780950000e082200867c0100012080f008000a308000ad06ba0100020800a8506595c806c0e24d4004802ca1c000609de68000a080152b000c6c801208001a31b8f10800608041bf00d0a4805408017bf0047ac803c0951c9f00000c800c0816e43001f2c8020536c8400480d5fec0024080bf4d00238c801c0800ceb3b81dc802008002a1066404802a0b21c80016080183b101b44801a040358003408087f700072080842a7a28024001d538006803b22801e46c8c40000608497ad00008481ca0800a1f1c0120813e04b62c01da0278b00030b58bb000160e949c004a0800ef90012d0801801baa0000a0801a6900134480060803b7b02e500805408004c718e2088078080204d0014e88062dc1194000a0801d23003cf0801e0c31a4000c0801f51077154804e07dbe0001417b6280070080229f018408825a02da0c0358,
  0x32460002cba6bd8003608007eb17a67c80d20266f80024059a700168248a20008ab62ec4009c3a5cc4005e305388004e080003b765d2c8020080089f1047f4800a1e0a680006036b340036080018d03399080060803ab700f00c806820b09401000800f07015d2c807812ccfc0410ba185c005217f8e0005408034f103ae188006080002942039c803e0afb700006121214000c091064005e01aeb00080080108732daf080c408a5a99000018802c046850008a08013af00b48c802a08001af08002a1053759006615d48c002405404c000401df6400120800175031608804408020c30e6140808a080121f014b84807c0b78dc0002024490002246c3ec005a08011a501288880064454dc001808023630012b48066d21b30000220cef4004c08091ed0013d48066080b01b0019c88048080023900ea788062,
  0x8089cf000648803e08050e3001a3c800a4e1368001e080014b08001df01634500800ed6bc0006b1d4c000480805471014410802808396a30005a08018079a10003cdb082800240c7650008009a3900040cf2f7000a808000f1080012502d1e100360e91fc008008f120b00001c80ca01eba0023a0810223001b9c833c165aec02280800c25014b44807402722c005e1272c0002494cde80008080142f0f8e48800c080884300271080900506b0000608007ed0207ec80ae0800281025088803644a2e40054080023b6364b4801c08000ad04e69c80080801cc90044a4801623e7400008162490002e43431c0038080119b0256ac800408003e502f25c80300801b910283a4808a1e9df800260802b4b04384c804804dbac002803b5ec01fe488640021c08000b30bb3c8802a08001af00dadc803e024ea800ccd35620001808001f70096708148,
  0x5e5fc001a134b8802500fe8c80246377304013204a628002a08029d500252c80023bbc600006080450503fc1480780d271c0022d1f8e0001a0806c2b0034e481020cb608005a08006ada5b7bc807e080020b00ee58800408029e30337508020090a100048095ac8d000020800608047cb0128b4834002943c00620800a6308d430800408024410a9d88800c0801475001a1080ae620db400020801ddb015950802a0800dcd2b5b54801208004c108005290089a900220801dd700291c80c208007270142708036082a61f00041c800c08037f3011644805834f86c00147858cc005207db50010202b8fc03200801c73028e048240080003516a17c84082ac22c000a080553d0241f8806e02b4bc0022080b98d001fc880300800d850121c8801e1a13240008280000562e7ec8058061d1c0018c407dc005604e4900004080019127c738801a08002810a0084805e,
  0x20eddc044004feac003c080041b003a84800408019a3001cbc8014953c8c00040802f4d0299c4802008b679d000064800a080007108001af21fde1006601e3b40014201fc4001c1c668c009e08052c900081880820acb3c007208000ef08001b706b9110014080006d08000951126590012095bb4005808005ad23fb44802a08003b3101580803609d1f4015c080b54b001d7c8060044c34008c081bf7300028480049ffa8c004451db64004e0801d3900611880e205acb403f808005d100993481862ac6c8005e09420c008001f474002815a8fc005608008f9178960805436b0f8006008005cf002f7880363624d4002e0800bf5039510800c01cea80018080aec5006828807e0800d0f00317480a497a7c4004e14f5b80114080010703ee60802e08137d5002d9c80a808000890a0644815e0888a11000038800a0801e070fc894801208000074536c080f00800355184b608072,
  0x800c31065180803408042cb0011888008089ff80022080051700339c80140801b3b00cd9480c4405f24003606436800240ec9a0006c080010101aaa8800c0824faf0000f081f40801fd30700a8804808006a1003ba8800a080f2b1000e3480060800d5501fa58800208007bb1b763c80400800151ba3c3c801a038ae000220488340032080002b080021d08237900be2f331c009e080025f031640803008028610006e0805e0802dc700093c83f204b94000a60800bb70303cc82420870d770000b0812408009710044e88014045880002808040bd000a50803608010bb008094806c0800df340b204803c675a14000c3831540050097984000a0800269045e5880b0080102b002f0880d2080008905e2a4806c080085304d5dc80240806caf000a048036071948000440d010001a08022750058c4805a080085f02f1b8801613842c038608010f10902b081563ab824007c97869c00200800e71005ce48034,
  0x295b70022e08002570407a48046269d7800120800b7b1116e4800c080074b0123cc81580800565012ba480765320b0004e04b7440020080118d000dcc80486b8a44002e0805003032988804408000f1080026505da0100ac0800a99003318802c266f50016808504d7000080802e0800515739d94802a1ab41003800819c55001d90800a0803db500f4bc807a3b0c680004a12440006c033eb800060f63b40092080359b00047880ba080f8470002bc80340802975000894801211b9f8001e1838640050080075744710480fa04c6080122080581500141480304710640216026fa800ba0800a9f04069c802a072830001808064270006208076080010f0267cc8030081abff0003fc8030a6a5ec00140802a6b00925c80b808001eb0800577007465000210e71800280806c310003188060080c3b5006b5881708c478804ba0801c81080154800c0b8efc00180aad9c0056,
  0x7fa378001c08003c71daa5080147524b800160800de570eaa480260804c4b00139080600806e75002290800408075e50051d8803e0823d0d0001f480f4080568d00084c80cc0800dd500147c80022e7cc8002a0801d4b063a64801c9a6f14001e0800fad00c4e0802c0848ba500012880040810c5b002c40801a08012b9000f5c804208008ad036358801e01f48c002a08006532b95e881a20802c590a530c83f26b1bb002ac085009f0002d8817208002cf02b8b480ae08e27ff000018801e081dae90002f480380800527005ca4800608238b50002808016080011502c90480020809f2300071080b23c405c001e034950001a08066c00360816f0f0017f08046080136906b9348008dcefc4003a14f70000180800565040590802408252f7000138800603e57401700aa3ec004c080114702550c80de08236d5000ca881101177a801b4025ec0001a083111d000464805808148790000cc806e1a8a000078,
  0x800a7f005ac881ec0472f000661320740004201c0c001e08004bd199a40800208010f10154b48004080101f0dad0c801808380d5000054801808007c30915cc80a8080c575001284801e080179b0017e8806e0801867000d3480120bada800540395e0003c0803a6d0223b8803a35f28c0026080109100522880ea12ea7401c00839d6100029483860802fab002578800a0800241a94334834e05d52800b619756c0012246608003408000a7dc0320805a10b7ec000e081c8fd0002b08022711b4c003e0801723070d50801e58da04008e08000890a6908802a034f8c00062aa2d8003633111c003208001070328a8801008066eb0009d8803e75dcac000a080f0a9003e288026080072757bf5c80121d946800cc0805e2b0008f080eeae49bc008008445cd000124806401ab8c065a08000e313f668819824bce80002082772500007480240800a213d8574805a,
  0x800257011f70804208016150939548026081500003408000c7080057701f6f9006c08000e9010ec0801e1bd0a400e00803b1100055c800c08000df080026903a77500a631dee001b80252b000ee08011c3182d3c802c23d9640064c9756c000c1d7bc4003202bb9800040804451000f3080740a59b9d000008803c0800d2d040fd0804c1978c801ca07a68c013832b61c01300806a4b00054c807e0c9d38011c080444b010b20802e081307f001fa4800e08043a500068880b2081000300081c801e0800b3f01f1e8800c08011a500bfd0802c0801d3507d308801e061fb40006c4373000060800ec30d3144804e0571180048080006511f0a8805e0800e714cfbb48024080217300c60c8048080032b08315480da080163d00325081980385a00432080f6350008748028085466b00018c80c8080094f040bac8028085cda70001748002080f0bb001f48800408001a5473f40800c08050e3001338807204aafc00ce,
  0x819b1700112c84a4080226303aaa4800604cad8008408016a9103880801c02f178000e08041590004348030143c3c003a01c6980002080010f053cb4801812f26c0010080875b008d548078082cb97000b04804a0801ee3029a80804e028c9c001208074ab002bc080300b0c60000408005110cacc8801208135d7003624803089cafc001a08019fd0017e080b20800f43332724800c31f92c007408425bf00006480580c981c010408589e10000c4809c6d434401b4080166d06084c81ec1421f40006045c00002c080881900a448802808008ad0181f880b0080680900023880dc081a663002340808c0849b670000f8800a080124114eadc8002207f1000a0710430003e0801ddb0a91a4803a1d7ae0002a397b6c0134a3aad40018080982f002014803c1d79ac015411c06400680800151c72c44801803004400a80804c7f03785c829e08007130143e881bc,
  0x800eb70672648082080058f1005188102080ae4f0004148222077730006808008ad142b408006085217d00005c801c6cf51c000603a3b0000e0896fdf000034801e08031670092088030747cc8001c0800f7f2c8680801e055c74006e0800b57009698826408015650303e0816c08000df0800137029d1900c8080217d0b7b188306080078d127f9c8006135860006a03e094003008e698700006c8174d9b8f4001e080004708001334403b900542cade0001e080790700248480181d7354004a073ea00106080015d03f63c802c08004931a04ac801608026ad012b108026080035b00914c80360801a4d008eb8804c088c8d30000c080780808b9300cab0800c0806b8900043880327def9c000a4248c0003c08039dd058bd88032080187118697480840876c31000034803a160e180282667a1c001408082fd000df480287fa84400300800d790afb54803e08002e3041e30805a08d909700002c80b20800313152fe8800e,
  0x92119c00100800053041d9cc16e249258036e42b44c011e058b00000e0200fc000601f20800108dec5800020801633012734801e0803dab006488805208013df02f3ac803602cb08001475d040002850c07000020daf5c0018436c2400100803d0d002454804e08003f503540080240805315007d88802c08000e95ac6a08088080313900207081f43f9f3804de32d87c00bc04156c000a0803a1f027360801e0d824c00022f7a600052080045500717c809e0800e17516d0080281d0f1000080800059030da0807c080156b122658817408003fd06ef408032190a6c003c083639b0001ac80be14cb08002608bc4470000ac802e08005650048c0802008003a90b018080a011f94000200816889000800826e01aafc004408009eb090f148082040d28004408026150068b081e455af88012808e19800f00819ab1000118801e,
  0xb40dc023408023350013cc81540a0f88500000c80b4080314501db44809e01f7a8007618b51400141b092c008eb968f8000c2270d00014387b1800b82c13a8000e3d1644013215e6080004081d74700015080a801b120011a0800241010bcc800808000c1067a848022166c9800500800aed02459880f4086d1e7000090837a049574005a0800f4d0128a88016c584c4012e083baef000260808a084c1a10000dc80180800da303d33c802e0802027000b40822a0c0c2c0118080017f03c984801e0806ac1003f00805406a5a8000e0805689004c3c80460808245000930806c0800185064de8806802a1a800187b20a800245c2f70007e766204004608065f3001158800e0800b930aa4bc8046079b60003c08056e70006d8803c034bf00006d258d404a00818b570000c4805e98ab58001408038650014c0802a080115f00e7f4806c,
  0x803745007218808401b8100050dde990012a1df09400262ee5f0007008002f5005f108026080a97f001fcc802a0804c670028108042085e1090000a480520313f80020080007f30e908806401f6e0001a080064161bb6c8088080013300c78c804208006cd01114881160818de70000ac813608024dd05de4081aa08038a704e8c4803c311b14001e080969d000828808608001fd00bbc48082310b1804886ceee8002e01d3ac001a8d1eb8007808000df01c868803a08033a30140c4800e0838497000548804e08500ed000104802208000170d16888008028a98001c080095511d1e0807804a3d00002080163d19306480e2080959f00040880d417b600007c0603480024080b3090021c08098ac86d0001208003df187874806613ab6001660816e170007bc802a080029500c480803e08021e9000c14802208168530000c0805603e5fc002454c6440124082253b0000e480bc,
  0xfecf400aa0803a6707265080d0084fc75000150800608007c30212c4818c08013d51496dc80863cebc00018081ffc1000cb08028080071f00a74080060800af300825c806c6141cc0030080213503555c80200803a870034cc8082080275501717880d80801843156bb8802a08001eb0f6d7481bcbb907401ac0808e01000694801c0802275005514809e4a7730007e89ef6400300801b250b7ea4802e080f87b001cf880f2d9993c000c08003fd0c3c5c802a0953c80028080603700637880f809db74100000881d80806983002d188122247bac003c0807ba90071bc802e024720006e5134ac0040082313d000714803208005d50270a0801c66ceb80012d5c83400200817e3900032c80301517ec001c0801223001794803e06c8900016081d8e500009c81020800aa9042540815608bddc004e08002d73c9b2881a60800c9d8306248204086fa4000c080024111e3c4819c08004a33ae894801e,
  0x15928400b8080026b01cc5c80ba0800c61010da0802c90cef800ac0801069001770818e0802b6d04cc4c80722dec30024c11d02800c045d08800760801b2f01fc5c806c085a3ad00006c809c0c125401b8080137b14188c801c0823b93000084806c0802e0301cee480320800d8d00a988808226181c000c0801f7500eb5c807808004d500720c801e0927d590000308008080035b5411e0804ea3f064009c52b97402880800283080071f00ae45001608048f70009308018074460010e08018e500708c801e0802e25003af880025db614005208010030022e0801a11a3c40028202c5c003608000c5022770815208013eb21a08482ee27dd50002a080b6e3008d64803408001a5011e448012419c7000660800bb716c4c4804a0744b0008e02bb9c00a2067d10001203dd4c003e07a8d000a0080955f00bcd080300800139076a70802c0801b55009758805abb2d9c0010,
  0x801a2d1688e880864fc35400f40ad3a0300000c818005514c02ba60eff0037808021950e76e08054080392f010a088016029a0c00d810d04c00080825fbd0001e480460810e77000480808408354190007f8801808053ff005328801e080953500098480449b09fc002a62b370002808002f508fd608006080019908002cf027f25002008beeb900004c80dc08011f50020c4806e40d500000c463568003c028810010008017b9000c3080840800f0b00238880aa83948c0178c77514001e080095f42070880980800445018358808208020b102178c80540d4244003608000652728e0806e080040901997c80b8080253d0121bc82f604e598005208014e70b0c1c80c60802ec30028c8800808004cd08f8d8804c080052f0a77908018080059f3735608024082a2a50000d88108b82048003e080cdc100062c8046165300000e1117040064080011b0194f48008136184006047e7240024,
  0x80026b03ba88826e02c30401b83d6bf40024080035908005e7004e65008208006a1267ba080140801b4707cef88028080f0ad000fd8800208002a10150048058066e64002407d8bc00fe3ec5300040080219704f7d0800608004d503f3b48066081e8ff000f7880022aa6e401985dabec003a0802ddf078f90802408019150357d88014032d80005eb5b714001408d0340046a22070020c08001eb0800883009009002e0800107080013904479d006808004a31d3a8c80c4232b24049402a97c000408030850078cc80309a96a4003c060e1c00ce1061600040956d600024080094d0bed88814c09e5c00082180000708000a3431f35000e08008bf00ed20803c08120a9000238801808106d90023388006085e021000044805a0b3368003008000ef0800419046bf900ee0802ff501aff4808a0805fd5000288802a080402100981c80720800e21035eb0800e080009510058c80066e5658000608004a90384648082,
  0xd1d94000406cf6c00a408243e90000bc800c05bbbc001813cf1c0004a6d3040048080006d02c0c48072080004308002b324e41900180800233809478803208008a50ac00c808e2efba800140800481d207d08208169c2000446303e8009a0845f37000114818c0800649002d0c800e8bb890061e088534900001c809607a7b8001002cb6800060802f83002bd480020948c8001c7d56e0004e0809eb3000a2c802a0800175080024100fff10012084aebd00006c8002080002531db4880ae0802519002e9c802215be98002c125870007818b02000960815e470000d4803a4059c000120ad094000c08029ed03537c819adac9b00052365304000c0abb640006190c080020080210d006e688012080098f002b3480300800eed07fbf4802a080010f00e650802808000ef080015b07dfa10002080040936aa148166080422f000690814cb7912801060ea354001a,
  0x8042190005b4801208001cd03de4080425cc6d40046080013d08001e7018811003c1068d8002cc40e20000608303dd000304801c08004a904e7d4803c75a6ec00120802be7020580c0140804e2b0256e881200be35800180800859016bc880a608067bd00171c803c08029650586d4839808024170033ec84e40e3634000e0803c7105d490801c0800581bf18e880080d99180048150268006408001191d0cd080080801b7301ac2080466bbf5c0012080038f179eb0802a080037100747c804a08042b50042f88060060ec80048031cd800701ae3c8000e0806f110002b480f00800af1120434802246ebb8002aa9f4dc001a0800095234650803c080416500057880820b2df4032008008bf2abcb481120800a7f004d7083e621c754000c03c3f4000a08000a708001cf0e98f9007208173d500039c80ec2bc75c003a080004908000b36e38c9001e0800bdd1565dc8008080013308e97c80be08020e312ed008032,
  0x862d2f00011c8160080008301c3a48018852bdc001e0800aed011e80808608001c101c0b4801008009a901cc44808c02dcac002408005cb68e12480342ec3ec00120801837014e38803208006ada3a78c800408003377fb09c8018080bafd0002f480969e712000200f77600058080e9d70001b0807a0837f45000604803003b2c402b610000533c0810815608033d30098dc822212570000140804aed0031d8802a0800463049b1c806408006fd0166a4802008000f109d26481c261ea4800a6280000558d2d4c026083931f0000e0807c08001eb042df880441054a000780e17d0000a08005570177b4807221a518000e072fbc0040497b8c004801fe0c003c08014b700540c806cdbbe8c0056954c7000840a3f480450088799b0000588370080a1350036a880c6162c84005c0802011006344804064ca34006008111e500015c8056080026500ff28805808000a32de3b88002,
  0x12627c01040801bd1184f848058080d88f000fcc8686088c4a700008080060804efb00925c80062b577800160bf9f4002a41bbd80060080026900e808801e08109c001e0800233015bd0801808192590001808062086eef30000748016080cfd1000c90802c080dcf90023488004080163d0638708030080098f034710802c08011a50821f8805e03bf1c0020081039100152c8016082362d000270803c0813f61003dc8806c0800025080010113fb0100983d0df001b408075a700292880aa3e239c009002d41c00ee080139f01ace8806246325c01d808006490311dc80f002457c008608029ed004a08803c08008830091408036666d9c0022130cb00048b75d00001808000a308000d3279e7100500800e953367308006107ccc004608151e5000138812208f3bc00fa08953dd000060817c08256b5000818805a0c404b900000480fa08014e30243c0801a3981a40052a62978016406dae0023a,
  0x805da300593c8036144c58002a08001f7361dd4802a341050002a0800449006a648030d9cc0c00a808072d90049ac80120818a430004e88024100002f92a500800a02e9a400d2080403f020ec8805608008e9410924808a081245b003508800a0808cf3004044803207b1300064080011b080023b080389000e080bdb30010dc806a05f268002c08004a3007100807008013bb002820801e047244005002e4d4001e080145901577880ba0802d1d013fc4815c02d3bc000c7a289401800800a97097d3c83242e2b0c03180819db90020bc805e8869b00030080b629000570802a261684000e0800f432e00c08028022d7000421133c4004208a0b55000078800208028070025b4806a0800d3d001fb080180835a4f00006080089058d000180800ae725afe08004022c38004a0800083044bfc807608003ad043d28805408005178fda50802608038a7002d04802e05173800c20800fad1d76ec81c0,
  0xb7cb4004808000971a433c801accc0d000400800949416f1080800801ac9000af080180e414000100dfb600198080038b00c390847a080009701d30480560800493021c508030080296f008c30807ec6c934004e0801b37029af8802a08115cf000754805a01c7b0005e10000492986a481f8080b06900b40c80420800239080043f0176a10072080370106092480380800b5702275c800407668c00620805461003200803008008e102542080721ebd44003c0808621000544801213a560000a0800d85003bc4802c13c6ac003027d15400ca08255ef0008408050409ae00004080056500c8888038080402b00a228803a0804e8501baec839e1709d8008408002bd02ef908066bbf4bc004e6e156800b895374803ba0801a93009b34803c080028d08002f9034fa5001408005cf15cecc805a253f70008808009a30093c080ba081b167000c6c802a08006850099d8804e0800be16b4c0c80122eda48001a,
  0x5b63b001e02fbfb001c81c5c00006e026f0c002a081bcf50000d0800c0802c09002f7880540377b0002208100330001d4807408d0dc00480816ef50016e4800c0ec074005a08008710d7f08801008000df48f6188024082e445000120804a080350902d14c8144084249d0000ec804e08008413920d881e40db660008657a1cc0108081bc710002d48006582dd8003608121b700011c8028845d24004805ef2c00120805209014058806603141c00060800281008430804e0801acf06b7cc803802e9ac00880800b936cb7cc827e0210b802ac020240000608002936ae214806a08008270787e0801211ea94009808033c10013cc837623e560002a080112d0bfc7c804863da4c009eab4e80002a2679dc0022080127929fb3880560e2de40054082392700007c800a0802353000a80801408028d90bc2e88006080ea4d0001648036115a200016,
  0x8006a104ca2080b4d47e18001c080050910290080200810d270004c0805e0804e2b001944803eadadb8002208054190002ac80560806073007738803c080011900d5208144080326f015098867808009ad08c66880c608000d308003590369a50024040bf4000a08005e70afbc080120830125000204803c0806f8300096c80120800059080013724ea010062112da4000408032cb001e54800608005fb03e47880500800ed101022880a008068590011e8800e08116dd001dcc8058642e7c004ac42698007c01dd90000cb1f288002a08000e35ac114800c080023308008410066b500260a1060000a08012b5371634805a08066310045488020100b380028080664100088882603ebbc8002e2849c4003c080074f09474c802c01c544002e080002b09dc8080180800b47031a70802a080018d0f9144801807187401269dcf80018c04ccf8005608275f300030480400804ec10231e4800c080166916920c8008cf4c0400e2,
  0x3772802300daa28005a2484bc001e080062b003608808a0c6944005208088cf0048f0803e0800623016ce4803c6e8b04002e2db220001e080125f03bd6c819a03a93001200a33f8d000010808e080ae9d003e948008080f58d0019e480d64fdda801f24f815c017605e1a8000420000034c000080e00865431000040800a09e0dc0012080c42d002b98803008019ab0021a88006080195b07c20c800e9b2b80000aaa820c00140800be9022cdc807c0805d6700036c802a1cb888002c0801aad00af60804808023a707e1d080301b80300138080244304bdc081302e64a002900814629000dc083e8198570000c1709b800020806e290161bc801002c1b401260800acf0a3b4880b0782288000c081c09f000290800a06f86400b60a504c9000010801c053c88001408094450040f08006081dda7000ae480160800cb92a5508809e080642100059c807e,
  0x2890b4004608148af0003a8803615ef04005608004690038c080460800a9f086eec80920649100046042e64007808000c577a024800c08ebe4002004888400600800eef025f6c809407c26c0086080477d0055a88034378960001a0801bf700ae7480fc08bfe400280814a1d0000cc809c080af7f0002f4839e080269f056dd080b403cf6800a00303d80006080031302718c80480802e0102991c8122080f6ad0000f8800a01b744003805e5f400a208019970030208030022f400106481d0400b6046dd8002a0803a270013e481e6080010d03f68880700821839000858800808010f1026188804008015cd0133c880301a36e8002a08001af5b374c806e080037703a058807c08df20100003081940448280058080052704567881d608032f900229c80402b9764001803630c0018080170f00b66480080809a4b00107c803403b64c00960804b0d0006488078,
  0x800373009da4802c1070ec0018080051708005cb00349d00dc1c8f3c0006080f96d000108802008051cb000b18804608016190a4c04800c313efc00560f9c88002801e9780002080103f0037dc805e65c7d8009008075a1001128800c176b50000c08001df6d63088002087355b00002c809c08003b900e45c804068b6d4004421ea64001e080026500b63881ec08003d702a5008012080016f080026900d2a50246049cd0002e0e27ac03ec2720740004081c6c002c0820a89000c34801608000a308000df0eb8310012080038f08006fb0073750038082821300010c80b863390c00240515ac001e080017f3050888018d501f80128190768007c0800f31008130800c15c888002c70bee000480823c8300023081800803a8700043080060800833081a2480d62a0318005408040a900063080509cf0500054804fc80208450d68019a06289402100ac1840090,
  0x8007130027e480204f406c001c8110440006080134900b8f880240800907018e10804208007730026ac806e0809caf0025d080de029e6c024092209c009a08010f1014f4080260800047496ed481680800b29002594803a0829500048080078b2ca7e081080800295012ab0824008001859431d0806c02d55800240827e51000630804208000c5080040705d9e500020e67c8002a05c2840024d39eec00960800e9b0b16208012845fb400400888d3500002480b60800a8100337082560a30ec017a08006cd0096f0800e5c356c004c081b487001644802602023000a208003ad01061c801c0843b0d0002ac8096081d4b90002b880682106b80100072af8003c0802861001c80800e09871c00160802bbd01f368801e080229d00066c8026b340d000780814dcb0004408006045a1c05ce08002dd11ed28801aa7d0640118859cec000805caec00820803367000de08006,
  0x400f1800300800607144f38808436b1a0006c08020e702e798804e0800e2703fd64800a03ebc8004a167e6c01321a942001120800251013c5c82d293b6780006cbee04001c08003d1183a748054080119b266f64805aaaf598000c2bfda0006e08004eb05cfd48030564c64005a08001eb2502508016080f2bf00027c80ae080389907012881a40801d35001da0816e080233301e354802c0c219a500000480a208007130100b880180800e5d034fd88004080028300cc30804a08000fb7ddff4801e2a0aa0006408011c543e498806c0800337010680802a0ba65401b8080a9c10001b482a648e09000f40800a6f0271f8800e0803d0d0091c4801827f70c00a6080008b08001f30f03f1006608415c000c216354000c086e9a500008481082ed7e40074117ecc00120801fe1001ee88048080113906168882520803cdf00110c80240802e070569d4808a9a30480076080241902090480c0,
  0x800c0b0323e0804e084f1bf0000648048080b0e90002ec800608047fb00bca88024091f5b100002080360803bff03e554800c080026b024d4c804e089d58b000040804008023f9001bc0809c088c6800380811f6f000e18805808000610749888008080086902325881564c2f4c004c0800313058b6c806e54c9e801720370ec00421cd01000441bbf08001008007d3073908801808024670dccc8800c3d7220005a82ead4003808002cf008df480900802921003064831c4338fc00de09721d50000188026020b34014a0803263016918802a59eff400ca08012bf003d2080900800ffd5055c080720286d4001e06c06000420842b9f00018c800e0809f05002380801e07382c000a213cf0000c080061f1a84b8801a8915fc001208000ef08001070ac0c1011e08002c5ca1d6c8092042220000408002b307e2b88072080015100adc4802c0829b190004fc801c34d67c02fc0800f250329b48012,
  0x80028d080061100d6c90012080018d0887ac805008029d704ec64810c04e504005614ba00006001c3400046bf3a24005a4dd000006208022670096948028080097718f95480600801fa501896c803c0806d31000d14801802a0fc00e06d69f403284b95c4022a080794b0051a0827c080b50f000488801876d43800220801c7301a40c807e0838e990000d880302040d8004e080049321d464801405e5c40016080d5c70001988014080074f0052c080f00801c3d0066e0801201b134001c086d2400180e60f4002a727c800074034508001608016f90178ec80300800a398a7b5480620800517099f28802e08025ab06de6c803808fcb400b40800a9700696480c636c148004601f65c034808009eb0794348192080008301d62880020273d400160802e390593b88012080010708001fd039025007e78f468017408006a3021750812e26cd640058024b1c02d2,
  0x805989000c488008d37f7800661b48ac002402310400900800f5925550c80280800aab04f4dc80b428c59c001a0aaac800580e8068002a0659dc0068081858700019c804008000892e218c800e26b288076c0804679002d30809208041f9000d94805408138eb002a1480280800ffb00135c80260801505013178801c08018df19c59080060803235000a5c805427f84c004210d6580030080127d01e1f880480fee3800a8047c280074080c8530015b080340e27e8002601fd84001008010af0f2ebc805608322a5000050802a0f5dbc001608530e900015080740bd62800360808eb10002cc804e04be2000c0080a93900026081d20822283000f3c84e608a596d000030801469b31800a8117578003a039c9c00081032640006080033508006a3005369001c0800a7510d490800808031ff000fa0802808001990202b0805008000290cfad0801e78b1440016,
  0x81a0fb0001bc80020802717003100804635f514000608782230001688158109ee801c008096fd0087d8802a08718c10000548074080349100c38c806c8e654400184886fc00c49da0c4002008004491e76fc8072080e143002ba8809416d3a00092080111503431c81423ab678016208005650030cc80f608029c30116e8807a082856d000074818408eb0c0032c62708001e08287930001cc8082030a98003c0fad7000200805f330003108028080000b233d608002080909d007604808802f5bc00500805dc70009ec8034080013d02ff64801e08bdb8002608c08c000c090f94004c08046d5018d2c800e08073f3016a50802a03690400420800293dbab28853e07518c00740894bd10000ac802408089b900203c80e20803c85012318800c0800b3f00801080a2067cd4006c3df7dc0006084549100004880780a03f800840800071273030803ed7bf640016,
  0x80044303ac6c80160802b3d0765f0808a080e0f30012cc800208001f307e818803c041e40012001c580009c03594800ae08135230000d4804c2e821c00726301b0005a080156b154374802408033a1034d94800c570d14006608064270002708020080bd41000130806a13662c0072027288001e0804043001df48072080079f022b18854c4352a00078084db49000270804e24b04c0008080009da6822c803635bc28001202a074002808123dd000a2c804408005653fb98480120800649048ea88004080671f00273081b808001bb052ac080b4181358000ab2f644003008043250031ec807808001610390e481560800061078588809c1ea4d00014080435701dd68800607c33400300b37c40030080a3af00049c80760800d5501c59081229882f4014e080052f003f3080420801c2700222c80203d3a740034152fdc01aa09c15000fe091fc4b00001c8028,
  0x1fe3c40094080f0770014948008093e86f00001480220b292000381e19f0005a080a11b0004c48078071174004808071fb00052c8096080564d009230806c48f41800700811f87000b88803e0eb48c004208001b7020788800c082e2850002008166123a2c014a14c3a000720db96c000e020ae000600804d0f002ae0817a08b8a4100001c85d017c1f40018099aabf00001c8022080149f01a1788014029a10000c58adb80004524af0002c0bd5480040482fb800300b2ae80026883acc002e021f90010407d19801a808000fb08002830a31e900961d72c4002a392cb8000208002f900e1d48016080064150e0f8800e90b36c00400802635001a94802a080100f004a28801e0801a4d069abc804a122188006608006ad666fd4815408001a30407f482f6c6e10800a207c4d401261362e80126834aac0018,
  0x1c33c0004b53944003c08000673e31fc800e543bd8002406a100003c080026905805880ac08000d31b05d082342b5288000808008dd00a74880780abd44900000880d24c139c031608003e5012738809208029c3000d548168400a3c00dc080518900258c805c08032b3000794800408000e56440f4801e0803f3b00df5080509b11f000b80800b99021cc0804810000ad0199b0808a080089f92400c809c080a1ab0003cc80867b9a480022080bb61002f4c80560597280028081b4f70010c8800e0817cb700078480485ab134000608010f30eb1e08066239a1c0058088dd3f0000b480ea032f1000aebd147c00380c010401180800e9b1779b4858208011c34507b080540800ad9020ce8802008228e30000c8801284b12c000441ad7400201ddbb400940802e0700672c801205feb00188080088303e560800c1db778001e08846350000bc8054081510f00023c8024,
  0x1f8b1c003808011d72ebd9c8040db0f3c001407f84c008e1279200008080076d1dc230802e0806c8300267c8018023214005602b738052846dbe8005208013070155f480f8080179b0215a4805a12c5c000241dd3e800361f9024000432400c00120709e000300801499058f8080540c9d08000c0882f930000c0801e0803bc3000aa480240806f3d00288c812c08002510893dc800e4cb21800100800cc706db78800e0801bef03009480100830f4003608016bd002a0080960801ba7010314802408060cd029d9c802c0801af304fd0c803008000f101574c807e080063d216ae8804008016af000e2880126b9e140008327884002a9c86f0003483ce6800fc01d49000140801613000c88801c080ecc9000210806609401c500000c804201e3c0000c0803c290010c88042081e45500024c801a08001af688a90803a218ab4006c0801ec700102c80e0,
  0x800dc700226480460c69d80224979130001c073668006208cdc8700007c80705aab54015c0801a23002cdc802a0583680054081b5c50006c0800e081405d003bcc8024089b1fd00002c80060804cf30390d0802a88c294003a08b5331000078841c080020901b4d0804208013d9038d2c802e080098f009a50803808000df027100800a6c0f0c009e0808f1d0006d08046080040f00ca8c805a08b19490000308056029fe4009a5302b00212080b70500b9ec8016080092b0099c080140803eb9003fe880ee0855d3f00006c8098045de400722e572801960890f2f00012c8080080021d01a09c8022210eb8002408002ab0129f080060394ec0042049b60002008092ad010b20804208070ab00a93c8048080018d0890bc8064496d1c003e0803c89000e68836601a56c000a0809a4b001cc88006092a0c004826082c0032080006702fdc8806408000bf08002f90682e1003cb2ccf8002a,
  0x80d12d0005f880301e9bc801d82b387805240804555019840804014f040001204e78c0054080116f0a392c80360801cf9015528803c0801ac90060f080f2080094900d444800a3324a800083d40a800c4080001717b50080300808a0b001020800808004cd088090801202e624006a081e4b7000a9880803ab298001c08010a500906080260802fab006314802a080083f63c040801811aa900082b5dbec00180807207000fcc801a34bc5800783584a800ba314aac001ca27d34033e02fdd0033a150b04000603b3d0003c08030790062e8805408002e301deb0804222fb3c00720804dd7002568807e080376101ac3480aa093c1a500002880660800ae701982c806008001330133dc8040026274001a080017f9dd13880f0080591b000c98800426f010000208155c000608006cd558980801e52862c002208001b7017100803808005511582908036,
  0x800a9f2f3510800c090def100002880843863b000300800a2106f950803408001370bd8e8823c170b7002926c94bc00bc08007790800869001f5501840290ac017603e480001208020b10089bc80540843307000094808a0800509b035a080520800cc7005cc48050c6a544001c08025f70017dc80120800e4b0c9900800c060198001271a264005c0803235015cbc801e0d71d0000a02f52c005c08545cf00002c801818be3c002e08017b3000a38819e0801ddb0008c48138080008b01abbc80620801ecb00405884fc08bad0003008003b3031350807a080102100db048006090d300072080197906156480360758e000460800ac10ab33c80060482e8000808017a5002a2881000800655003a38802401f0b000bc076148001004e8280054080726700edf0801a1a2acc000a08000b30337c8800208010b1001acc800c67d9440006050440004880e3f0000c,
  0x8004270251dc801807992c0018ce48dc00620800059080006b2e0401001e0800b6505305c805e06b59800060800239a40de480aa29f9c8013e1da5a400a631fe60001a0c92d4002208547df0000d880180a0638005608006ad003934803a6e4c4800667ccd04004477251c00940800985066b3480fe08021c1068660807628a9dc004e036c1801920803fe900d68c823697f778003c09237db0000108060080157d013310806a16c34401040800b1b0043948424080275502a2c4803259f3a8008408f91db0000408024086c6cd000058804205ccd40058080181300183c800615e778006e04dec40046080015b00abf0802c08009710b8fb8800c080065512892080460802417000c248050031cac001c0cc77400120800175080022d0223f9001203e754000201f63000220802c09002754808a08001cd0900a8801e08003ad0067a480060802d9d0221708050,
  0x8000ef080029305e0d5005630aa200034092d877000018803c08011a710f8c081740801e6d000b2880c67a45c40060038a9c00140800f672aa514804204b76000360800925a88e4c802a08020510173e080220800859005d3c801a10001191386e880480d75a8008a0fe36c007c04884c0398b9d514021a0800f9500190880620814c9b00364c80ae4917e800b24686fc01b60ef62800300800751182628802020c0380030252788001e07f78400100228cc001a621998006c04ed70000a0c030c001a0802443097e58800a080018d06573c810e046788001e080a0bd001f7480063e91300014023f780040081600f000a08801a08714790001cc803c080004f080006d245a2d0138d044dc0214080025904e9fc802c0a559c039a02f3280098081651f000368802a5d883402401ea8d4001e02a788009408009230018f08006,
  0x8068d70032e4801819d09c00242de97400301c5f1c002a035848009a080b98d000bdc8002080062f004420801c08000531042c880a20d08540048055f2c0012082ba77000870801408e2a4b000028816078388801b018b388012c033b100032081e31d000fbc802403fe6c0052080048b013bc0804803a8f0046e08003a105bd7c800e08b714b000088802808013ff1048c8800293aab400dc080015b43203c8014080c221000404806a08002950575d080b4657c780014da2460000c0822c850000988034080232700576080680920a5100001080780800d87008060800c0812c71000848801e0832e6d0006a480360800251a9d2a08054032f380022060d440020087272d00004481780800aab097cd4821e6701a8001e08605b100014c804e08001a50151d0800a08007ed0a50b480180800773004f8c804a42f458000a01c1ac002a0800329017d90804415c7b8002e,
  0x8065a10189ac803c080005307768c80ac0804bdd000b1c80c01dee240036080166d002ad8801837bf78001e08000c1437c4c80f21d60480040040ed80018080094903d398802408045c700d260801a34c8d4016c1deb8400a4046a2400a6080027709ad40809c081ddd30012a881260444cc018005b44c0110121e64001e080015d0626e080c645b4a4014208024a1053eb0806c083e6a10003a8800808006850033b8802219331400540941ac004a0807b77001a788006080078d6914248036080486d02bd3080060f0b8c00a02952540066080b1f5000258804408007e10129b080f0c353900016080008b080052704151500840800be100dbcc802a0805c6f006f4880140529c0007e0d0e94005808044bd00093c855a71c0e0020a13874c0022080016700a8188054081c079000ea08014080a76f00206880160800083080014b02cfc5003c0abc0c003e080260f001528802a,
  0x80004329388080bc05fb28020e08001d304368c811402e02c007205ee6000b008000c1d1998080580800185015d5082d04583d0003208f95f500003480063812c000240804f490012e8801e080413f002bfc81cc08798a700012c80120800557018480800e08011d10039dc8070635bec002c03a544009a08079a3000408804808003f5078a68800e080029500be24805a59d3e8002a081b205000104802a04771001680806557000f2082e001faa00006080296901ef6c801ac2c720001608035dd0080c4809e08c5135000028807008a440d000018801a08150790007c480181c056400940801f39000c6c81e20eab08029202063400720800517003d808024080214f001c98800c081a219000120802422e9d8000208002c500cbfc80280497640054080c1c3000da4801a080398300273880a208003350047fc80c0083cddf00013481aa0462d0004e02a71c002e13b1c8001a,
  0x804eaf004488803c080027708005bf005d310222080102b0866dc81d4349e5400d86ed9fc002403c834004408004d52f090c8024080028d013a0c803a89f178002a083ef4700059480680b114c0018089ad3900002c804808055b10008cc801e07ec380028080244d02fa48802608151e50005cc805827eafc021e0ead40002a04c0240046080003508002c51213e100301bed00003e03e54c00ee0800167080026500abd9017c08122750004d0817808013d9002ac0801a08011d7061f4c800a23bf0800380801c2d00368880462b53cc00b60371b002ec265ae8004a0aee2c006a08008270179d080120862041000054807408000df4e8a748006081b8170003e88054024a3000220adf1c0090876b4c00063a0aa0003e023adc005208004c114d1808048080265902f61080683f9c20001e082fc710001b4807c08001c908005cb00d2e500140811c9b0001c4808a7e14900118,
  0xbd02800960c2028d00000482be08002ef00b5f0800a080010f01cefc8006080048b82221080084942c000227184f4000c2e245c004e0800dc9068b3880061af514004809dc740026081365b0007a08100080028d1eb460847a0803a2b00164480180800751004bcc801408000fb4fddf4800a080028734c80080420800407006504800c0bb4dc00260800871022da8803008004a914c258808e026dcc0014080076100dd2c80b402f83c00de08170bf000250802810e600003008000e30221a08264080149929ba288038490b980072080b31d000f4c80160734e8002c080002b0953008036080094d00208480460800e4b13fde8806e081b2ed001b4c81ec080766f0003f4801c0aa0ac03f808066b500027480241182140004080325901008c8018066114001e08026cb0007b0802008058bd00fdf080180800191080045d00ec01002a0426440016080022338da8080ba9903e40002080007f02de388040,
  0x801d1b00607c8016d14ae0002a0802ddf0145d4801208011fb187de88078080c8270004088006083bbcf0001d4800c08006410d58f4800c080037723b68c801413c85c00acbbd0f4001479f4e4006408122390003248018080007f270084801a15e3d801480801115000e28804e0801877000a8c80320879f870000c8800c0800a75839a80801c0390a80108080009d08000c10776e90044a5a1300042209404005e08002830800509005e5100f80800067080010d0d1d81006450ef38000c10fb6000022f8454000aafe7380026085689300002c805808000290800119083f7d41340800a130a426c807c080146f00f44480e608000a704cfa080e80800f4700207080e4070158015e08012cd004c0c840801e32c001e0801c19007fc08006092e9e3000014800401c6bc0006080521f006ea0804808005c90b05b0802a6ff1d4001837e924002a16d3e800141261f0001801fba0008208013af02bbb48062,
  0x8000bf08001750c663100d40d11e80060119c48002abd064c001036d0a400200800107148f0c801608f2a9700001880c008000ad0a90c8812201d5640028315b1c00920800097030f70813e02e67c007208004ff0588b080880802d65001f80800c08008334050d8803008136db00010880060800329011484808c08128cf0013e481fc052aac00200804dcf00037480100800139024fcc808c91acbc011807524c00980cd1cf1000004822221da5000ca0802c23000fb4812008011a145114c8014566eb400460800a9f0366a880f00800e57028cc8805403b940004408605210002088078509128000a096a14001e3004f8000c080183b0085e0800c080b9390010c880bc9b57b000d82240e0005a03341c021c2677ac001e0801a2302ca98802e08004eb0089dc80f885d35401381ffb6400a87b3d6400de080069d004910802e08218e700029484c4,
  0x176db400128df3d801440809c49000450807e48d10400a808002590dba5c805c88ce1c020808057a901f824817002a9640066080545500df7080340800529040ab880200812eed00243880f41448a00020080055daba5e0803608001e70a86ac8060080a2290001cc805215b97000080fcbc00046535c14000c029ab40026666430004808f2c00102c2d10c01901c1a2400a40833f4100005c804208001196da290801c080010f02632880600800a970295088014232c900262082874700015c80300803bb700db3c8030a21c1400a4080490d027fdc8190080357100057c80ec02aae400287bf87c0048040c5c00260807b2b0008c080840800fef0013288028080025703dae880aa08000ad5bfeec800a080008b08000ef024d8100740803d3f0006388036080094f008b3480607af32400820812b350000d8803c08037c9001e908138116e8000029e27140406,
  0x80841300e47080760800f474a573480060804045000468806e0c2d1400041df91c004208006071320f0801e081087d0019bc808008004c70074748034080c51b000ad480120c9918004222fb840066080004707ee28814408746d7000030806e0837679000124800a0801c7308f3a08038080e4c7000230803c08006fd0059d8806c080092f03376080420cafdeb000004805e0373e000380d2c50007c08156a90001388132080524500702c804408005db049e04825e080042501c030825c0815ddb000588800c030f00001a0264bc002a08f5d0d0000688060b6c1980070080006b08d4c8803c54b0a0001408016f9189b38809610e49c00e803243c023cc7fb1c0028168c8400d8080008902a0e48020080036d8b8994800641bb38002e0803e57007bcc80180800f430033e4805a08018ad003ac880240dc65000080800f31611aa0802e094d8e1000024800e08026ad002b28801c08023b101e4b0802a,
  0x82f64100068880240800eb90078a0809a01aa9c02a6080050b0bb1a0833c08007571081c882a6081a6d70003b4807e0800745838b60801a081e83300026c80546e786c0004081774f0000fc802a08021350afc0880b608006a301460c8012080a10f000de880465835cc000e0a01500054081c451000158802a080044f5e9fac800a03a3e0003e4131140012080078b6fe00080040cc8b80038dc34f80030031838000c08006b9c31a9080ae08009350f85dc8004080090706ab3c803608001c90b01c0800c03d098000e080ab110003dc80780805a7f00061481ae08003d102d9c0804a028eac060604d560001c08006fb01cd88808a0802e8501845c8054080071f08b764800edb89f000060801837149c748042089f8000160800a7b0ad4548038027ea40046ab1818000e2a7214002a0800c7703c0f88042080c6b9000c44801c0d7db4005c2b9f6c00280800ce51bf7ec80aa,
  0x907554000cc0aa0400060802a9d047370805c08008dd0120e881ce22876c0178094070100000c827c0d8f8400aa3a51c0000608002a10172dc801e080ce65002d28803c01cc000078281b30003a08002cf009e94803613fc50004e080130d0b8e84801408e688500001481a8081aaf7000e1c800ea17e00003c07efe8007c0801f9705d4b08008100000b0800089726281001c0800b65002a18800e01d02c00c0080864d00db2c801c43196400985f37bc003a0862603000090806008029c30572d081fe080035908008290050f500d4080aa350063ec8016077940012c01a6e8023cc37f90003a45a3ec0128080417b02864c8010387c6c00a8080089f003f248002151598001e0801bf7000fac81bc080336b00286c801801d42c00163017280036080429d008844800208001392e69b8803c046b40001e0802a2f0007948022080042d0045c0805a084b1570001448032,
  0x8002dd00b148803208018d909cd7c805a0893e9900002081984a9350030c08041bf001588802e088166b000024805a0802b3f0a1e98802a0dcadc00780c60fc0018080008908000c70bf1b5001ab6e9a0003c12b6780040bd48a8055a3429c40006019f78004e08003fd00694c80060932000004080059f8938f8802a8ecca40066080028303280880740801e4f0789d0807016ca10000e0803c4f005fec8076083a8070000d8805008193e100024883480b4d9f3000008802e080008b080011b1f9aad0018080013984a8cc800808032a7064b2c804601ee10005a1cd43c001808095e90004d4803829ff2c0066080326300c6b0806016d030007048d410002a080268f0ac7dc818c19b894006e0800b6f491a68807e080327b000d24807e08df85b00005081540800a930218b8800c0800c950056108042dbe8140002033a18004e080194906b8e4807808189f50021f4800a84fee8002a,
  0x8022bd006d1081480800b47028740819acc15ec002202a7c8011005de7803fc4b001001bc080d4f50004b880e8284f880014c93c400036080f2a7002344804008012230ba87c80067ea03800260804283000f34802e08007c3040c208024a449d8001208001150235bc80121185f000683574c000100804e6700aaa080980800e1d0046308028047520003c08013d5002bf8806e0827c790004848028080060d00e87480bc0c89ec003a0800e2f005670830c08000590a150883080305d8003044e0d80030097928005e0802f6f02543480300c5fac00301756740002077c08001042dd2800560397940238081b15b00213c80bcc74c8c005208016070e373080260807a230097048040081f04b000c3c803008004e112117c803c0b1cb4000808016c30053d480402c343c00440800b511e70c4802a5c4bc0000acb32ec005a,
  0x9818e8000ead2b14000a0800a75d991e8802aaf59cc0054080008b03cb94800e080188500a4f080482e17a0006c08095570002c880580800d8d00160880d4080b0ed000650803a0829bff00012c80140800f475f4fc4802a041800001012db60002c0802185000ae880660802fe7066afc804008040db00039c801e080286706c600802001c840001c0800c5b00fc788018076ab80114080dff3003f30816e0800a8b003f54864e069d38000608064210008c4800e08074fb011a10801e091b49f00002c80b4080f94100064480100802f75036dec802c0e1944000a04dd600014080058103dbc8807c1265400044025468002a41ecc4000c091c0c002230a668007e0800871230fc48042cc9318008c09d49000284b05a0007a058454002a0800dd5005ff8807e080883d005794809008045550094e480061beb300048141a6000960800053080026903c61d0012,
  0x80146f0058d4807825146c004e0800853653688800608086b7002034806208334fd000298812008047dd009038801c17c1c0002adda054001e1a1d50005a08038350099fc8062aa7c6800b8098dd800440f49c0010e24b1d4013e2320480048080183701f3d880228f150400860270f800a601c4c40044089990500002c8058080878f00ea9c8234080064102fab4827008003fb080043f00a375025808000ad02910c8050081c0fd0000bc8036080075100ebc080344187b8010e0800043080010d47d9e5001a62f4f8004e13b0a40022081309f000228803807c9b8001843f6a8000c319f300090080514901ac5081240872755000168803c0801d35130dd0801835be6000080800acf0112f08012080013304bc44801211b1a8002298c2d400321c8ce0001208d2c4300001480a00800cfb009d44819a080017510326885b6080363503bd0c80f8071e6c003a,
  0x83b46d000198808c19f130000c080051100629880160800b8d0028ec8032368228026a080266900b2ac819e08002a5055df8800402ee900036080260f08a4a4801a080b14d0082d0807c080189b0011e8800c080127d004200809208176b300033480160b32b000120f2ea4000c080050b135ec4803e0436b800180860fb5000038802a080a03900b0a4800a06d56000c608000c5043d7c80aa0800151075e80800aa3bc8400200234ec01e06472c4025c080238f06fe04807e08004cd067458805a08004c100459c8012080023b12fd20806e080103f00f2b4808208009a90030008006080a26b0005ac806819afe4016244ed2000de01c51c00a01dac3c01b2084e38500020080040800be1001c388044080bb09000190801c0804465000a6880480800cf10a309880260800257223de4801e094088b0000208174390ff80258031bc800340800f29600c60803e8af86c001c080e22b00441c806c,
  0x8031c7001c40802a0439f4003415c39c00080800aab2b31e48078080085907f8648018035374002e3b82d800aa0801525010acc803408354a70002dc8152309508000a9dea2c001408050770020bc800c08016f700605c80ba0801bd90036708018082a3c7000620819c0800053057d9883440800617009e2080c02324200066080c0ef002ad48010a682f400720800b11a747508012080ffa7000dbc8030377904001e08012710be9b0800203a694001c0800d8104572c809e03990800d6086e4490000fc80c808002e3006434803a0324d8002601cb8c006a08005ad0032b8804208003fb00729c80fc080008301d3048038080060d0111f480163444f000b602c4dc008420af2c004c080044f032514806208002ab078ee08448080141b0104d080360800a8199534c8038080007f0271f480060801645037988803c91307000669fe6cc001c080022d015054800c3ebe540006,
  0x81a8cf0000fc80f2080064100836880284fd8c8001ea2402c000e0c0b90000a08053810005948006080aee5000870800e0d07ec0004080090506e2748014080010f298dcc806404a1cc00420800b7b013278812c028a40019a7f168400ee08003552f31f0821e080030100bc5480820804c6101005080f6080247d03942c80bc08015c10010ac814a0800989149d98819e86eef4001e25450000100b66a0007201c7f4002a0803497032da8806208003a9006df4800c08000a7024db48058080416b0004a4807e08005650358208078080066532841080c2080045d0066f480240818c7d0022848046080891b001668800c08000c7014640823c8139380028080074f02de58801a034dfc001008026150019ec806e0800e7d006848802801a268031a0803df300b6b4804c0800eb70035dc829a12847800a257a0ec00d2ddf0d0001a02b484004805512c001e124c1000a8,
  0x4cd4a8001a01d74400060800241569db8800a0587c4007808f25c000e06660800048382c0006601f854002c08c90c02ac0802e9d07e08c80580801d9502d6548030080041900edb4800626c628002408001d3048c6080200808eff000b6080a801c93000a8080038b014200802218a50c003007e9b4003c0806a93017d548012080018d08005a7010d41007e0807a57000eac808ace85f00156087c72d00014480320340a0006c080467f000d588060080044f4a66d8813c0800fb50355b0803808001011a626080ca589a64001403fd1c0088080a11b0023c480367639f8000217944c00a66111d8015c080ca55000ba08042020fc4001404bbe4002e2f80c800025b186c005a08000673271a080c00849a0018c0800eb70012e8824608043070127e48192032c3800c60f478400b46c6e2c005288f7400072,
  0x808acb0016bc801408f1c1f00001483f0080015b03985c806a18b178000e09ca34000603f4f0004c080016f0190c8800c0802513000f608012030f84006c080033b00a8b4801a084d98f00007080180800e170078408018087962d000170801c168ac8006605a57c010e080d0e70003f0801208004a30408e480c6080b495000240801a080096b042f44805e080340f001e30803e080011b00c9a481180800dab0aad84831e0800b890029e88038d28a58002802353800424927bc006c0e3dfc017456ee240168082818f0001a4824c181fa400020833d8001e080047f00ddcc80400a6150500000c801ed3ce00000e08007b501ae9c80640800e5d0d0284803209cb98001008000df0800185052579002c08003b300e8c080366187ac001e4dcf9800421d2ae4000608008dd1bac588012080042500412c8034038ba400808793ec01c208006ad19dbe8806c080d58b000be0837c,
  0x817e570001a4818e0802c59010c58837e080da8d003cbc80b48a920c008e08002ef02b42880426ebc5c002c04a2ac00dc088c8550000e48006118ed80044be6af0002808006d31ab0e08096080089b04fbe48072208ad0002001d53000040801dd70058f88020090ced100002880580806f3d009b888068042b980058b637a8003257d654004008033c10783548078082ca1d00009c8036080071f0085f880024b2314004e09341c100003880c4080004909acb0827c080c17b0048a88188080133702b74880f65f249c00de3b9980008e10e84c01386db2c4002c01b37c00060800e5d0346f08058080004f487f208008080035f27547080940800313235e18805a707c4c010e081f8ef00049880ce08041ab0081a4806c019f94002e3e2ae8007408009351b35e0800408ff42d00001880840800607413bb08026622ea401fe9c1f18018a18465c0030,
  0x863b9f0000ac800a0801f0f002ad880600804a0300d698805a07f614005c080030103b07480360805789002650803608001df0169c4803407f65c000c080332b004cbc8096080174101c2d8800c82c3e0004e44f94c002408026690014ac8006094fb000082fc960007603843c012006fbf4002c080d5c003a0fd90800860ec0e4002e0803b030065408008c793d0005ea57d94003e248a0801120a8d1405be15c3d8000e13948400249539bc008e02c718000e369134000a080043f00f858818c08003ad61d550801e1b11c4004408009250d1e5480240cb60c005a06f55000407c2ed00006081402100108c80260a0f28100000880840800f43002810801c0804a8f000d08800208098410002a480120802ae309c17080100c9870000e041dec00300801b2500222480c008027730028cc80960851479000098812a,
  0x83d4cf0000c080c61021ec0054080570700537c800608002f900ac8080140f5e88002208005ad41604c809e0812dd3000688825008317210006a8807408000e5131050800a0aa6f4001e5325000002037bbc0028d104240012080661d020238800e0805071002ce480180813b6d000a6c80160806f7d01d97080360805cf9002e74800603478800720c648c000e080581500047880100800f6706d638801a33c6740094080029501329c84260800ae7045330829c080297508684880043612900032212f2c0006080080f5701a0808e4e9abc0020080160906c16c807808b122100005c800a080030501c8c0803808011ef014f9080180e68600064080010d03bbf88044b4bd10004e79c5040064039b1c0006584820002408008270741a8805a0800065030a5c807208000c5020280801e091f3d500002480420b16c0001401a608030c08000c706e78086309daf200012,
  0xd22c2c008e0801b65000ac8800e0800d690031cc802808031ed0007148072082cdd30005b881c80800883002178802603f0140042080c92f002b5880163a6d94008c023dac00120800cbb003910801808170e700062080a80278300030029b1001308f3bb0052808000970f9cc08044135178004608030d102fdb48032028e3800220324fc00180800269080033700d1ad00140808fc9005cb4802403ce6c00821318e000147fd3a80010080069d049cc8800e080486b00273480600800b03199394808208001df07a058802018e488006008576b90000e8801608004071715c480da080d375001d488048080189b0f4bc8810eb83c9c000a01b3780026082ae05000254808e08000e908000f10211b10018080026b01f8008114034e180020087086b000038802a0813f070000c4807c09c4ec0068080088319e60481e608023c9001030839c78b46800460804c0d001fd4802a08005e7176d78806c,
  0x8305050001d48056080049306066880461ec69c000608059210044a0800e0393ac003c085301700029c8082080049d0481088050029188005a0bf45c000c08000538bb2e480ca4b0b88002424714000140804b77001b38802e08008a503a134801e08001070148808038b2d590003ccdca08002808020ef02794880140801fe70cd960801c08004812101f880fc0bfa9000089bbba00172080146f029a0c803e080047f454480801c0809517000228802a087db5700012c80e40e046c004a031ef8004208176030001ac80344034f4002a08040df030948801e080040906f2c480ce08064c700088080240ce318005e0211440038028994004211dfc8000a0800f4d534d14822e16f03800cc0828337000180830e02d4040040080018d10586480d803f09c003c20e4040060572f4c005c0b14c4003408038c5049bb4802608004253970f08006,
  0x80092f0058c0804e0800223036ae4800a0800151071cd080780ebfe0003e0219440022080016f078de080900800e2701344080200810f3300280081720807e050137f4800e602f0000360800251091d148046936af80036036da400de0551a0000e080004704a65c807231652000663194b40004656d0c00425611f8002408010c1012fc0826c08071f500638880c03c4b68008e080354100f09c8144103134007a0950b0012008011fb050e7080600827e53000130802808000251a2b0080361eb46c0014080023302881480341390d40044081d42b00043c8082064a58001e3ae444016e06dfe000e60817f4b0005fc8102213df0011e0804ded00108c805a080002f0b7d208066081573d00021c80322c33f000340677580008080105101be688072725df40058080c5950027e4805a080008b08002f5108bd1050c15d4f801f20dc2dc0028,
  0x8006ad002e3c80460e5608004e080045d0059c4833203f838002a92476c00760802f5701a6e8803e08094a500490c8016081209b00021080265f9b3c002230fa800038cb0570033c0800e3b5863b8817208039af00df2c801a0800a210fc980800a01f50c003808009d917ed8c803c0800ab500ff14805408026f500136c804c040ca400d408028db000644801c08022ed001af4801e080025f307668800e08005f30118fc801c0804b1303e67c800c080517901404c80444de68400300800d010158248016080249b006a08807a4ad6bc00241a359c002808007092c309481c208246290009d883e032b71800063b2cb4004008000a30558248044c1b31c0022184380005009147b7000020801c10abc8000239ab1c03640f3d14001a5ff00800220800b7b038afc80060807de90083288096d0635c003808001f70cdd1480180808a2300b33c80240929240042,
  0xf609002004becf0006a0800c7309371480064e86100092080204d073dd48334084381700003c804a02b03000460812a510005948054080046900bf4c8014080142f24a8a4800a62b4a0007a080059305d64c802264d8f8001a080026b0a981c81e40800b8927b8bc8018080065b002f7c805a08082930092e881aa43fc2c00620203b0000a080050bb39154805a0808411000288801a493c1c000601b898001c852cf0003c08239110000a880260800c2f001b1c80d2254c4801c005ca1802480bc378001608004930474e4805408066c500044480841a5eb400680264340216080010d0b0ce082e608006fb06741c800c0822c5b0002c480140802b97000d64803aad44e00014080401b03ad68803c08000e5035c008018080c07d0092b0801c080032b05d7f8803c2926e0004e0800623bb281c80663d6728000616584c00600800bcb001a4c80ec11d58c0048,
  0x8016d901d458801c0800337006ba0803008040db01ba80805c0802e25000ab880ee08076db006aa480680800761101b3c807e08001e71990608066073e5c003008ed58100001480be0800355004e488018080013946585880540802ecd0047a08020089260001808007cd0038b081ae38c814002c0b0044017408031c700cc74834c027da400b00803d9d04e64c8064080043f3f260480320812239000190808238d54c005a08031ff0059888062080296f01063c803c08080a5000b5c800402c79c002457738c00361dea400008055af0003a09fdec000601a25000060800815011cc48084072c0c006e080036d00754082ec080665b00eda88020080170f00eb58803a080441700173480480282cc0042b891a0005ad5954c00602c7264000e0fb350000a08007cd005f4c800208016b5007cd880cc6fb420001834f73000280853d070002a080020843c9f0000648046,
  0x82a52300008080060805a4d01147c803a080004711c70080140818e83000418802203c93c00440800bcf002b34802a0801bf7003ec8800a08021b3000864803c3292d4009e08cd05b000050800a080024101ac3480bc03bbc400521296c0000c096eaa3000018800c1b0390001e08dbb0900006c804a08032b300bbc0804c0801f91002898809208019b105a7e4803a1a5ad000986fa2200016085082d0000cc8098080370702e934803a029bb00048052b000204213f18019e080571f002fc4819e0815d25000a80820a080025f7bf0fc80140380cc00040488940044080de0b003e8c803004040c003608007ed046ee8804e080ce510075f4801e08048b90003d0800608020c5000a2480463c079800fc08000d3064c8082460cbbd4001a3e2dc00024441f9800dc0414c00018601fb000200801a3f0043d0803609204c900004c80122e72c001900341a001c4,
  0x80ec4d0016f0801001e75000300a8630009e0c0e2c00040800a8107581c80080f674c001c082af010001a48050081a47900053c80be080138106b5f88002080233300584c806c0805585015874801e08005090381d080520800c6d00831c80604cc704004a08043a9002278804c080064100486080b66d3bac001608000c5042a08802a080348b03ce1c800616ff08000220083400160836985000768826c032de003f603cbb401da080006104964081b01042a000220804ed70039fc80421fc39800065ac6840036087486d00006080060808cc50057e480620802051004fd08006080c3d1000d64800a04f2f0000808004ff06f6a0800a0800371059dcc8066080100f00804080240820a550009d880500805c6f01da38801602c9dc001a0d9168000c0813621000460805e080040900840c80420805aa100cc60809ec1373c0004352d9401980808551003b4c82ba080130d01ebf8845c,
  0x804f91029e7880303fd5080082080241703ed54805408010910041048084080316706711c800e084b385000248813c39c5a00030073980003c07baf8020008a08fd00003882d6238624036a1fe8880078022518000e0801025022cc4802e08004a90f07e0803808f3e3900005080b80801d7d14e8c08006080048b00b0f4801e073ed8002c08009ef038d2080300801997005a4080280802e19000570804e2550e4002c0e7a9c003a2a1878007a18aad4002408000c508000df039b0d002a0814add001918811808013d903c588800c080043f0dbdb081a402443800860239d4011a08007cf0d41e88018081a857000c88802403133000180da180003a7fd22c001e080024b57c570806008007f7004f50807205fd6c017c04f08401cc559584025a0a0c2800a60806a37005e74808601cc90002e080008301edd4806201c850007c01e5b80164,
  0x8130690037788064080035913af10802008eaf001000809073011250801a1260ac001c176304001a082a259000530813c3789d8001e3bb02c002408005f344bbb4823c0886fc00be04f5c00308051710025808008290ba88080160800cf70db98480320800641041410801608001750800337024c3d00260dcb6800360f29d4001204098800ca08440ef0002c480060802e7900ab18800208002bd06ff1c80160f8da8005a080beb500462c800633a7e8005408866fb000090802c082012b000c28805a080222100a0248106080008b08001192707690098031898001c0807b5f000870888e080789700099c804408e318b00002c800a08276010000d880600b7cd80008080159109749880280820aa9000318801e0800a2104eccc80781e6084000808019ed01b6ac80120800925018788800608028f700368c8004080401b010df4803804d55400420800e9501f270803408002f50088f880560800f4300bd1c802a,
  0x961fd0034208000591c9afc8064b8e834000209aa6001800800a8b971020843208000e50126dc8016080003d080004f2c9431006cab9408004208005990029c480120e40f0001439f3b8000a080040904b8dc80380ca67130000048022080010f080015d0cf72100300a08c00012d515cc000e6c4f0000520790bc00fe0802ff901e220821602efb4017e08ca3bd00001880422ff5bc002a08041930052e0802608000e90133948028080003d13ac7c8020032bac002e993708009c0810a030015f0807e080006d08005ad02970d000e0803aeb0074d880280804f850012d8813a08363a10004ac806608010f3003c2880ee080cd3d00024c8014081241b0000ec80d608af63700001881040807c6700647082ec03301802b4b01dd0000c42c0f800962c1554003a080d355004188810e11279400266c1970003c0929c800640800115080038b034351000208005b30050a4804e080007f0338b0803c,
  0x80605f0006a8842e075424033c082a9f700008c800a08001190bb170804808009710048c0801213059c000811a0ac006611774000c00cc14000241cb83800280b61d8001811308800200816cc7000db880540e4b3000040922f800b6085844d0000748046130ad00038080188f001ae08004080074b0096d8801408001912eb730800a249abc00540800a9705403c804806a20c02060e24f8022c08008f50087c0816203efac00663bff100258080063d28d70081bc080120d005778807e08001df276d5c800e0805341001b5080065569640030080364f00070480640810d9b0001ec800eba34600010100006b3e4300800e11be74008e4abd58001a2a315400040801c8b00363c801408038e300844c8006308108005e2268e4004a080f241002f688004080074f22d4008006080244100176480380810843000bfc801e08019b50025d8812c,
  0xc6d02c003e316ad8006c023e600036a15c5400060807e350099e88022ccd824002c0340cc000a066d38000c0800883180f60800e08001af080025902a07d001e064fe80022080011503f114808c51637c006a01a3580042190e24001818ffb4000e08116f50033c8801608012bf04b5dc8018028a34006c081ab6f000d2c802a080bd1700018080308ecfe0008a2240ac0278080032b0064e483540800503003844801cd9260c0042084fc030001088020729f980058081ac95002028803e080a76b00062c80340800ce30296ac8026080102b04b7a88082080046308007510068c501520322f00010096798d000030801807b1e0003608001a304e3248026d6b0c8003c18ce5000180890f71000040801c82db08001e08004250074dc8006080044f2e3a40801e08008ef002a0c8006081307f00010880440818f35002650802408019a9000a58805a080386f00232c805e,
  0x35bdb0013808043b50101c080540800e750063c88060080b5ed001c5880760800065054a8c8012696c48008a08061e10049ec802c01a534002a08001611b3fb8809a08003f5003d5c81f47b5234003c38bce40022296b5000de08000891d3d0c844c0f8d34008208000e908001190ff2b9001e0800e57001f5c802443c434001e08022910fe808802a0800d8500342c800208002392800c080cc08d788002e8b764c008c081ff1b00016c818a87a8600020046be0002829be90007202a99c006c13e66c00f808150010029a4803a08002770c4a10804ad7e6ac001e03c6a00006bd4fdc00040800503080092b0039b5013409289c019830a274047e08251dd0000d88042087dbc00241f799400140804549000e74800a0802e250476d0803cc02178000e2e1a4c002e0801237357000804a084488d00025c809a08021f1004c988054080ea89000b10804e,
  0xb07f1400be026b50000603a6440006080076d0040c880243817b0001e092302500003c800c0800067056ea4810220ce9800d408006a1069fd0805a080f25f000f5c8034080031d09b97c836e08324e30006f8806c0800bb701ec8080fa082ec85000294800e0800529022990816c08217130003d8809c08001c10c1620802401fc98000c0800d0113cb00802a33cedc000e08145ed0000b0802a0b3ca40052019ff800661deac400d808039b3013524807a0800ae527e07880424286a4001e0815a4b002db88096027eec002a20d2a8001e1343a406e2080010d0416888006080252700221480360808f65008c7080201bf7f0003605a304007808002f900734c801008103e50006b480081775ec00120800df311a580800a0214bc00180800ed504119c804a080c27d009578802e080ab5b001764805a6a3008002408009590d9ad080b638e28c001008018ad0501e4804a,
  0x811bc30002c0806a36ac2c0020,
]

theorem S0 : RSFrame.seg 52999660000000 52999660997540 0x410400000110500114000114101041414410455410554514454500115555050055554410514404104545551044411555451555555555511551451555555451451511555455555551451415514455554550554455455555555451451555455455555555451451551555455451551551555455555555551555451555551455455555555555515555455451555555551455555555555555450555555555555455555551555555455555455551555451555555555555555555551555555454555551555555555555551455555555555555555555455555551555555455555555555555555555551455555455551555555511455555555555555455555555455555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555455555555555555555555555515555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999659991808 0x0 D0 7549 = true := by decide +kernel

theorem F : RSFrame.finOK 52999660000000 52999661000000 52999660997540 0x410400000110500114000114101041414410455410554514454500115555050055554410514404104545551044411555451555555555511551451555555451451511555455555551451415514455554550554455455555555451451555455455555555451451551555455451551551555455555555551555451555551455455555555555515555455451555555551455555555555555450555555555555455555551555555455555455551555451555555555555555555551555555454555551555555555555551455555555555555555555455555551555555455555555555555555555551455555455551555555511455555555555555455555555455555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555455555555555555555555555515555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999660 * 1000000 ≤ n → n < 52999661 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999660000000 52999659991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999660 <= b) (hhi : b < 52999661) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999660 52999661 RSData.cov b hb hlo hhi
