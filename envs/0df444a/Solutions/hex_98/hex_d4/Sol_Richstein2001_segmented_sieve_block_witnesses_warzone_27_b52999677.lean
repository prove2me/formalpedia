-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999677
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:07.443375+00:00
-- url     : https://prove2.me/submissions/2fe0dccf-ac84-4b91-a85f-6baa40e0bf2d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999677. Every even n in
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
  0x80006b08000b547cf35001402344c009a3ecd48002413e480026a0800f31000fe482a803d5d4000a0810dff000fd88032062ccc007e0959c801d4ab7940010206fff4018608000e503d270801e08057c500bcfc801608019db005f58800c5dc3f000060841dd70000b4807a08059b1009d908028bdbe20004e08000831e486c800e08011c5293468801024b8c800262a233c00040800641038214802a080015b1420e080500800a630ab44080ba080186720b1ec84ea08003f100571883b0080238f00bcf88034030a5000900800827118ad080382d7f60001e080062b03d03c80580803c11008a9c800608021490015d8800eb5073c0048033704000a4b9eb8000641a654000e744440000402f26800200811501003598800c02eb2000700800c0b2abb80803c5ae0580032086ed8f00002c80060801d39004538800a08136790006548068605c2c161e,
  0x10db60000a474f840060239eec000e08002817a027080600f97d0010e01b76c000a4da900000c03c9d80032080094f0275ec80a2038bc000100310e000540802813003918807e29ada4006008002d7d89bdc8012080015101e0488060294cd80002096a1a3000014801e08285f70000c883de17f87c010e0810e1d00014081441ef098012a0de36c003c36c5c4002a0800133277848800e08c866500001c80a66b42100012037e54001e085f9cf000030800c08001990357d88060080c0470003488014080017f0d2550800a13fb3c00540801297001a3481040c3854012a08186d9000c78807408009ef02be50823a045094029e01aca0006e0807d1d00172c804208032350113c0802208055e700f14480060eb17000240801a87002328806808167350001d8801c0641a0000808021af0064f0805a0497b400ae082892d000080802e,
  0x7c114800140800cbb002e30801cc6a548003c080001308000171f6081008c08005d5004088803a08002a507dacc80480800acf1d3184800208000710417a0809409c1080144048b1002349fa3c800980460280016080051700aa1c800605f5e0001e2ed184002008cdd23000014802adc45f0001c73de0800322cddb4003601d7e8007c08004190800623003db1046a080411500092c801002bc44000621d770002a08005b311bfbc805a0809017002448805c01d4b0009a026f040002155a6800400800d010026b88026083984700011c80961220e00138080f99d003850802e080187d099e94823c080208906cac48016080349d00a650808ac6270c00140803aa904745c801e07a45800460d6b0c00023c5a8800120ebf5400240800119364f6480820803be10301688114078ed001820a42cc041e036ed0006808002870274008090,
  0x8c99480022402f9c01b8080202900988c81f2080445100059080ca0800f430011c4806e4364e0008a080006d08001754fb9450136080119b0013e08042080e0170005c4815008001251fc5b4803201a2b800220803c6b012834801a08000491c9e20806c048cf8005a4c585c0028022ddc005a0800025080006512585100120816d8d0000b4800c0b86440026084b14900011880ae01a1d400400a454400b608014b7001180829e04c914013a1682f0006c56bdf8003a08004550079a4801208001c9062a60803c2feed80014122ec0001808021dd0013f0802a08003fd018ebc803008000716a337c8336080042d01109082040824499000848801207fad40004080413300942c800c0228cc0036034db8000c12d0e000666dc0440050a12bdc000c080064904fe048094080acd90005ac83c203feb0008a080215b008f2c803a08001e7009ee8800c061dd0003c,
  0x803fd30005c480500800fa30035ec81503a662401060d41c0022808021350007b081b65e90d4022e3d5fa8027c080410b0011708026080a56d00950c8066080274d003e98802408005ab009a108016daa75c002405c85c0006907530006802158000342b0728001430d8b0000c0ea1e8004e08001cf080020901534d004808017b300835c803006a0cc001850650c005408000c7080010f0f6365000c0664cc003404cddc0146b3ebc802a00e2568003c73cdf0001e113b04003408005151a0e5c8012080033db5add8800808000a3047ca88046031e540072080001d08000830b92c900b403090000060d106402e46847fc002818b9f4002005bedc0090080021d17e3fc801808053450331f480400aa124002a08001854663f8801808023a7001968803e87fc44004e1be05000f0a21e1000ac02d70800c8,
  0x8008bd0413dc81a00800175011614807c0552cc0006080092f3f4ef08080081a44f001a508046992a6c0008036b3c003008151450003148016bdd1e80014081e1cd000320802203651c004e01e600003835459000282e95c000d215f4ec001e0802363002160802a0215ac003e080010106281080760800c89043cec803c0806c35010e3c80080805c1d0014e4800c01f07c00cc081f96300031c800678e7e0009a034b3c00bc12845c01c008032c902bb9c80fe01a31800b408006534e1a908040080063d120c9080f6080038f0161048302603b600054080024161e8088004083322900051080c80804333000b608198c6b83000347154b800061544040038658234003609099df00002080340bd3a800020801bd7019e3480340803fdd0124ec805a02adf8005608003f500eca4800aa647a800361c383c001a080006d08005f30379d90016,
  0x8002c501224c80540800191080026900c9b5000c08072c700021c800c0503040026025558001c08000b3084480802a08005abcbbefc8048080203304d40c802a093888001208b7dc005a0a371000200ca5100042237f440018089f59b00004c80d0095fac00621563c8034639d6bc001e080010f0a011080140802f75004298809a043e24005a081fef7001140800c032e68010a080058100943480c60ae07f3000008834809fde8000c3967a0000a0800083052ecc803c08000e508008050125ad000e08000250dc058804608006a102a054803673a340001e08002a1018234802a08000e30800101019d71006208004a33ea0f4800caab07c002808001df8f15c4801808001c900f1148006080026908002d70090d900540a2d200006080005908002f90330550054082a9f700008480540803a2b0007d4800e081edf9000458801c126330008c2074e801564a0b0c0076388ec003e65d083c0280,
  0xcdd60008a0811a3d002c3c80100ad4b4000608000df199320806008169fd0001e080e0080003b0fdfa08010080002f0800061050dc100cc552708003004c3c800480806c9b004de880504d0638007c65f460006e07672c06b201ef60002a081237100057c807808020c30008f4801a074518001208090fd00a3f480189b4904001008025cd0b3bbc802402b434004208000650271c8809808008dd003758803a08000b508000ef01aff5008008003c783bbbc80100800f53001e0c809e1039b8003408015c105f04080320801ec50033bc804608015cd050f708050124270002e08001cd00b61c801808403870000848014080b41300439c800a08158690003a88012080134f0307d480c00583d4000608006d9650658808607eb8404de0854ef30000f0802008000e502d8b0808ed374cc00440802159007f7c81c00800251011cc4800e3d567001680eb720019808015c50bd7708030246df0009a,
  0x76fdf4003e08007b5205a38800c178930000408024f50376988138082848013a08015651591dc83f6080330703296881360804f870026f4802c080275301611480ac2cd1740012b15d48000604fe9c000e08002a1031490803001a95000040af21800a80800709027c48807408010a52aaf10804690eb5c0020080cc4100062c803473f704007e080016f0a7520801a0b855af00000480280800047080006b044eed00c8080b7d30002248058080010108005d102d1d50006086841f000030800c02ce980018469ab800140800e3b37f76080120d66f4008802c37c008c08002f5283e34808e080fef3001f68840408045310003d0804258162400283fe22c007e027f60001808005ab010fb08038080004f394040804812ab7001f608e8cc000e08002d705e05880366f4024013808003df921a3c803a08004cf003dc880020216ac00229fe1f000020835d8f0002bc8036,
  0x8000d367e480801408006bb013c788012081f8c7000f7c80820b535000740806d5d010448803405136000a40838a73000568801209993f900001c80460800abd0e6778801ea86ec4020008001cf02bdbc81d20800a7f4fdd7880840800a75009f0080600805c75001ec0806003ac80003208020770a97ec80303e68c40034080d0c10001ec800e080a5e3005338808408001a3ae1c3080c07c68b0032a2b4cbc014a263cf800420ec044000a510b100038080b25b0002c08004081023d00028880360aa5bc00920fc928002a0801d4b0097f48028aa34e40044080511700577480100b31e4001808004e101803c80360e9640003c0800b65002c28801e0817a7d00243c80a2080510d00226881040803d2d03d6c080280804e190008d08114080130d002418800e2cd3bc0178090bf9b00003c801e080000d1588808014080205f0012e8800a084e23f0003fc80ea08000c706813080ae080082300c99c8048,
  0x197970005608007b500f59c806c08010730091cc80520881cf500013880240805d650003c0805a080044f02315480a229f50800661b9e94000804760c000a01b9a8006208021970030ac803001a62c002855851c00c00800e5d0164048044080144d10b2fc80ccd5478c01a2214080022e0800443036b7c80cc132da400fc064074010a0800061080017567b881004017fd00001a08005db04b24480042dbdfc001a154eb0003a0802a1300c57c8132051d08002608039a700d3348012255d780078038b58010c0b6c4000720345cc00ec0807dbd0014748018aabc6c002a5dcd00001208d4e400060800a6300cd70803c0ab898002e08004fd00935480140c64e69000004800a08003e508004630093c104d408020c500d728803c57fc60002c0b0087b0000088006193a84001e0803775000500800c0808f150004b8800a079434002a,
  0x28788007e0804a1d00678c8006039a50002c080016750f0988024080259f05aa70800401a3b800a401e340007890c89000280f7980019ada33a402ce080002b08000e50bf6d10078080001f080005908b741001e080003b08000d31038e501084e7c14005008006a12e3e1c81180802e25004e9c838a0820e330000f0807808033d30027608020033e2000521e3f24000ecbd1600010020e80002c0805149008a5880820429fc002008005aba9d86480360800199159088807e080574d00193c8058082a2090005048002080085118bd98800a0804b49002c4c803e0800f070022488070059ec800bc0802849006aa081aa08001f308002dd02c315003408002870a6a0480681f143401867fc6d8001008001b1080028d012b89007a084dd6100007c826a080191b004e208270dc6d80002209c4b3d00000c8036cb77b000b4a3ea980030099d68000cc1edb0001e080195b05a7d4803c54e3340006,
  0xd71f4000c3b4a4c00c408009e302841c8150085b73b0000fc801a4933d800041b7c20003c74a1c8002608011c51067cc801c7652640080081aa410000bc801e544ac80114080004f154840812008003a906b18080fc080d29d000178815a0800097ccfdbc811074b70c000609f8959000008802802b218002c0808c3900040080a608013d913599c805408004bd031e9c801ab7baf8007c08011fb105ba0806e4e40c402bc20f8ec00b006740c000c9ed02c00b803d44c001e072d38006c086245f000030801226208c00f8bda10c0018541b94001c080132d01d8448044080434f00074c80f646e5e000780801f510020f0802e0ba48c00c6080031d0800419014e69011a0913c1d00003c81da98df6000500807967013cc0818008005a70356c082ac0817dc10001e880be021e7c000c086ad350000248032082b61b000a90801838ec400004,
  0x802417093960802420e06800c601e1ec005003056c002a0800f310086d88016080147101e39c803023f1540032082b4b90004d88046320244013808009fd01df7c80e69ab0e0003a0804e670024cc8366043da000083cf530033a0cdc14005a0292c80008080e40b00050880303574d80012d40674002e01a358001e71f45400120801763002e38801442c790000c080ae61000788805408025ab0029b08010110c70018e08032d106391c804801ba2400304ebd2c007e01c798002440c4c0001808004491100f0800c0fdd18006408000a30395d0815c081bbf90000a8802c23a8600028085cb000120800463010cd4800807c4e400600831c0d00052c804c293b140062082662d000080806608013930541b4804639613800180800257006408801a0801543003dcc80461b2f88018e082b7cf00011c80c0,
  0x3e574000e080002f0c1148800407f8c00048080003d162b1080320802a970038d486de01b3b001fe08000d30231648024081201d000404800c0800be1006d24803408023f3000e1c801e5d2f10001e01d364001e01f488004e0800f9500c68480180801181000f0c802c0c179c000c3325fc000a0800c950f09d8801207c5e40042080325900fc60800809f710003a091dac000c080142f000f6c802639eab80004231570005408003b909e32880de0f120c001402c1dc00220728a0001e080505300491480c80db8d400961b2e8803160539340060080160f03de3c80f008001e7210a5c83cc08100b5000a748026080022db9a7588054421f9000120801e6d00718c801e0802ccb004550800c12494800040800c730995108020136870002a080035b64e6a48006080217d000890802a292624000a080476f003048804408011a70049008010,
  0x800a6302f04c81c817ca54022813194c0180080a9b1000804800e035ff80022022f5c002a10c230004e08005e7016b54801a1e8bc000be08002590065348048021ad4000808000c7072d64801e0800ce302b028803608007eb2645b480c6080688700e830806cb74d68000c0800c5f080c008004080064d0166f8809c0800edb0281408002095801d00002c801e08029650a588080289bcd30001408000d3011668804802f4e8001e04c67c012c080177b0056fc81840870fc042292e6180250080286702827880745eda50001014097000da08968c00124c4708002a035b04000a8ba490002a080067f089d54804401dcec0016090855d00001880063ddc0400840938db70000248044082476700085c80b8087800b00002480f8081dc5d00016c801e0803d6f0004f08052080009d01db74801a080015100ee48800c172b80008811fc700006,
  0x8022250350f08004022c98004244187c010e080d4e7000198801e025e24006c0209640006293aa800201ed8680016083e8850003e4801420ec94002ed097b8000619d1fc0042080975b000bb8802a0805bfd002844802a6f2b20000e0882c3900003480be09a1e8016e08049df000e948044087c8cd00003486fa08016d9000c90801808006a3045e408060244e0000140b3d28000a0800883001a94802c663c8c003c08094b5000a9480344cffec002c366a04003408066eb0149c4801e2f69d0003c0800a670514c8807a080183b247694803c0800773009cec8012080059930ec388084100004905df808028080b6ef00015080028182ac000407665c00204cc8f400120801051020ec0800aa1c33400425438e800920829c0f0000648046c05aa80068080fd970022a8803008b82df0000988066085253100013481960406500156,
  0x8000b5038f10800608a065d00003c803201f5e0000aa3bf9c00140800277a47dc480780612c4005a080340103e4408012024ee4001010512c001e08017b3058ec080d809669001d408096fb008bf88216080002f080020b0d3b3d001208016a90106f88032080059301246c809a0800065075f00801408026350ceb88800a0800c952cd8c484d60807183000638802896dab8001e080057780790c80140803a6d01c7a4804c0802e6f00a7c48024080760300069c8060485f1c007808058ff00e484801e0524b8002a080b393000c84801a55f0d0000c080079d059f38804e036f6400540ca9f95000004802a08029bf003ee0803c080463d0031a8809608006411647c4801c04793401ac02f4f404a4080158f000cac800c080ce99002a1c8028067b2400120805a9500064880360bc9c4007a08021af0f6c8880ba080026901ce1c80e49bd6ac00364797b0001c080011b080027704d5f9002cb132c00078,
  0xa15798003a02affc002a080010f080011505a2d1003c0c703800aa02c81c004e55d708000a0810223002b1485a20835e87000050804615d704001e4f8dc8001e082110900021c802a08002ab8bd1a8801259aa740050083b8b1000064800c08185ff0001e480060801ab90452f080244f5608004e080038f080040701125500060800b8901b860803408004a90b29f880480c90d80020047ee8006a07c95c00440b959cb000004808e0801efd11de108264080031dcc24a8801e8d243c00020827d8b0001888028bdcb88006e161f240010188ae4000e0801ff3010000806408010a302f9e8825e0800251077c7c8086050cf001a20a57dc700000c8012080089f00ef8880680242d800120fcc2c001208004cf0bbfd0801e21ba4c004008139db00144c80080800f6b02203c82ee03aec8007e0465bc00d21b36c80016080c6eb00029480180e6ae4001e,
  0x17f460002c0dade801b00802fdb0231b881060f26940008080058110c37c80d6a95960006c610428001401b5e0026a073e740084ae7dfc000608010e70021b8804608002cf02c16c803808012710016ac807608009c704a37080487b8e80001808064850084f080420253d4001a0802627008bd882d40805147024a5080380806727000280803c763888004e057fd4000a0800827015498800c2e91400066080004f08003d1061aad0020080156b0072ac808a080ae71000220809c01acc800ac2c9d9002880802c17001f8080061e234c003208009d9660c708036041ccc028651967800bc091c7f7000020800a302fc400b6081cebf0016a080544d5a98000a0801297002cac803608002e3004ed8806c0e6be000304a15400006032ed400b0082df97000ba480c61981e8003606172c002e080009502a48080a40809f430015c88030,
  0x84263c00ea198560010e0803f79001f9c833004a9fc000a83d6f000300800c7700e9d0800e6d9b7c01ce357278031e08000a708007e101972d0028cbd2f4008a159528006c080042d063000802c057608003a0869d6300012c800c08003fb0038c4800c080020942074480309e4fcc000c2850cc0026d2614000120800125080035b03d9b500044a89ec002429a32400ae23c5b000240802d9d0878e8802a08003e558feb480660800e875a49388030760308002608053ef0020e4804e08082c7003640807c0803457019f988056080e1c10011d4801e080006502642080a608034f100f51c81b609d87ed000018812004a268037a0c6df400660b677bd000008808808012232c7ee880060c61a4001208002f508004eb00bd79003c030bd0002a3a4754026644dbb00022080083301a40c8002080002f0afee8802e085822b00003c806e2b6f100054085bb9d0000388064,
  0x2ecaf4001e08020290a059080f85df5c00064081394f0008e880261f98f4000407e6b400440841ac006c08002cf04af3c801602e9c8006c08156d700054084800800167080038f00fb410026640f4c002a1270a0005208035510127d4801a0d6648001e0af66400a00947ac00064b39c000080e8390006c080033700f3e882a0080017b0cacb8804608000c501cefc80ce08015cd006ad0809c41c6d800064149ac00dc080f0c50001a4800c080047f010d94805c080570500e4a48022080134f0020a080ae02e79400300800aab68c43c80ea12e6d003d8023a600024082a49700031880069231b4002c04183c0012080094d002630802a08003e544be7480240800d8b016c9c801e01ce5800a20803835050d7c8024094f640006616120002e080de4f000564801e7c52b800301a2c38000c080b8070004b0801e0213cc0050,
  0x93a980005651e9ec004801bd9c0058763d4c006808001cf050fe480300837421000274802a082acc70000b080400de510006e05b4540004082e7290006e4808c0800281080033d0067cd001e0801aff0009c8804e09fac400c65d7ed000ac080019916e5b8803202d88405082293bc00480472d400680778cc005402194c0006c619f0001c155238007e080079f011064801e0803dab0442e08014080038b0177e8801e080268101d32c800619d3b00012090e44000a09e238005a0ae0fc009c08003e53c654c80a408093190016ac80280801a510b90ac803c350e5c0014058e6400160f79f8005427d140000c080490d001f688350080028100a47880c45bda000158038470019e538c6c0076080009575a5a8802a038f94007e08010a5002bc8800208000fb027bb4800404d49c00080826b6d00089c8028,
  0x8013d9006710802e0940d4000c0800d3f00159c804e080002f100fe0800e081f43500082c801c081a00500027c80200801b2f00302c807c08042850186cc801a080031d0800923005c2100461303ec03b6191368014a2bb3c400640944a27000024801a08018a7003d18801c0deae0002c0805eaf000c88802e080031d041a9c802a08020b9000d9880a80810661000108803c0804a8f0003f080b6b9855c00e4080013d0bf5c480d20802abb0005a8800c0800683003520803a19ffbc006e08014b7001d30802804a28000025179e401744559b40016b601a800420800167080030100b2d500c008006f100531c801208ebc000200800511012b00804c0804fff0012d8801e080cae500066c8056080f5db00038080e214597400480a157402460810d1b00282082d6080258d0014dc82b2100000710000495c733140660801655099d8c8008081f5d90000dc80122b11d0000c08006bb041258801e080036d02b69c800c08034690022ac8052,
  0x801afb08e14080060800fa70067a480601141440002b644d0000a080265309a0bc803c110e74005c0800679002dd48028080648d0098f48140078d540046a65990007e08044590005dc820c080926b000d9c802e0804a8900b9a0805008003c73ac3c08070080006b0344a080780803c4f000570818860ff2000dc08000bf699e5880aed028040318080003b06bb5c8020043b1c000601e5b0001808000b508001df0a4d2100240d9e2800c403b37000ba0f864c001408005a709610480120631d0003408050470008e8800808323c30002c88024080285d0033b0807c59662801280814477001b8882700b5948001008001990963d880360800283026ff4803e08034a5000fa08076089bf2f000024803e08001e703e8288090081177f002d0880dc0e3a6000544ceaf8003210fe9400108cc5d40008080276d0477ec805ada9fb00378080021d02be8080e808006a1006ab08020,
  0x8149b4002a02a2c0004e23e4ec001071c97c00200808a4900b6bc8016080009701e648803e083e0a700019c80dc023f1c004a0801069004b1080880800ab5027e408054059988009603837c00d2080007f08000a774c929008632218c008208a312d00001881d6037c34036c26b85c00720802417028010803408001a3008e3880120802467024864806e0800277a6de58800c12157000a8080009708000ef0563810010080202d01632080565dd6cc003ac82a4000380800e570080b080160800dbd097d4c800e080468d0376e8808808003593a1bc880b408001f3080067900cf3100a82f12400038080b8550002b0801c12be0801041b2030003a08010510d5cb4803e211d6000ac0802e930029e8803208b27ad00002c817a7ae2d005c40d7038000408009892d20a0806008061390004e0801a0801345002a748004ca9dac001a080bafd002e308022176bbc0086080226301e5608010,
  0x256d640048080026501b3b48014084fd4700006480360800161080021d015549002e1a870402ca08419ed0000488018080003b33cac880a4080ce2f00454080941b415800b40801b730053708018080002b08000c1105d81004a15de8c0028080005304e8ac802c06515c000c7073cc001208a2223000058801298501c001e085bc7b000028803c07d4b0000c08005151a81d8804c408180019406de08002a8a7b140396080067900e6f8801ea63334006018d34c0016080014b055d70804a9893cc0004a8d254002a3000003cdcbc0802a08002230148748056080092f10634080b408079cf0003b88046081c0c000237e628004e080100f0776cc807008001395c709c821608002a5bd98a0811c4049d800160803347002cc4806c08301250000e480a208000612b52a0813e080235300cd7480200937c400480801e25000ea4801608981a100004880320ac29400100d4ae40188,
  0x802987001c808002040394008ac9d9d80052080137b00a10480020804b07005540801c544728000c0af6b0008008030fb015c7080529ce4e4005a0807cdb004458800c080143b0f570080060800d8d01c41c80360800e570012d880380801b3b18a6288022083145d000144801e1e56e8001a04f2a4001e080e609000fc8801e3554bc006c08005ab003784836049953400780afe8c02b85f883402a0080bfe100150480ae027fc8003a1000013b10714801a09bb30003408016d90227b88014080051b0095608028080a6d500da70801808001f30f1f20803208017b30029248082080007f0acab8801212d86c0030080008324cf0c801803b9040024080782500756c80300dd64c00540a7701f00000c809c14b32c004208003fb1c83788018cf931800022432a400fa080018d022a10804e0802b9703f8ac81940c897f300000480121a781800a0748038022e,
  0x97b6fd00001480360800ae719236880063ffe440028a25bd40050026ffc0054dd28c4002208000c10f29d0802a080008902cc04803c061224006808001b121737c833a08000f1031b0080180e67f0002c08af675000038800c08025cd069e6080762eb17401e216fd50004858aba000640800b2d2f2f988146a334a40130ba9624012235dc58004c0801669006ff0806e0802c5700a42c80b40802a55011a7c80a6080044f03ab00801e03432c00243df5cc000c024f6c000211b6a0001c09b6280042d2405c00c8033c74005e218e6800020800f254eff44803a08010c1005ca0808459a0a8001e08552430000548074080a31f0001f4807221793001b62585cc04860806ddb0025a88018084667f000298800a02c064005a08007bb0392a080320946840076108bd0005a08008cb0059ac80960800f5902cfd080d8,
  0x5c20ec00d2880fe00120100001dd38d20811c08000ad016928808a0800191065d4c82140370a402301c141c0024087e151000164800c02c6b4003a03af380078695748005027a56802280801a2d098e18804e08065f30055ac802e7ba6e000060801fd30e42dc801802ff64001ecdb5e8002c08005279bacb081620800d790505ac811e080122b0062d0803602ec7400060800bb92a9348803e10057c004601bb700126370ee402d60d84c800320802c35005dd4801e18000117dcc38801809eb755000008802405bb80001e082808b0000648028046104002608049b5000ba880a008010510ddbc8806e82bdcc00d6020a60003008024a1000780800c080033d0be09881a408016330028e082100800175080072700d201000e0844e1f00032c80a80802ba300055c800608003a104f20880240801f97005cc08018b125d000180800581d072a0805a0831fcf00007480e4,
  0x8006bb08e814804008004bd024aec80444c853c0016c28ba8005a029c9400d84aa18c0002081ef6b000250801c518ad8008618539c005a0800cfb08b888811e1cbbdc000e0805675001ee0800a212c340006024cc00012081b34f000cb480ae07e2400050081949f00016080e4111458021c0800fad0132e0805808000ef12321082ae21b6e4011454941c00ac08005651440b4803041f76c000848dc0c000a08024430007b08006080120d00536480360cd5d8001802fbf80030080f223000438819408000df08001911d386101500811e4b0008c08028076c50004a82aa740010080154300fa14801e14be00004a697a24000a1b15d800240368d00018ab85e00030088380001a0803aa903acf4802e0800445004b90801e04aa3c003008001010117b48140081b48700010c807e085cc590000b8802a100008b035c1480a0,
  0x803ab70004f0801c17d70800480802d3b0279d8801aac1714005e08005116560b8813208000f1010c5c824603637800a208008f91cb3b4818e0d005802a00826c810000f880902d1b88004808612fd000028803023580800646845d0000c7648c800bc088f3c5000020806409084d300004880540fd7700014080a89700140880640800133025c8080fc0800bb7076b1880262abf24001008014b7058e0c80420800cb9003d08804ad0943c004855823c03700800259080035f00945d022802807400c60888e310000788008087631b000098802408000a708002a104cba10064035e68001208105cd00440480240cbc9400200de5e4005e08006fd4dfc7082ae08006836ba6ac80120800db70071308018080042d027980803c0f1268000608085e100045480ae080872b0012e0804650055c00da084706b0000a0801c080909d00aea8824e5a3334023208019330009d8800e080024b0a522c8060,
  0x81f295001794800208016eb1ad9e8803003bca8001008000fb0914b88044049960002a08bbd1d000074800401c9140002080254f000dc080401440c0004a13ee3c00b43c386c00641e696c000e080041b08e5a080580829f2f0000f083fe08003c7014dc4806022615c002a08022390037a08082302ba400180280a400a808039eb0004a4802601abd00016080c81d00306c800880ba24006c0805c33000b8480cc080146f0bbc54817803a3ec01140a1b7400620800989099cf880fc02461000226bfb74000e0800a570042b0806c9dcfd800045fdc900014d2b228005e56ced400660801f0f09a1a080a4080421f015e68837808032b7000838802e08003554c64ac801a08005990ae008802e09e0ac011a08003cb0050e8801ab39cd40048ac420c00400804fcf0293dc806808070f900070c80dc33852c002c0800e4b1c646c802a,
  0x1f904002429ce0c004e079370003a85bd4400c60818da5002250803808000ad080016743ff01004e0a4c5c02860803749001c38868c080303701fdc081120229bc001e536d600032ac17ec00187a2054000a362f88001a082da250006c4803408000df08001c104464d000e080004910808080180cc4f0000602db3c000a08002cf005f708032080674500029c80185538140100080040f08006ad0054b50006102ed0004e106914000c08010850015cc80500800f170c1f84801e7000002775ee8c0040800eed001038801a1a8cf4001c102b64009608288490002a0803c692c5801ce080836500030c8432082147f000b28805a082a8b10001148026071a880010036a08000e083b63f000074800a25dd780312081f09d00009c806e0800a7f374f7880540801a030215508010021ff000868ab65400100800f25005934800223cda0000c08009435d06f8802e,
  0x8012b515f830807208009e315346482c80800e09008b8c830695373002c00813ad7002110803008007b500f5f0800406fb28005608010bb002224800c0b0e0c00640845c91000084805a081ba0900154880260800101080018503ea1d003008001fd0128d48010080810d00063c8092080028313ac18800a080089b003084802065ae54004e080024b0067e8801234f8bc0042080013305630080220b0e2c000c08026270010a4803208006d9a846c0802a25b0c4005208006413ee4b88012080006d02519481e0080df1f004ecc857e30eb78019c0800c6108f7f0802a080521300126c803208008f50019e880240814ab300053080780801d230207408046080013d6f82148006082308d00058880080800e95002f1880100473e80006032e2c0014080103f002a4c805408000bf0c23fc802a4874480052a1fbec00060802467003798801a080065b0044cc804c080047f123d74800ec2c2f0000438ed880092c734bc0018,
  0x800d8b001adc80560bdb50001e1d3d1400f403f654001208001370da7188008521f4800b2c555cc04500deda400de0800233495e288018a6a988004208b5021000024801208000ad45f180800c0e3358000ecc59b4002a0ccda8001cb21940005c35699800360cf5cc00420800035045f388046080a8e5005c1c80260807243000ec0801e084326700013c802408004e10127e4813c0862d6b00012c82884aec5c000e088a7130000f88012080009501a3748048a7e5140060080078b061b1485340807c1900530c803618c910009a7f206c000e0800ae50f6f8080d20800c0b01054c801e0800d3d2a61a0800c0801b7f000d58801c080008b07ee708048035f400018080023b04d43080365078f4000208055b10040a0804c0800d0f009678800c053a90001210cd7c00360803eb90004e08036080152906609c80560800577053338806a0297fc0062,
  0x8011c3001698801a171c5c01740801271006eb481f84209f402b20800067080021d135d19003a08054b300642c8012080015d016bc0805c2800007348f08802e76d8a4004801dc040014080010f2b5b24800c02338c0016495330006c1d3f28015203ec2400900802f5700283480f61b19a800703e1ee800660800a615fd1bc800eb19be0001e1efb44004c140094008a024d0800480b2a280012080e3c900159c806c03adf4006808001010125448136040b30007408031610204b880be0801d2314ad5c83f00921b4006804bf94006421b1cc005a080010701ce608110053a8000e4081cfe5000268800608071870004548016080061f02aa80802c86d268001e080ddbf00089c805e01b2700020051c70008e08069470004d480bc0800713008ffc80de08cd23d000020807e0dcaa40040080038b6bbb0c8032080364d0022c08052,
  0x80680900c7e08026081f0690001c48024037a540040090561d000054800c080002b08004a313b1d5000608000e957ab48806e092a0401860800fe9059b0080de08017b900220c80ac01a91c00c808cb9c00120800fb31e3298805802f5f8006c08005db004d108126083215f000354812e08002f90098488130cd8ac802b20b0c4c000e0ae688004808050e3025a18801c0800641175620800c1956d80056080350908878480281a151c00020a521800d00c3bb80048124458029a08000a705eaf4800208034af000e60801e0800e6b002b84800c0802aeb037114802aad91580018088340b00015880780a0448000c082388d000500801e08003d7004a9c801801fc6c008a08011d7001880803c086001f00009880280804b59005178807e0803bcb01793481e6080022d038bb08032080e48f00011c803008020ed000844802e081ed63000450802c080061f039ec8800c089ce000468958cc00c6,
  0x1157a0001aa46e3c005e035910001e2a78fc001a080341900b0c08064035988006e0841cf900016c80481872d4002a080919900239880f608036af000d2480c4b727540734086c7130000ec800c02830c0018317ad40042033a90005808d420002c096148001c0803d1b03a2f080500800fa304709080700802a970cc3f08006080909b0001d480321002e0004046e8a00134035278002a99515c000669e7f8004805ead8000a08013bb02f904800e0804b3b000328800a03464400ce020288003a08086c500129c80c00801b3b00a8fc808a080e200038024470004608014213358a4826c18f89c0130080775900ca2c81040800d5502020482f208000fb01218080500d74e0002802acf00044a5d1d8000a08010c9042144800808028d9003544802a7384d0000a0301ec006c0800ddb00fd8c8042,
  0x8256010002c4802608000a71333c080b20801a2d0039e4803214dea8004808018fd005768801c08000592d6270802a11ba94006e0a3f000006751a540022081066d000390800ca46c880006080281f00b5a4803c08037f700173480cc080022d00d4ac80300802417000fe4803201f35800a8036e98001608000ad08001b10f114d00084852c40022026928001a0a913c00341ba734002408000891046dc800e8fbbb800a6166a7c009c08059f3000444801801f8b4012208279cb0000b080162d542401a6080011503f5a8853e6968040030080e70d0003cc80060e87700074080244100d5888010d5c618002c08084470002908028daa120002c2b4f3800a2c25a2401a202c70000d403f3b8000a02196c002c08098c9000f5c803608000ad055d80804008017e90fa200805c4ba82800400800b2d0d33c8804208047e100ed248012,
  0x8003a10076308016173a9c004208188cf0007808018082208500063080260801337002d94800c08016a9008554802e080f48b00159080362bd31c00180802bf900bdcc804adb1ae0001208000c1013e5c800401e27c00180800281080028d00ef9500d80801a4d000e0480301a7414003e083acf10001e8804c6f86a001b008001c9342180875e02c7bc004834cde400160378a8000c0800f310023d080081b14200048b82190003a05e044001e3e29e0003008000491683c0801803621000ba080013305dffc80260a17b00006080aee300022480242ac13c005e0800e71003b40802408013432a1728800206516400d037a67c0020080156703e804800c0b92ac002408016c30d433c801208053ef036850802408176e3001328804c081767d00249080c60800b15096324803e080c3e900269880cc080ee2100071082580807dbd0130a0802e1b7ca4056c08005d1235fe48010,
  0x1a878004208004cf08007eb0050d50018ca409c0048082a14002a080022d012fe080ca08db4e7000024804e0895b9300003081e210be9c001003b31c079842ae540042080060720e6f88084080602f00a4d0803c4a6fb80008082570f000b68800c080795d0193f0801002b1d0001e1ea9d4000608069970038e880080803eef00de98804e080151f00580c80043d9a4c003008011ef1363ec8002080153d0018508040080024b30867080320800599b32fc480181245ac002e0801a110135c0801e080571f004af48002080356f005f00801801b5f0000a07f58400320cd318004c08001610eb8c08078080122902af30801e2000005d058c4801431be9c006408002a100e75481340801cc90048148108bae7640246080c4370001a0819e08727403de0417b8000a08000b310977c80960a8cd8000208044f9001c0c80ca080a3e5000270803c080036d09c8e880021a02c40012,
  0x8005290800599003ea9006408013ff01f95080a8080023931a8e0806e0806a4b0003dc801e0802519008df8801e19be24006a080399b00364880320418640010d7850c00200801e2b0024ac801c0800bdd01296c80b631201000880801aab04f8c0804a03b2240010081e079000a748038045bfc001008068b10228e480f208006a30191c8805a3397c40016080ae23003708802c08004eb01c8a08046739b54003e38ca9800120801db700077c803c0309d40066080008910955080160800c3154f174802a040d100096080085d11ea34809008010872e2144800e08006416d52c880d80721b800160516e40716081d8bd000080802e080065b0039e480126b6d0000ce0a7e0c001e080089b02b208800a080151737581c80120293d0000810c1600028a621b0003c100000b287d78801e08045f7000564802a0e1d3800a2075ccc003c10d3f400420301380008,
  0x800bf50012e48002080021d010ae0802a1334140042083c6eb0005f8803454696000540801cf9001128803202554c0022131fd0007808069b50002a0807a01ab9400820800779a72038802c08218930004f082e208135e50019c48148080018d00ba54800e0576a000880808e690020d0801e8f35a4004a080392302bf40804cc661c800720801709264ffc80502b8adc02380807b9b007cd4811002a19c0082080073715d350804402d2c8002804264800740801a93001490800a806ff4000e64f7e0004608003ad05f25c80120801f7b08f250803e0eaecc004e16e9c8000a0802beb00567c811a0263100080080009d08002e706a811000405b908028a0820fbd00099481023c79700070080cc89000270804a3016fc0004080003b08000df54420d001294a7f00044080491f0015e880640800f0d00540080920976f4004e0800355b97ac081963c31bc030e,
  0x801d09003a5480360800ef90464208048019fd000361fce7c0010080547102067c80c6080067f021c48803c0800265050400802408129430001088014080899b00029080100801159001a10804a01b30400161fb3f000180800607248280801204ab74007e0800e9b004da080240807e2b0003a88024230eb0002a1be19c0062080fd0d0006688066a49b6c060c0800cb5013b1480180841d0b00005c819e08017b3038498802e0d566c0014080052900ac3c8006095e30f000028801c0800a610043e080240803229001d28804a088dfb500001c8006145828000643d7440022028458008608020ef000df4804c0809d1500c4d48032068aa00022353724001808004074356b480120800443492bb880300e0838001e0800df3043af4803802f3d4003c0f2a2c00105eca040036080041b0e0c88803c08003010123c08032080062b11f914802e08006f71a4780802608001151073448028,
  0x829783000314801e08208510000708034082c153000108801e08026290135fc803808000ad089224801c085df0500006c80b608002b3011be88004080013904f4d083ce08e87401e608002e339341880045f4d200018d1487000200804c0d028ed08024a8338800405ea8980014689c80004008003fd39cc0080680800623004df083c0031ed000665abc3c002e08002f9034f08800c08009ef020070800602958c00140818ba70000ec802808001c10de144c0660800833001fe0806e080139d0092cc837c2f3c7c000c044db4010e082a3350000a8801e32211c003c080c1ff005de4803611f92800242929b0006018f8d000080edfa0001e0800a6f009adc800a4ccb30004a0806c670057dc802a0af42dd000008800402d8a0007a2953240180080406d00bda480725596a8001e0ae43c01cc08020290082ec81ee321d2800fa0801f510009e482cc,
  0x803bcb000424801808007e1014ef4800a080094f02e17081620800bcb008a5480a208000e9020328818823ec78006c050d2000a2140c1400d00858c390000b4819e02cdc0000e593824007e0bee9800640801931000de0804a081cd1b000094802a08012472ac6c880122db9e400060803c97002e58801008002ab006c488054063c000080070f0000dc080150505ccb880d44648a001fc0243a80048cdabf805d208006d900b4448006070f5800340800017080010f185d01002a080d97900024c80060fb9a000260802a8b000fbc800c7295d4002808000a3030da4800808005cf254adc8018084efef00003480a20800d8d0cbeb880180d5c08004608110e30013bc80420849f970002e8800808001397028988082080103d00303c806608023800aa0808b07000f4c801c51db2400de030600001808001370b11b0803808006a30069e08004080017b20e938802a1122cc005c,
  0xa22ab0002a08027950d213c834808002a52527ac82fa0828991000088800402d090003673950c004e35f1d8001844db28003c0800065028800801a50b324001808005fb00d75c800a155ef800a4087242b00004080700800067080013302fb21006e785974007879a464003a71076001be2fdfd400282d345c0006145488002008040b70017388052080316d079884806008005ab08b0ec801e5c54b8001e080023b080043f021b4d00261e4660000c1006a8016009934800ce0507f40174084bfc0288030fc4010e080109102cf78800a0801813019eb4804208041cb0068408032033c14022eb8af000064588a38000c08005651e85e0809c0800ef90016f88050032ac8002208029690012e4800885126400343a764c0044081132700029c803a0310b0003267deb4001cb8611c012c063f5401c4,
  0x63aec003c02565c000e080384700c57880240801b4f05c030801e08048e5000424808a1dada0000c01f3880058c1f518001a49966c001c70659c000608058bd021420802a086095b00003c806c094bbd700000c80360813139002e98804408055a900050080540800a3902a3988030332e18001ccdb540036008007cd01b9008132080042700d50c8048084df9b0000fc801401d03c006c08010fd0052e4802a08006bb0617a880283b32c800020801afb0c0d7c809c080047f02470c80700343a400320bc1f8011a049eac01c6080f01f000918813808001e700d8188030ccf708005401c5f0001a080031d017fcc80280805435000b94803e08165130001908054abe8d8004e082db530002ec804608030df009c60801a04f21c02a00edb5c0214090864000208006790285408010080cb59000d20800c080031d0eef08804e19e98400680e5b440006,
  0xcefc58001208001670588cc8014156184001c08001f301c7f48086083154f000068823a0800a1f1cee5c806c13d3b400be080103d02fc108012080580d00ce348006080061100bdc0802c080026ba29178804008dc35500001880781449780246080b26900024c843808077810007ec804e08001f30cf7e08024100b18000e0846bc5000314806008005db003284801e08102f5004c0080a00255c0004a0cc2ec0028af412400080803c0d001c8481266665800006036c2c000421ffe4009e0803437015fb0802a11ce5400d07397dc00920800101037b38802408026ad00931080d00800f6700a350819a08ffdb500002c82c2045eb8000603f894004401de9c005808012b90035ac801406aaa400360800097080013d037f6100220abc01300000c80d43acbf4001610002410064088030080085303aea8805c07acf003960810cff00010480ac0c2c1c00120d3068001e,
  0x100002b4957a88078172058000408489230002a0803c028218035c6ff7d0006a080259f0e0afc80de081753d0010e080cc089a5530000188306abd56c0068080150b00464c80c40829ff500033c805c08007cf0f47cc801e95e7f0000c080625f00b9488058080148d06c9a88014080069d026840801808011392290d0803608068e1000f7c80641f349400780801b7f1863e4802c3c236c00420e98d00022032f340050080011b080044301f1fd001c08000a702a24c80440516a400100800be1035cac8006080000b1da9c0804a080023901409c8024080015d00fbcc80de081d8af00062880100e6b38001a03519401b4080004908000830951b501a415f5f401ac0829daf0000bc82ac09bf6c00a283ec70004e080107300fd1c803a080025706342080441230080010080356f062b9880ea0c70d400240801b47003d8c801e08008db7afd60803608125b9000144801e01c0f8000e1a95cc000a,
  0x8013df052d78800a0816d7b00030c804e269fb800500801a6b0156b880184ae358004653a414049e080012502ff4080129809c4026c628154002e080189b001908803c08006f10028b08084080092300d908805a033f5400620805b01001fd0801e08013af0012ec800a080157d04c3e0805c0803623004c1880160800eb900363c809279d6d8003608560e300004c801c083f0950003fc800e080624101ac08802e080025f0e999480124d26680038080028700df28801e5e572400100800aed62541c801e0800ec305bef0802017b990003c523498007e085539900004c801625341000300800f4300183080900801c990146d0801208316a90000b4802c0823e5700011c802e0838209000168801408003d700ac30801637fd4c0048080069d1ae41c804a3c0220000a1a66dc002a080013708001a50222190032080062f083dc48004c5bb5400120825e01000738807e056e440006075d2000a4,
  0x825937000404801e08002ab2a6d28801c08002f901f2c0803608003370800419013945003608545bd00013880500801e4d00530880705dc43800360816b1700267c801e3822c0002408000590b7f48800c08002cf0089a080080802a2f0009b0800c08071fb000418802a0801d7d06da3c804001ecb4000e9453f80052080026b0117b480ae0850f800240801fd302c5808080050080006608001151cfe04800406590400c8080148d000b74817e08011a1478560832c08100e1000268815c0800869046190801208000bf020b9c80521f2f480062a1e4b400220800083044dc0804e0894cc002c0fbd2c021c080035501ffe480dc08008bd001efc801a06ca48004808010e7004d68803c080504500f22080160eb74c00260806ef9000818802e080010708001f70c1e0d000608005ad256740804208027a7089db4800c9bb62c001408007730ab46c803a0800751003f488048326148002a08006070c153c80600839f3d0006cc806e,
  0x81085f00058c802a0817d0b000c888010221778001a1c1a7c0004080a23100020480540811381000bc4806608997ab00004880cc1800007dab9e0847084e30000b2a79f1c0044978ca400160805707014d78806210adc4001e08003a92e24a88022028194001a08006c5009dd0809a0802d9d00075c801e67fe00001a080d7cb00286480700800a57003bdc805608065b900d9408028080010708003d102f431001408001c1009818800a080079d1c1a0c80fc0236f400b608001a50143f0808204268400800a148c007c080177b002b8c80380801d41008e94800c08006830090448010080295d0006fc8054109674007a08014a100f61085dc080016f2c2238807c0ec760000208004095731cc80184dbc9c00900802e8501460c802a06051800d21fda74007c0816d3f0018b480240b160c0018080128f006b348054045c8400180801541057da48048080006b9b3ed4801eae78000026,
  0x893e8000202f1940022080ab71000660802c080079f06741880e8082f1cb0002b8801408011d70998f08012080ee8100181480240800a93001cdc80d6080042dbb82b8828a0803cdd0186ac81240807e41002b2c805a99ab4801525f7e0c00c4080a5a900017481a41267ec003c08646730002348024081da9d00009c8032080909d00049080540327880046080a98b00081c809208382db000058803cb38f400004080003d0598c880140804bdd0002f0807266508c003a14e128002c08125030001a08018080f367000250807c08008bd00a3388012080dc510001a4800e080a00d000188801208b3f9b00007c8172080015d08001990693910494025f1800a60259a4014c080b24900537480060800053b23d18807c08012b90d36e080080831faf000050802203732c00f60556e00002095ae1300001c81500800295326da4806009d3fc002803ad1c00800800b03163ea4802e0644d000360854d930002f48044,
  0x10980c0030080008303c48c807a080006b02e3608054080ade70013788522357e8c011a21aac00252cfa694002208029470008b8805a0803b7b06b2a4806008169df00216c80320800e9500e7808006045664000a0803d910005a080301d7c0000184665f00042081298300170480380608fc0004020ab400903dbd44000604e91800060226a40024080151100576c803c080189d0f3534808c080016f038054801c0817a8b000e1c802a08004491dda08805a08021a10497dc8018080420703a7948024116ebc003c02a8dc00480800c611a909480aa080d7ad0001f080240803f5f0035c8802a0805975029af48076c76c680084080090705dde08122085ed77000104813008017a5003744816e0295e00186080002f080006b2e7f3503ae5b3398009e0801e89015004801e080020b04b6408012080055d0b8ae4800a9afa58007e080020900735c800617b380000808012af00ea708004,
  0x871771000030806c08004930ef8f8808609fbd400820800335007428801e02db940026855fa0003a02bfd400188998a4003208348c700015880c4080202d012cf080c208019b5011b048004080322901314c800c084e8d700012c800c058f74001e1d2818000840da580094085b0f30000608038129a90000a563064001a0804fbb000c088054080224f01ef40801c0803c710005e880140800d81001760802a0802b990007248004070344003c0800137080016706105d003e12a07000280800959005640808c97d3a801ba0800133072b94836c080094d064a7c835c04fd3c0040080049d0dd79c806c1780a4008c250454001637a08800120670d400900800f07165f3c801408002bd09319480100801e0704cdc4803e429680000c65f7c8001008017e10c65e880440802033004dc0808e080326b087a148050087c6fd00008c801809ccec0006080260f0c60e8800a,
  0x85f1f800220800257617a0c803e0816d710002f8806c080481d013a30802e0800d7901b96c80080b9b1c002a3715300270021e500088a3bea000900f390000b6080d65500026c837e49c178001e0b28940022080067f003438807e95b4dc00a40356d4000a08005abb538c080182243d000020800823066dfc822e236c30002813c3e000300ab1800020080008b04c8408028969990003008004bd4ba9b0803008015d7000b70802c080c6850067b880b20802f83005d8480c2035530019e08040a902b2d481ce0806791000b68800408274a5000210801242fb7c000c09b6c7900000c8006b815c8003008054490092288090080085d04e4c880ba2ec47c000c06a284006c082ac6b0002dc819408003350da524803408005510071f483aa1d8a0000126efbf4000a439f68003008012d1004578802c0a0430001008003138ed9708090,
  0x55454008810ab74025808185e9001584814a080156505f448802c1f1fb00030080263f00dd90802a02faf4001608002b3080c70805008038c9001070803644f29c00c408002e313e4d4801e080188f0261c08024080003b080006713a3590072080886700068480060828a1100007880140801a11140960803c1f6c8800720801003007f54810cd1f94c02ae0a28b0027008708ad0000b08030080621700055080228ef944002c04c92400160801f4b0b0a18802a79326c002025096c04a2036c90005a0b2f5c00120800bcf1b7b4880180800199156b28806e0473b4001208004430395a880340802d71008640809e080230303b18c8082630600002c01c5b80094080d951007380809e0800199080025900a21d013008000b5021294809c02ad14004e3f105000ea25da9c005a08abe800380804e9b01bc68801008001a5009b88802c0812e470004a080280f62d00074,
  0x84e90006c12d3a800040802fcf0079b0802408019cf007ea8807438782000a60801af3008d54801e2df528012008fdbf5000018801a02536c001208000bf961000804219d7bc003c08003b3881fa4801e03936800c00800115283868810c3fb67003e463d54801160801b3109148c8012080023b00aca88052081a2a3000714800208013bb017030800a39d4ac00260fdf300070081d4cb000b10803244e7b4015c080f043000a6c8114681f34000c8a9c4c00ac0cf114002a04a1d800c60818e03000e64802008167cb0000ac804e080bfcf0001c0802808000df070410804e60ab6c0012080774b017a308066080040f003ffc80260465f80046080aae9000da484524e1e3800be100002b15008480240800e870bcebc803c08007eb88f02c801208020e70096188042080051709f00c804a4a3db0002808008f5001b608018132b70007e08017270ac494802c,
  0x5b54400220802a130158d08050081195f00239080b4084e77b000178819e0a9cb40076080c06d0005a080e00800f9504e86080ee04866c00b008029c30391e4800443d64c00965d4b30001208002a1009f9c800e08005cb380dd0809a08000c5080025f016f15002070e964003008004eb00d84c804c06d194000604f4e802c04bda38007c08004d537fb0080d220921403380800af3050b0c804c0801d5300da648020080357b0156bc8004081406500057c80060800097036600800e0815fd3002b54809c0800dd500116c809a100006572cfd8804e0a91eff00000c802a0ab3180068078e48007e157cfc00a004edbc00da0824ca90001e8808e0807d8d002f0480140811cf5000944801208fbe9700002084c60806d930037ec800e080271700119880040800a7500bdf080d2365b2c00484edcbc00e4080edbb001974815c080253d00e0c4802a08005cf016ae8806e080094f080954803c08085cd0017448012,
  0x8007cd02c664810e080393d00133880260d489400060800f070fa450801c08001392934a880780ab28800d4080059f60c1008060080f5f9003d40802a0800595004034800a0813747003b5880380800b7b0f1498801608169970029f4803e0a4440004c0853555000048800e0801b4102ab3c81ae7c1b5001e008ddde3000030839e119ac4007e080b2f90005a880c6b4596c0006080147100256080040800abd006f78800c73e900003c0800b29001788801419ab600024080943f0069c880226b1dd4007208170bf000f908006212f4c0030080a9870043748056076678013c080026b19f9e0801a08009a39af4fc815608079ab000b80801e1b6c2c005808001a5052d648026a54888009a0801df500ba24805c0523940040046c5c00e008000950800185026d5d04de59cb2000180247b00026080045d0aeac4803409a2ba300000c806c0800c0700acbc8012080f3fb0037808018101310003e,
  0xaabc8d00000c802008a575500001c8022080016127a2c080140809a8b0026188052080f6350003848078080c9af006b1c8050037334005e0800c896346c88234080139d123b40800208bf84f000014847e0800d4f0111c0801408008530043a8800408000178e7130801a08358e10000dc80360805c290006b0803c47366800e2080044f01d13c8020080e8db0002548094080bde3001be480180806317000c0c800e123580006608000532a9a54805885aa6c00de0800e5d571638800c080098f04c890800203653c0004038d84003edc2b98001602256c00500236d4006008032f300d41480b8080006d0c792c8096d9cc8000c609d9a4006c414e9400ce0c8a8000221268f401c8080074f013d64830c0814c4500066c81444da084003e080294700d9d080d2080028301eab480120d7f98002a080021d006bbc800c080312102b234800c080069d0030ec802408000fb0335cc80640f189c0078,
  0x44e99000123e1734002a3c96c8000c08011a10478c080420808c3b009514805408004ff00a0ac802a08001d302a8c08006098f6c006c0311e4007c080acf70034d480d408198e50012a4803c0815b0b000a0480580967c0f00000c8038080483d00207480c472606c00082e756c0024080127900f664804c153fcc007e43a49000a808004b1068be080322f8a7400520800061069258803c09132000200257e0003408018710c74b880e008065c501446880900800a8501497881de0800469003f84821e08007eb13b76080160e736c00302ae0640096046a5800320802e390267d48006081002b00029880220803c1f00041480ce080006d02e328806408018d901bbd08074080adf3002998802408047dd0004608052080392f02b17c80a2ac4c280008071768011e6edc2400b60800bc338f540809408007c30094f880060801ca5027a148006081ef25000f00806e0800ac100625c8070,
  0x8ce138006a8b03bc000847ba2c00a68524c800ba080e7df0005dc800c34d19c005a08000e37cb0d88062081372900076c80049e82e4006c48de0c01980251ac00fe08cb28001e0800b7b0a15348024118dd4001208004c70075408064080b07d001ea8805454879003660800df300a7c4801a0f739000b80449a0018608019151a682c807a18dfa000100800089204cc0802c08171530025888042080756b0066948070081c1870002048014083558d000734800608002a101b8b08018ddfa2000820800ce301e32480261cd630000a08080cb00a53c803c080d0ab00056480260800db70306e88024080035f01ee9080306fded001141454080010080006d044dd881f802c0280066080098521735c859a08a0ddb000018800608000530576848020177214002a080067903c238801c08000d307d1c08008026b100052862ac400920882b8000c,
  0x8005bf00e77882b809b508005026ae38001c080103d004620801a08039b30009bc80062037a00028060e70001e19d544002408043eb0032dc80440bb870300000480240800cf10065ec807e2d5c80001c080e56d000108805c0800ae701a630806667a5cc0016064e7801047b2cf0004e080098500437c80fc09899d900001c8394476a6c002605a41800240800d130734c08010080006508001c115ebe1001e0b8e0c0044263614000c0800a6f180a4c8064080004308000c1039595008403240c0014080085100447480c608001e7010cc08058080161300297082ae0a1354007e043b980048080015b050b78806c08004690059b080ac080f413000678805a0800be901851c801e0ac33800060c390c002c080377f00557c801601c578001e22b8640038075c4c03d6080006b08000c5a44ea10032080063d010b5c802e0801849000ae081d008051a30007408006119d940006,
  0x2a267000560ca99f5000004802e08038dd035ad880b01994980352080091d00f7bc81801a4f0c010a02b61000300806b23000a90800c02136800160805beb02c0ac80420801a51125628801a080bb2700050c8022080a60d001cb080140ae328001e280aa4002208014b70f2388801a01ee8c006a127f2000e0080010108001910ad8a101ba080e8930007bc80f802cc840028080395b048e34801e302d90001408024bb024088800a036ffc002a0804e5300096080aa0802eb100123482560800b2da032608068107530007e1a8c6c00061669180012080f067005c9c802ed19418004a0805a2900037480fc085a5401660800025080038b11c73100480cc8a00012080383501c19480120802417086bc880024f0454003c080107900121480340801acf00168c8056080110500dc78801c059c7000e60bc839900000480040800ae5018d5c80a8081816d0004ec81e808bb35b00004480fa,
  0x8005fb099d7c80d013b75c000c08048b900191480320807dcb0002f8818001ee4802b2080098f00182c80220813b29002310806828de40003008538730000a08022d6ad84003240fa4804a20800061051504818808007db023984803a032550002608514930000f480360a9eeb9000008800a03f8c4000c0800871001b24807208014cb000d088024080560f004c20800e08115eb0009f480040800fe901c0ec804483b9040036080005904a39880640819de1002100813282b48c00120800a9f007a88801e18fb94003e0a064000ae17f63c020208059e90007e0800e09522bb00001c82940801051003f048058084ccdf00003c808605f1a000040809ded00028880560804db3002b7c8076080480b007140806223f44c00a208182c90015e883e882b8e80080080006708003f5050de90004080103f0496208018cbe770000e0800059080040702848d001008006a118e4cc804808402a300030c80263358780004,
  0x80615500025880140b0e00014844b2f000e008001a501415081fc4c399803aa08bbc4300001c8018080068339a76c800a0804ab1000ae0801408013bb15a408808e2e1a54001e047ca0008a08068bd00101480bc080015b01967c802a080f743001b4080280800c7700327080d4094748000608004254463448004080130d01cecc800e0957e8001004cb4800c60803f4105af6c80c01f30a40026083060003c0800b29042c68824caba4f000e4087c98008208026dd0022d4802a47031000120b1a8c002a3e2d58003e522bcc021c09b74c017805be9c02ea080077300ca00803a0816bcd0004a4803e3109f0000a0800463038cdc803c03345c001e5855580006080115f00fec4803043197c005a08008cb0030a8801a080044f0063a48006061148004e08059d100047c80060803a1f001c40803613734400882c27940038,
  0x5e2440028080139f05703c802c080468100064c80520813969000f1881a078fe3800f008cebbb00002881baac5384029c34987400120383180052080003d06fb1c80029d7690006a08000ef080019909681d001e0811081000240823a080183700195c80841c4c4c001808010bb01c914805008006b9dbf15480180ea3d4005208001af01b8a0800c04ca58006608007370021e4800616d370000208023c90189dc801e1498900028080003b080009d9f2be1000207220c001e65d460036c0f41780400a73148002608076f100415c80240801d2300d6cc80220389d0000808018c10134208192080080502585c810e0f6520009c0afdafd000008800c08005270070d0805204c884003c5e8c540014072dac001608001510139e08024d22418002a0fdf2c002a049410004208000e3080011909395500660800c0b1016a0806c082d62f000168802c1f86b000c4,
  0x8003a904d968805408079b7002d1080121c4764000624578000a0c28d400020080227f05140080125abc24004208002d72d0ae880360fb3d4000c024f04007008001f315a4c4803808008830219648016025968005403297000146ed5c8001008006410879d88086080156b00a6dc813c06e4240372269a0001c40800617027008802426cb90005a03f6c4003a08001af015048802cb3987000586450000014352168008290f204011005aacc00120801a2105be50804e08012fd06c34480100808be10007ec8038bdccac0004080549d001b0c8072080b05100031880060800f290242dc80560229c0014e15fbc400f00820cc500069c802408052430004ec8048521064006e83d8b0003c08035dd003c8880060b42ec00486606d4001e0817e8b0008c080340811d770001c88002080f07700020c804c080030501ae148044,
  0x8050ef0003a8800c08011ef00b22080482bd2b0000ca7a3480056080020b00850c814808d28bf00008480f0235b8402ee080015117e9808014ab93b8003c642860001008067c100c9c081b6028c1402f41becf40002238868000a0800bdd134f34802019b164001c83c46c003e08042290014e08076080014b08001c91287fd002608176890026f8805402b28000700800095035ee0802c080085f1501188060080037708009490046b9003c08061ff000c10801208372c5000044800cc93a7c009a7030e001e2076bc40082097248003c03f66000720801003005d3c80084d75cc00125e1ca8000c8166100024346b68003401ab8003060994ec026a0894fb500006080020272d4009a08001cd02caa88020adcde8001c04b810008c0800337006b788010080004931dd1880080f12f8000c04c930002203e76c007a,
  0x80005309f0c08030080006b080077303d7a1004208001cf00b2a48036083af8100039080060803d2d00dd94807a14069000fa08050c9000f3c802a080020908002b3025939012e0884c7f00004c80401263fc0032080259d001d1880c40801a4d00126082d608046cf00297c817abf544001b03bbe6000028a34e4001c5331e40020081de7900031c80480892fc0030083514d0000bc804e080032900827880300800611004ce880222e7e5c016a03a220015408000ef01be588006080282101962c80540801c4b011ba4809e0800d8d0d4a38805a08001af45433c802a08000b30d09c0800a0e5e3c004e3fa29000a804fec001d6080e1ad000154819864b32c00421b6220006c065768006439b0400012055884003e023260001c09fee8005a01ad240018144c0c001408024850037c4804203f1880064080008908001854baf51003c026e0800080836b710002688028,
  0x1a000000a48b754000203c788003c0fc7d0005408073ab000f0880100801115008cb8809e080cd670014fc8048080007f02699c812a08002a120cc2882f401e2a005820800f31208a4c807208001b7080026507693900260804d6b00157c803c0eca040036211b680006049e94001edc0b4000a2225f1c001c08081c7006dec800c072b1c000202e9b800100800ce3004e48807888c3680020088a523000038803008249d1000208800c08031a9015e60800a083064006c08011810439a480022a4a300094079ba8000c0803fad0008d08014055e5801a40800305065b40851c08f1d8100002882100800259080036d0063c9001e93223c005208000a3080014b06e98900020e1944003008004630653ec8046080074b11c26880440800c0b001eb0801008000c57cb9908030080385f019950800c210df80024080015105a87080aa2f9324003c3daeb400dc0802f51009e348036,
  0x8117d100025c805e037f6800200812a010001d8802408000b302f0808052080005906c60c8006080078b4fac708078084149b000120807808018a708d510819e0800b890236ac82122ac61000a226d75400300801ead001ba480845ddb4c0046080009d2e0db880080800f0d6343488010079488000606b22c004e080001308000490e65810026080c59f002b0c80a815571c0046080062f1bb0b8800e9a114c00060839e510003b0800c07eab8000a01f2fc015e4870d8005e08035dd001884800808472b50000c48070235f4400ce08005576ab80080409bdd8000440805fa1006ef8804e0230b400a008001191c01c4836e0310c00052080025f06fc84804e080003d0800071063f0100fc9db8b801e80897d710000b880e20f9a140086080258d02ce78816002ef680026080f2b9000164802a0801253000ed88016254fac0002080fa510024e88004381750000609827b300000c8062,
  0x3953b8001e0801433003d14807a0807e710060c880f408000bf08001a502de4100020805f5d001d9c8070080062b08b35c826001d95c001207365800040814c1d000ab0800c09fc08b000018802c080014b0443808054096e480024080156506d1308046080042d003d5c802a42fbd0001408004690245688022027e94010208006b90b634080920315340004083ec1d00024c803064986c007a080016f01ce408034080a457007ed8801e040554001e080183700336080c80ca790005819ffe0005a0801ec101653c80320801877001af8800a01a3f400a202c370008a080a75700759c8078083b61b00041482e208003df085ae880f008006475fdd68806c08317ff000150803e082a4970001cc80400a382400fe08013af030928801824c838000608022ed001564801e080469d00494080240800ffd0e67e8805e0804c550004a4801e03d2000480080044302c100808a282b1c000e08000a308002d702ced10006,
  0x835405000060800e080341902c1bc8028080035f21c4bc80020800e3b0782f080180c7cc00004106ae80098080074f111a88801cb6b0b0003e5ff3a4003a0800083080010f0698a100480871b0006c08193e70000d8802408007c9003690821e08001e70686b4800c072d7c0118beec6c007e0801229015f30819408045a300653880e408005f301324081440806377001678801e075104004608006d9020cd080540fd5780054080040900a92081be09c0dc00780803cdf00adec80f40800ec3007d1c800c722334001e0800a81900078801e0a66c4100000c80c608070c70115b0800808000890d8d6080d60804c0d000c548006080098f02aa08803208026ef0e8e2c80220800407003b40801410f6b8005e080188f019c2c800e08017f30542c080ac81d2a800e40274e000240803a2b02a3488002080024bddfa2c801604528800321cf1bc00c44d80ec03987c7d9400840805fbd002d8c8016,
  0xb011801be16a684013e141da00016086d5050000b4801e081a1b9001e78803608199270000e480080a6f24019c0800c89045d8c81ac1affe4011e080018d15a2908018080002f0800133085e0102b208002a50c3f9c80920801529003a5880ac77d120003ec34ef400580838c65000294800e5a272800061162dc005208205550005e880623007640034085756b000234817049d7d400467512f00066244d1c003e08004cd003c8880460801b4f0baf2483308968a4004a0800db74ebbe880c408024cd000b4080a408006470299a882080cd158002644a5a4001025983c000c08001fd7de1dc800801ebb4000a080328d023f40801ea0bc9c00020830c07000500800c15deb800c408324fd00036082824bacbc008c04595c00fc0214cc0012083059b0001b8801c08043b500051080d20527f4008608006a103a4c080f00803ba70034a08100,
  0x816abd00012c834a08070ab012ce0807808013870920b08006151a14000a08f0d0001e08136db0003e4800c08005f30066e4800803950c003c15c6f4003608043f1014ab8821a0802c2f0009248030080358d00131480540a734c0050d8e5040006080e7890036e0803c021f3800400809b590070c8800208002a10179848054080e197000f7c80a208025190b1c38803c0804a450082008106083a4c50003b4806c08007c902001c80444e0a54001e083c1010000688034080001f080006546b27100140802ccb02555880e80801f990518b8800c080047f005ee0806822681000b408a7b2d000038814e080d99100069c807e081bd93001050816401b4e800a80800bfb005c68804e2ce19c00cc026bb4007e08075890002f8807ca755f00042080041900da34804a080028308003f5008699021608f019900004c803408001b1104334800208020c5001c608010080000d08000c515f00100241737a8000e23fbac00b8080089facb8dc802a,
  0x396f90004a08002dd4b9f44801004830c006c49f014001408003d7029e04805208002d7004f088036726ffc019232e308000e52cd2c0024080417b00042481ae08011690f08e88098081e6110002c88010080071f078df8800608002231cf77c80380adf5c009a6fad28006008000a702131880de081a95100219c80f808056230249dc80c608000b3080048b01ff7102520805633000d7c815a0800f0d259e48801a532bec000a0801b730615908038307d20002a0800aed0056b4801208001010295b8803c080538300073080340810777002fe8806c0800259080044500c3f1005c0609b80006080024b0421b48034080386f01e30c800808007cd00a93480886732cc007e08021e9000ca88066080017f2e3494842608005cb14709080560800dd35caf448012294e00005e094a9400200800da30c9c6480289d862400247add5c002a04cd58003e1e75f4000a0800509002f88801a6d7a2c0190,
  0x80046914a62c805805a5ac017442ed0c002a080035f100638803e08055b702d1848012080115904287880067bff1400100472a4001a10e118001c08044c901cb00800e0802905015cdc8060080007f1de5bc801008014e70361d4815e043f78022c0800c0b1945b0809008075b5000f908222080a3e500684c815e080dfd5003070807c0800329c9ed78800e23d44c0072a14d2800240927a2900001080b8156d20002a0804a5700ea54801a08006070544e88048a5cc58004e130f9c006c080122b0099f480240a1ac4006cd2e89c0028081c693000084804210ce6000d84399b0013a080044900410c80540904a1f0000348012c055300034080844100037880487518d8000e080356f00ac0c803439858c012e080146b002d688174080055100adf08252080107b433ed480526bfd78000e8244ec0028081034f002664803017fcc400500800727034c6c8016,
  0x2d7160002a0aff64003a0804c61000c788018030eb800b608007550d750c80948e1dfc012e0802e5700608882f408027ef0356b0803a01a4fc000c32265c00901e9fb4000e0814e870014a8802803b6e8003c080005308007c303cd8100de0801d39001d4c8122080034702a580829e080005908000a30dd5a5000e08005e7026e188010ce77c800540bcbe0002c73dc18002a08392db00008c801c07d0940006080446f0404d0801804dac0001a080102500522480040ca23c005c8dccdc0066080040701e08082ee0ad57c02a40815f67001e84802c01db3400160800443004ab88030110028001208002090633e4800c028e54006e08000bf03952080100bc4c0001a0800e710019cc800a081c6a3000288803608000e30a8ef481220803f3d00c6588070080011909f0d88008035e1800340269d00032081690f000f14804e0856bf90001d080160801727272b448050,
  0x8015170017dc807e08f484d00001880560801ad506920c804e0803d21004090801e08024af02b12c803a0800503013740806206bb7c001003e8d40432195c48009c080028100a5c08018080055d006d508014080aee30025488010042dc80018080269f0e2998809846e03800480800c2f8c7ef8800c080108505aac0803610082c00826865b0005602c1ac00c420f36401fe0800e7501f0e08020081890d0000e0804c080021d00da2880740818200184078c1800329d3b3400100802c7701397480362cb0680056080655f0035cc803c1fd71c000a54243000980800397087a008022038d6c01f20800af3a911a88080080202d0024b880ee18924c00560cb0b00054081ce890018e88118843b8801dc0800d1f0023c0800a080017b2f5c8c806808002570199ac8036084250004e588a7c00220803ee7058fb08072024c6c002a080fadf000bb880bc,
  0x85fab50000448006085be8002408c364d000020805408001af5328b880640800305010350805653860c00065ae858002a081d40100148480a20800fa30a472085400808759001960802e88e5f400600812cd900378c800c080248505ab4c8006080877f000c60801a084e0f100037c80225bc158009c0800239057ed0801a8145ac014a08001c10465c880c60815a4300091c803c080074569df94804c08039bf00360c80908dc474019203004800320cda14000a0800a7bb516708044080005308001255abc19000c086b1050000508064123e28004e0800edb0029dc80380821553000c8c80760805b8700183080089aef200076088fec300006c802c55b514026e06294004880823d830002508172080092f00dfbc804a0814ea5000f088052074d24002a286740002a05b1f40018b219f4001406e32c000a192000000c0802a2505f5c8809e4f543c00720ec528000a,
  0x21cf94001e0800b47003e68801207ed4c0034044cc4018605a6300354a8b388002624eb24007e08000fb080025702dc410010080075500a020803008000b31a574080966757d400da08001f30a2da080660800fd92b89a4808a0806899000a0082200800da302a0c080680e9f30004001adf0001e08001d30d2624803e080220f057928801e10411c00601a908c005413a9b40006080016f1fbaa880160558540008082f3bd0001cc8012483dd8006008002d70108e8800a0805381004d3480183ba2c40014081d2790002fc80721e6598011a2c93bc042a0800d850739b080d40802db305051880420812bad001b14800a063b7000020803ee102f56c803405ba3400ba080032b2a6f908006080024b04d91c8012dc95c0002a082637b00009c80384a74b4003a03895803301aebd8008a428e8c0002080107b00fe90801e9294a40030,
  0x8002e300d7b081fc080086900b1a8807808000fb0800101589969003203b894001c0801c4b03e43c8006080028d03ca8080620800fd30285ac8016088e33900003080905fdff0003c08002e72ede38801e080181d00104480362e9170004408038c9001b08802214109c0038393c1c00ee0801b4100f6d881a01ba68801080ead18005a03ae0401320780b00004080903b000cd8803c0944aeb0000308066043c740002080083f4ed580803aa5783c00d208022630038b8817a080682d015684802413893c0038bc0c3c008e08059ff0292e0803e08043070029448046027bb800080801645000b988046080191b016f2c806c0708b404e2047ea000340802221042af8804816d0e80038272428001208067310223fc80700800cb504c5cc80021469900076080116f009114805006e12c00520803d3700ef408014080346d002f98805a0800a6103211c80de0800af143c4688012,
  0x80539900ce1c803c08077d50048b4815008005570ca5b4815e082b2950001f0802208f152500006c800e0c7f9000a804f10000300800335080079d005fe1000c08000f10105b8800c080f781004bb0802809d32000d412c7780010065dd800d4080028300775082320800c1105817c83f02ebd5c0024030aa4002c0803e0f000934802408069b500581c80400805539012e7c80262495c8003408000291052d0803808059b10117e08004080b6e10020288006080863f0004d480200802f7500062c801c081380100057c800640de08001a1ce01c0064082f8c006e08019151e767080488f91a000ba022ebc000c08017c900ef248034080020ba4ffdc803c08070910028d480841a76e4031a2157f800220801e950213b48062290f90001e05c0bc000c08012af0835248060abb3a4005e7a18a0000602034c000e0dab4800060e2f1c014a080fa07005ae88144,
  0x1ec06400608098ac000c18ec8c000c06f634006a475f800054080222509a248804e08001f702a06c820c885c4c009457045c04885f192c0046080147115daa0802a28d22c0092080169f005618800a081c47d00092480320800a6100e510800c0809c350001d8808e23d98400780800d850180e481ca16afd800586e93580012080038f080056500a32d0014847b04000a08001f701f188803608000a701b84cc02645461000580fc24000844766e8001408006d3ae637080160a4acc0002080061f09b4a08006dd1b84000c0808ddf0002fc8106088689300003081d003a370000a039174000236daf8003c0861dd1000280806418be38001e080011b15d2cc803608001cf03ed9082940802a1d000b8880ba228d14016208f790001418c628001208005ad02e3cc8024080319f0005fc80960800611054070800c089dd95000028812a,
  0x80010700ddcc807208901390000f8801208077410006348030080031d09c004808a0800c07112490801e5d0ba40028082f8570000fc810ed2f678000c0cd050008008205bd00083080b808005650595e081220806d5d00115c80fc08012fd37a1c480280800b6502c46c801a080044362a160801e08004c73275bc80040431040060080018d13419c808c01c264006407a18400180450cc001e08045ad0008d081160803ae1057c7c811e1c9f9802a0080771b0052f88014080282100dfc084548a3d98007277bd94000c0819819002124801a08f588d00002880220810d2300033c800e37f1080060080250700087880781385780022080560f02badc806e059a58002e0801de1000c9c801438d9f4001c04791c00e408001070ce9dcc0c805a424001e025b9800660804c610007cc804c0804f67036a5c801a0800b5700953080182df220003440000037bb1788062080ef950022848018,
  0x816e730004c8801a3de37401a40802cb30a5b148220085baa10000fc802a08004690316c880261ef8e40064bea3c40074080360701d78c812a4f5d3801ac0801a7d1e6b80806c34886801003a51080072080006d08000c104f1ad008608002e708003130109e9003a07c0ec003e322a78003a08005d1c4647c803e080514900108880fa080023b1a286c80c608001df0182b8800e0800d3d014cfc806043e16c003a22f72800b4046fe0003207f41400247069f400a6080100f0230288174080107b01f140838a080151f2e3dc4800c0800bcf00e31c802a08183410000c0801a0b0974006a081165100013880380941380064080002f0800053230a0100b60802737036b44802a2246c000406717c0000211ed2400040800ffb00893480680817e9700091c804c8c093402a80ccaac0036081152d00025080480801cf303e800800c08003b3032fa880120800277006cd4801c1039bc0020,
  0x800067033990805011d850001e0868d9d0000a4806408011ab006c9c804808000bf03cfb48012080549d002088800c08002591258e08044533de800520800be100396c80f82ccc24023e0689b80006080d51300015c8018080bc410007d4800c1cd2440014080013900d0f4801e17f3f0009c0800db7176e488022d41f240056080621d0219088070088f2c10000a880020805ba30002a4800a0800133080044f012a510014080142f00c06880d21a4bbc0028080a7c900489c81fa087065b0000a081560823b7b0000ac8172080024b0800449006931015e08005bf01810c804e08016a900a9d88090cff17800b8ad5b48003608018fd1dff1c80200809f53000d9c81020a01f8000a098e8c000c037554000608089110030c0801e08005db4d8dac804e093155d00001880e60803ebf01883c8010550eb4001428d47c000a08000431f35c0805009aba830000208010080004908000c57b75010048100001d1b3bd0804e0230dc004e,
  0x45eb500014085d9a70000b8804046cc680024080435700138080842501e8006e032d5c00842ab5f402b043ce8402e4080032b00cc4c83ca0801d4b001f688014d3b8500028909a2000200800bcb0048a0802a081f51f0007548004080094001a914e3000360801ebb138e6c800c0805aef0009c48046080dfc7000780806608001150136ec804811e32c0026080079f02d4488010730ba800240aa1f0000808766a5000020807007cf800014087788034208010bb01f15c805a0877a000041f9458000cc498000006091f64100003c804808001cf0ec1fc80500801565004534801c080015d0800377012175004a0806dc10018e8822e21310c050ab344e8001604c4f40018478a1c0014082dbf3000314800c0800c730d415c800402dfcc001808001df015984803ca00f5c000c08078bf000384800c026e74003002bee4004e,
  0x80817d00427880b605b48c00481f7564004608001eb00fd50803e02813c0114074d74008e0488d0005a080032b080038f020395007e0941a00024080164500394880388f04f8009a98505c008008004cd0251bc8114d362ac000a01abc80024c09330002602a28c006a0738f0000606c8ac002c080151105ce9480400801079014c3480120a4e98007808083a7000438803e141d040198080004703558483605c47cc01680801a8700284c808210000ad06751881020312e400060800af1005fe8800208024cd00071c801c30144c0042096cced000018806c864e100164b796b8001004f9c80018d826e8001e02271c006e080149903388080226f78e4000c10221c001e08020330cf1388026648dc4001e081846f0000e08058080060d00ab90804e080198101e414802a83acc0005c0800b9313b688804c,
  0x16b0240056080394d029ab8802a0801d4b0039ec81c20801d090009808570081270d002020800a13e21c003008104e700165c80021ee638001e080090772277c801c080037100f4bc800c08001fd19c05c8042057af800022762a4002e08008bfcb16a880b408000ef026cd08014080e017006088802a0802da90008fc800a08000df08000e5300fc1001808051b900141080a808009f503f6c08008080a1870009b0800a0d311c001e080020900b22080840ede28010e02750401f4b470b40118079adc0008080949f00024480400800c5b205bb4810808a0ef500002480c8080032b03cb248034acec0c0138674a9c0098445a54007c080a1ab0002c4802408007bb007f5c801a080018d08002f5011649000c081e7690010a0802a01fe0400060800335111980801867d2100028080013d037200806008005c93000c0810808022e5001710804e0800e75007e3c805c5ad744009c08006cd032014816863194c01de,
  0x800101080076d00ef590048a86fd8005c263650002808019c70815408006080118d0014948038080467901aabc801e192728001e080121f01850c8036094cc7d0000208004bf2ba800487e21a8002c049630000606175400720800af300770080180c871000120803f0b0536ec804805bfc4000a2e2738005cd35fb00046095805d00000c80180804dcf00de84800208033d3001130801e081cce70002e48040080027787494481dc01a02c03bed63920042e16b2a400220800ec310980080240909d8001a122fa400641ba80c001eabbb80010235f7fc00380e1b8c000c49631c00284e951c000e080013d080044f02b019001e3982fc000a01ea3800146a1fb000b2685d34002a076308003608000c512f93c8002081131d000b68800401b1e000da080bf5d00086c803c08113dd0003a481c8080008b08000ad04ef950010,
  0x8070f900075080360a8d8c002a080030504f830802c0804e3500aeb8801808277c3000098802e08121eb000bc480e60801a21011740801c080001308003975822b9000808198fd00219880cc31d4a0003a8a1a64002a085a1ed00013880b0c0aa08003c9c70c0001c080010d0f733880680870e19000088802a0801a2302462c804604441801b8080263b000e1880940d2240006c0e0178008c08058030003708174b4c66801986e642800ee05abac005a0801741011b38801808041bd001c38802008001750266c88018080700f0002688034080d687004560800e08005114ea22c80109bf58c000c081942100108c803c0801aa7036d1480140800ed500b35c804e080007f0b3830805406fd280004085a1c9000060800c0800d550390a88018bd8b08003c0800f250133e0810a19d96c001608021c1015f6082dc080032b08006410059e901e008022ed001bd882c408011d7003f6081b608c47e100003c80260a35df50000088028,
  0xdc85d400160800d1f00211880020804ad50021dc82a45efc2c005003a03403240801e1705c88480280aa934f00000c806c080280701059c80600821535000084801802a63c00c612507000022b9dd400100800be10077f480360800647010620800833c2f0001c08169f1000318802401e7b0002653ff2c002a0800f0d0b25508060023230000a08e057300003c833e080184d05b9a0800c081b713000a58810208d25c002803a05c004e08b4580006080b69b002c34802656fb40008285f95c0188c6e7bc00420802e97004498803a08002dd9bf3f48140080027700b70480220830deb000990801e08031270013bc801a080051b013a00800c080008b39a378803c085228f000050800a0800265006d74803c0800bc30038f4801208097c300024080aa52331c006a664638011611aebc0564be223c010c01f464001859db7c003808017b30f3fac805e,
  0x8076f1000368807008003cb04927881ce0802a5f000dec82f010544c0012024128004208214bb00023c807c0807e9d0022d483da08059ed001b98800c50d5c000300ce7a0006a0801b590236ac803608278e1000ae0803808005150067d080580801d7d01398080080801777011030805a0800125080089f010b95000408002f54895348008575a7c00b208014cb066e4080120804cfd000a2c80602ff0ac00300800fd9046584801e080d4f5000240803858675001f80800101033f2081542760d8006c973ce0005c2e30180030024338009408000530532e081ec16e4c8009004777800ea08001f308171482d6080197905a9a8809e0ce5fc00240324a4000c080f4df00355c801608849b900006080020800b3f004f1c8024080036d00d4bc80280801c09005154800c080030100cb948038080824f00191c81060737d000da1f4eac01b0080835d0006f4808a0803853066548801808015bb25d2b88012,
  0x800a6fa0c044802020c9cc00160d4ce800060802b3f0029f48090a4c3dc0054080017508006a100cda5003846390c00040813fc002412decc007e081dad1000078800e0774c4002208a61800240813a41000300800604fd1c008626d7a8007e89759c0046080006b3f2be0808408182890015d8802626578c00460803865029b80804a6382e4002208002ef0056888018220ff8006e6621bc006a08008ad02f5388018083cfa30001f880ba080dfd5006c3c80e00b08340408033cbc005a2ffba004980809c7f000b9080220800529006b6480068b84e0003008028df00324080b608001a312cc94803a08db485000060800c0b272800140801381000e60800408c20cf00001880083122c8004608095170002f480960801a4d03c45080200800067080038f0561b100225c8c140042080024b035f888090080a27d001e48802a08007d300b8ec800e3027c80018,
  0x21a4e800060802333004efc801408000a70504c48030082e57f00009480c455773c00120800c6105227880140ee7b0000c122428007c080002508002571bd80100180800595088f50808a0806a670012fc8080080040703d6248048034e0400dc080016104662c851e080188514a89880520801c4b000e04801e08006d9150588801e563f1c0030080e1cb00371480a2080c7730013988210080427d000f78802c547a00004607a61c001431d0fc00580a86e4005003eaf4002a080011905c12880063783040052346128000214e6cc0090117fd400460296e8000c08018b900339080140800abd0151a880a008003712589d8802c1cde900042063d6c001208b65150000588016080030500837c80b40800259080059f007c7501e008027af078b0480b6824048007e77ee8c0282080bac10007588414083b2c300052080b20aa544001a124208002a08013690bffcc8028,
  0x80004717d590802a041eac009608001a51ae2b0805808013452691c080660808f2300b22c802a0800191671fa0801e08016070035948012762240009e0832be7000154801c02805c005a0804d05000b588020080035902028880a008004930101588002081b34f00124480340801da50812c48006080139d037aa0804e0845aed000084809cbbbd1400308c5cec004208038050739f8801808023ef001f388008049a98000a63cd740072086286100003080180800233011a0080600841bc900024080620855a4000a08013bb005d188042080082100b13c800c0800f7f021bc4803608450d1000060803205c284002e0230a000ae08020690028bc809e05ae18015454c660001e251a5405d21695800114080cd6300401880460800871001b3c800608067df0215408006085615f000294803c88703400020835285000098802807ab68000808164110012e880760803c7103e96480980289240022,
  0x4de54001208578630000408088080043f21c030805008001df0206f0800a09f8a4b00000c800615cb10003c7be328002a083032b00036c80fc1c440c003802b264030675997005a007c930003a0804f25000b94803c14b9ec00080800b030377bc800a080002b3dfc20802a09df8c00420802a830037f8804a0806b8900127c8046080004f1400b8800c1da7b000360800859262584802008003d1080041900bdc500120804645012c80801808007551939f080e4080006d080008b15b3c90036088931700005c8040080c2a7000dec807e26ec20004e0831cc001e0be2480008080ec4d003c2880542cd4f0001c0801085003bb88044086f15b0000508028080004f08000f14c0e01007808016af14ebf08078080029504ae20800808016a90459b080826275f4005008180110001ac814e0800ed500e910802a08000e908001bb0be14d010a080092500b7e8807c08021e50008d0833e338cb403d808000bf08002dd01d8ad001e07df38000c,
  0x20f1cc004208061ff0006008174080083f847d58851e337f3400660800277010d3080160802ac501ce0c806808145c9003554802e080152b0545b8801a040eac005e08005952d1968801e080006d0380ac801a0800161059e48803626f9cc01203d8ee400700801edd07f5cc808c76f154002208000ef0839108002082b01f00008c801e0e64b0004008a69000f00802113002f70802c078298000a08081af00027c802c50e6f4007632bfe0000c021b280012d2d1c4003008000530800185050a0d00362393e800f2081db210000c480a6084914100007882a0080b6db0005b88354080006d0800301165c010126033fb400d801c4c4009c1e9984003e02b6f00030b0eeb00018ae7c4000120dea5400240a54ac0054a786fc003c03059c000609f398000c08011d101d470800c080e54b0045988024478bb0002408001af017b588042,
  0x80769f0024808102634354026208002a5037488813a08008e9219ab48022080428502af00805008011631808208010080093562c04080180800a8b0ec91081be080429d00089c801c1aca3c00fc10a5bc003c09aa64001a08073df0034a880301061680006080121d00551c81f808000c77c3dcc81ae045c000158dd0d50000604fdec002e080246b000a68807808013d90078d88092034bac005a221960007008000ef023940819a080ba170081dc8124080102101887c8008080867d007a74808208033cb08c490802002abf0005808015970054c08024080800b017cb880981d42780058cc6fa8001a08011a70dc6ac801c0802fdd007b6c804e080028d0df6b080320251fc000409ce4c010a08014b70057d081020800cf100211c80340813fed000924820c7243dc00300e4e8c0034166464001a08003f100451080522c493c001a1e64b8007c0800a1f00bac0801e,
  0x8ea1ed000068800a08038d700105c8020021664005808002572e40c480020962a4500001081322e0b9400b807adfc003c13208400362229d800368261640006080079f0031808048080075105109080de08000bf101e4481f401e23c011a0800119076da8818a0b439c001e058cf8003667c524002619bef00036080bcab0093f4800602ee280030080ca370007b8800a0800239008c7c802a600630006608001390540cc8014080094fb76454814208060bb00cd0880320c60f402d402e4f400740b3bf40040089b6ed00002480ae080011901f03881a00800b23004e08803402ce20001873aa90009e9cccac0010084fbe900017480608b16ac00366c2e680014233900000c08c59a70000288096042e3c013e08001cf057c40816015c48000aa521b240076b745c000360850e6700032480320553d00078,
  0x4b629c008e20f9b80030092b869000018800c0a52d0004a0802b4f026e04803608075bb00ffb08066080038fac5b0c812a1a2b9000b61b3cbc00280812deb00065480260802479001538800c1eded0002a0803cdf000e5c819608003f500afb08036024c6c001e08004093039d88002080f42b0006ac808207df40001425d378004e080a91b00338c80060388f000180e6d40002e08007d300557481b808018850023d48492cdc010001608000e508003370273e5000e0ab4e5700000880720801d21065e34804208d5b7d000020802e080238f00099c8036081948900019880420800425013fec8018080285d05c25c80260849a3b000338820a6b101c00c60e68b800282e5678001e0800907013c5c8066080009508002dd02772100442cdf38002e0802947060624807e04f200004208017bf0249b4800cba96b400ba080116908667080a23b694c002c08e3183000034800408005ab015774804a,
  0x800377030a68800808076c3000c08802a080c3ad00461c803c083da4006a01c3c800c2cdfc9c04c20810079000550801e0803103002864802a08d1a91000040808208024f500534c8038083ba4f00005c802a08001cf10565880040800709022c50804e0805bc0110073e14002e081e793000438808005e798004676fa640060080007f083de4800808016a9045e9c81063f7770003c0801163000e288006080092302c84480080820d2b0003c4802208006c506fb2884da080032b5b9f7480361c7a18008605395c004c4d937c000e084310900032880483fbff802741d3f40014c080031d070f18807c0800d03003e708002081a19700008c8036030ec0009a2e0adc0072081f3630005e88014080025f830c8080300834f550003208012080370700164c80040a0e6c003203b5d0003c5acb080028bb1aa8001a080060d031a2c801008020ed0009e480962970780482,
  0x807907001390802e0806cf5000444803801cccc00b27c9e00000808af8a1000050801c0800d5508e57880a208004190800737003da500d208000837fdeb080620800c5f0057a4821408070ff000384803c0800fa70137f481ac08014a10013e480481b083c001608291c70003d880144efb90004c10000fb029f88803e0800fd90049fc801803b38c00dc082557f00008481b2080042d0040f0801001df70009208030ef001b94804604fb0000500806c550019a0805a3ef224001c0803ae100e964801e080357b0594a880360800185141924801a08258770000f88100038b9801640801ca30019f082bc080071f002d78801408054f70013108016074454001a08006d92d90d080340801f0f03a098806208026b3002a8c8108080014b09cddc80160803541000eb880600800199163b18800e80a4340046080001708003fd268b0100360437f400f0111c54007e08001e711bd588144080062b018a5080201fef50002a08223a500038c800a,
  0x802be700926c80060800ed10b26f0800608128a10016b480102c0b14005008005db0197bc800c080f3c10007c4801e0806d7300527081fc0800a8b3864188086065cb4002ea2981000180c2e80005608029e300dad4801808006d34cb2d480be08016090041588026c4b0ec0016081c9e700009080180805e0d010380804208051cb00069c800802483c001631d4c00044080090717157880422262dc000c0802ed30005b4803408005bf008f1c81e2021950029e080062b008514800603c618005c1beed0004c0827fc5000228806e080049d00847482820801f4b003db8812c0800d811b1ca080841b2af8017e082af13000054804a086e5c1000068801633a02c008404014c000628531800020825fa500044c801608199f9000108802008004ff0245d8800a080262703a1f480060450d8003003db7800a2080016f865c2c8020a5bc3c011a08004c148e420836a04b594000e,
  0x80136700cb6880340800029080003b0a7581000c2c14f800800803df303e468801e083343f0006a4803608003e502fcc0807204556c0028200000772c7bcc01a0205b80012a63bc4003aa08fc000c2080e521002bf4804208042f10023c880ee41bdf4026602153000f608146a10010ac855c085177b00003c804e08017cb000db080020805a290006048036067ea00072080161300a81c80420331b8002e080006508000c55c0f95006c1dbd64002c080bf5f003e54800c0ec47c0004087789f000054800e080371b003e90802a080028d01196c800abf93b8001e1b102c0006986e8000840802b3300640880ce4c29640054478e2c010008014e3008d9c806608c7a80084080175d00dda080c0083e4e900006080422f871c000e082b90700074080040800acf5e1d18802c02e7e00016080180719e774802448293400a20802c8100ee3886780800fa1001758808c195ce00072,
  0x928ff80080142d780058080485b00625880420a0764006041966400c00800649002a0c800c2a77340008414d540046080cbb3003180804408149c5000a78805419b970005e9a406400240800d3d00fa5c801208001f3007b1880500800f6b01431880421035ac0010080010f09ae9c80720800013080004f14ac01002c080013d00cc28805808100b700142880960800d4f0088a4806c16f794005c0800eb7001874801608001070299708006080083322aa3c8024081784900039c80260800e590011b0802a0805827002b648010091a6400120805d67022cf8818c080015d08001d300b341015c08016cf0280688714082c999000660806c0813af500058880260806b0f001aa4803609c0d0001036fe70003608004c701b5648042080a1110012c0800e08014b1004054803024808400280e95bc001a08004092fe6c080040800c07011658803201b754001e08003c70955488024080413f056e9080840802b5503a2288030,
  0x8046390042f880041000175017190802a02463c00e001ec8c000a0803c4f011028800c0808c530002d080260800e572723bc804226d4c001840522a80186080006d26dbf4802a08e753500001880087b3818001e081d1110012448006088eb9b000080805a0801cf90038e480be02739001a4c340c800740800af10072208018080521b024a10801819e5c000120801d63020ecc801c0803d7500d01480148e84e400060b5990000607975c00c0080561501ef0480ac595284001e0802da10a2510802c4f7948001e32b114003408001cd103c2c802c0803aeb014a34803cb36a9400420800e4b612c40801808016bd006ad0800608027c1000ba4800c08001f701111c80300806f850028dc815c081c6ed00023c807e08236f3000088800a081152d00024c8012080022300daa08008147170001207850c005208000a7136488804403784005161155940162080024b00c5908094,
  0x80013d12727880380809b9f00c2c88034db4f20000c0801bbf090be8805008010a5001b68801008008dd007db8803c86bcb0005408009eb0081a881280805bfd000bd88052080004308000890a887d013e08142bb0002e8837a0b897c001608195d1000348802a02a6e4003c08024af02fbbc8006080749b00a080803e0800aa97fd0b4804802355400167118b8001a080026b2ba6248004080399b00b4cc8074020fe400160804a030003d8802008079ff001438806003d0b80048080033d02336881780803a7902b848801e07ee3400a20800745754608801e09f45c0140080096b04c8c480ca373de80080040448001c1000029b8b6f0805a08003d703507c8002080ee81000b18800408015c104e990800808007ed008360807008059ed0009c0813a0828d1d0003ec803418a59c049208045530003c0803ea147ac00120d71e0004e0bb171f000004800408000c101413c802608019b1004b5080580800283080033d0130810014,
  0x808eeb003de480d00611ac001208015970011e8805a031a94002008004d50357dc806608085a900021880242740600100080005315d7a08152025ebc02d00801acf00173c80a21630d80036080f20f00308c804608005b34b53a080360808369006f3c80060d339800060800b9300420c801a080035b042dd880040214e00030080001f0800293108841006c08134090004388012083f8f300041480060837775000108800e080e4af00082c8070060aa4004a08023290c3478821c080765500377080043c6348003670f98c020673e3d001f808000a708000e5073d010022030a8c002422d4fc001e08000891abd5880680b40f80070080cfb3003f4880f801f41800cc0803cc700b5008006081f34b000f948010080295d00093c80060807ef1001ba880cc0800c250014d08036037bb4001e0806ee9000d68801a09854c00c679e4a80166080004f19e9fc804e08000899c50a0803e080124700314c8016,
  0x8001f300b7a0836c1f96b8000a38868c015c491d3c009008001910abce4802a01f57800c60834cc00ec5055d401bc0f4804002e08001b103b550800c0809efb000ca8805c141d4000660800233006e2480102176a4001e79c368002a0800c9503558c809807991c004003a80c000208059ff021bb0801602dbac005c77f554000a03edd8004a080079d0098cc807008000c108003fb018ead002a579570002655d6ec059e0848b71000408836c08078250003f0804401cfb80010080a2d7000498800608000b508001cd020c6500140814ab300382480300804fbb005abc802808003d7155cc480260db128003a0808f5300d83c800c08053ff0254f48020080b28b002174809c51d45400164ba668004808152d7001ae8803e7595bc003613bc5000180810693001340802a080de1900119c8006080430f0013608096080065b00535c806608018d7002f9883de,
  0x8020b10026c4825422b32c00ae1fcdc8021a67203c0002080074f005e00801c06a7e80012080021d987714801e747fa800f208002a5007864800403abcc006c080059f02a48c8020081aa4d0003dc807808040910007c4801008003971640f4802a080004f09f900805c02a5c800240805e1300500080c012c580008832c7f0003c627888009c215f40000e0802221006cbc84f80800223006cd480960801517013808802209495c014a0800449008c10803c56b6f8001407f01000461037dc008a0800043145dd0800204aecc005e02bd100038781fc0001e0808015016c34808a080759d000df0814a094fcb9000034804e080076d5378c0801603c624001e0805fb30008888012080370705cf94802c08123470001e48058491db4001e0801aad009b70803e05834c000a080307100cf608018019ef0003c080001f0a2ca880060800935164b2c80e6,
  0xe5ee80018080d9eb000638804c037f5000800801a3503bb1082340806cf5002498801c08000c7017d90806210e0ec00ea080013d09f66882260807de90003b480921c5ce80034080001f080033b130b010018080ec210025b080124efb340020080351d0265cc80c4080cd63006234800808011151a7b3c802a08008e100de80800a98fb5c0014a4e0340016080019100dfc8801e1f985400440820e8500008c801e0803f590003e880d23764b4005208078d9000930804208012370709ec820a0800a670016f8843a6a69ac005a88ac5002220804b590024ec803c080e42b0063a4800a5c0ac00002080d9790003ac803c094569d000014808208001c1008ac080300800067040320807e08006550494ac803034257c00321de9a0008e03354c001a087d1f700019080121db10c00040368040032895ac0001208008830039bc801608b801b00009080a2039f24006808003a9113a7c8310,
  0x8007ed0031c48072280c1000540824b390001a880881a0c5800380801421386c388036080801d00d7fc83c60802a9d000730806c01c9480022081cd2900054c80125c49f0000808003e5035ce080660800e274cf52c8004040a34002408036110715d48054080064100333c812608015051d9370801e05853c00480c554400620805b0f00ad00805e080085945137480b62e0dc800d6080010f07ca3482c008016c3001dfc80ba0801da50008088004100001308000ad439e91001a091894000c080029300bc848034073c5c004e080026b0aeba0800e1045fc002208031b1005880857c0800f250060a88008080399b00ad9880465b2c3c000e08349e10007108018080062b0a8460802adc95c4000c57123400280800f6b0773f4801208008dd05a3c080260372a40016721758008608ac8c5000044803a186c1800206203c800060dbca4006603e51000580816000014,
  0x800c732fc19c80fe101a40007004a3a0001a0800d8b04be9c80720800dc7048ad880ee0801cb710dc94821e0e0b1001da264eb400100800ceb0294cc8024080009d08001331c4545008a0800265010200801a65e0c401cc047c1c00c22ca2f0000408007ed6381d88024556020002a01c41c001401b634001c080035b00b1b4802a08002ef0052f88020047b7800e40800b8900b270804e08071cb00a48c80640e8adc000c041dfc007a0462a0000603911c00840800c9d00229c80be10b5d001ce67bfcc02eeb26f980042081c1350005c48042418a10000e080259d006f6480287ceaa4001e08010690033a88020c2b5c8023808001990e6b98811a01bd8c002a01c1d000060807cdb00435c802c08013af055084803c0d61e400a601cfc8003802af38001808015111a83d8801e0e5f0c007e0815bb1001f10807e,
  0xb1dc7c00a60800397025a5880b608001e7008c448028080ac630054cc807e08077ef00c600825a4563ac010223585800a609d50c001a9e7fc800040800f171cc740800802a010001c126a38004a4d207c000a08567a10000308024080077300b658803008b179d000048807a08b48a50000148028028d34006213c3a00088080017b025a708134080375d0073b880280804e9500040880240906ea70000308024089ee6f0000a8800e097f84000608151750016608028080052f6208b080920812125000104833c0802bf30008b480cc14f194017203d48800200804121001f788010081f12d001158801e080005902fdb4808408000e301c11c805a04ad6000bc0800053080074f0488c900040800557012360800608a0a0b00003c80d201d5b000fc080275300a6c88044047ef000480294e000240800d016d0298800c08022a30053c0807602b374007e167c5800aa79984c01e4,
  0x79f73400aa080c51d00089880a2081320500145c824c080181308ce4c801261196804f0080005908000e9113e9900d4080c665000160806c25bc5800100834e8f0000a8800c0800b2900de30804408011f5000cc880340814d5500096080d20800c9500387c80440802627000ee4800a18b8e0001a04b214006a75136800264571cc00402245440002084b56b0000f88022037134001a082b8af000130800408017b3003af880600800d2b0020b8808a080474d02c0dc800224925001860805a7f004094806008018370105f4801208016191d6980800a080013319074c800c0617c4022a080011b017900822608000a308002c5019645027e080909b0034d8815c08011c300370080e40344a8009a0800a999456cc80420803119009a80800c080269f0365888012080019156b2cc807201a520000c083a780032099ff4004008b4dc00180803c6b000d14800862785c0022159f600038087d7310000508036,
  0x1ae1400320800c5b77abf080a8080008b22e400804208015d7001ec4805a02c468015c03b090004c080004f0cd6f883920f964c013e080bd71001b088016223d3400f0080061101cd1c801e0800ae700b1908050b2d39000460800c250243cc8006092767500001880140808ddf0006d080101f42500014080023b1287f880a607380c004801e774001a01c2b8001608018f5027894809e337a500040079cb001701a0db0021686692c02e00801ee3014a3c801208001010111008006d34f7c01142a25ec0008080a3a50002d4804817933c014e08012310029d081ac0803b230068a8805208193a5000c9c807808002e300bebc8006143a480036028fec000e08e458700007080102d4d700018080045500abc0802c0e56d800c084a1a800300801639002578800a08645400c6080649f0044e880620800bf50a2be480040615840030,
  0x619524000608001d300e4f0801a0802c2307d3ec806c5562ec00640800373080058f00690d009e26ff20006c080392f0060f8803601d6a4000608044a500c5f0807e1b922401000c0c24001408005e707b64c80723db9f8000a08048590019ec804a94fd60039c08000a3053fa884e40800d8d051f6080720801afb14c5d48006080187103fe10800e076384001e31e99800040993300096080f84700069c80140800b11aac804800608612ef0001308040114a50003808006df003500801629a75c002a080121f383e80800808033f1001810803408002e70b6718800205e2bc005808c4cc003808055b700065c80b8080470503b4e4802607bef800182af63800240800c831ac6b080a008024d7006630802606fefc0004080169f00582c802003d1b4007608038e30183f0800627f0e400a23a03e00096cd2abc009e0882c9d000128810008390050000488042,
  0x3f1ec4001e08002c5008dc880060800d03012af480306dd2ac00c60d147001540461b80036080022d027d8c8036035cd0005406832800380a27291000008802208018d700e8ec806e1fe09800425f069c00640800071080019903bf1d03060805803004e0083a204104c003e080063d1342c080122e901c0016080009d035670803804da800022076bb4007402e5f4003024172c000a0800d851a84a080787fc8f0004a08010f10553dc801e08013d50032e080240812b11000fe88028080443f0007688054341fa0007a080676f0086a4805a0a5cff300000880046bf310005c1ad218006c0800287013a2080a008003a9005b2080a4048518004e98a6ac01601ebd3c050008003a9008c7480fa080008b041ef8804208003590535ec801a2bc1f0004c08026050524b8801216b8dc003e08000252d8138801e0800e7102141c80040987c8100000c806c,
  0x800b992bf708806008bda8015608001bb009ea48184080314500d8cc803c0804f7b00236480c608023d509db00808c323d8800109af39800505f9e28004008019a9002a48803e080110b00256c813808008dd008c6c82ce494760005c0800eed4a5aa8803a0a91dc004a0802f0b0573e0800464a3b800aa81970c002a04231001ce2a6d6c000a0c2d00001a0805c4b01cd4480220803c970012d8801a03939400b408029ed0062b4809005be5c0034080759d000324808c0a32ec00760813f55001da08104c52048002e0800aa900672c80a208005d5963138806626327400060801f67070aa0807812f990007a29935c01900803551004c2c84a4d6269c00363a08d8008c0d67500034080157d05e3c880149f7780002e080251303519c8014080024103f3a4805a0800599003818808a56634400361fa258002a08006df0303348018,
  0x800565003a488036081d28500012480420526e800ae080305b02a43c824407b03c0018083c197000054800e08ccb75000038804c0800a85001920802a080316700146480a8080409103945c82d002142c01320871a79000108800809be73b0000088052c4142400a806ca740044055e4c00ae0805d670002b08060288e30001808002410b822080725caf140018045d540012080039708006df005f79000c08006850154d080c489aa980020603da800780485080022080243d001e5480563aa278002a08d8a2500002c80120800283114310807608000c508000f11226650074569714018c04379c00040830d3f0000548006080007f0fb8b080120800b57003b34805c0816f5100187480360800a9f298528801c08168c10021f082d6080025704c3a4809c0805615007a04818c0815fd7002ea4812008000d3041d9c80e6ac341800180800d550014d88012080052709b26c8028080002b0b63dc80301c4dcc0056,
  0x2c1f800221de7f400a20810b7d0004b080f872f320010e027f7c007e084875d00008886701a7a68000608004e101da6c800e08000c50800313015141007808003cb0449b080840b69c5900000880060801ea10d6dbc807c081bc9b0001bc8018080079d15681c802a080065b3780c0803608041cb02526c803605086800200800089021a48802225266c001a090e25f0000508048096b96b00002080520810c3300123c800608151550002d0801212f6840032080aa590009688010c10608003615cdbc017c0800445004bd481360801d09005f58826408007d35b707082640802239001488807808009f7040f9880060806cb30033e4800608001c10a18e080740802065026818803c08000ef015b808030036b20004609acf0b00000c8054080cd31001a34801e0807163005bb080300bf310003e081ed85000a0c800c0804043028ae4802808046df003e4c80540825ab3000b34805a0800a3910bc30800233da9c0018085256d00004c8042,
  0x4e1500026094dda300001c805208013930512a080f6080006d08001cf12ee2d00840800e750078e48008080f377003cdc8030080982f00a11480540802501008f5480521a85f0004e84f324000216fc300006080364d019c6c80040515340026080009508000c70717b100665fa79c00280803ae500c1ec8006d7f898002a2e9824000808011d70440d480d00bfdcc01e2080017b036740849e0c5974001c05706c02d80802089018634803c5d6af4000a0800a97048870801e080bfe30009cc804808024fb0563c48044226c4c00c40805c770004bc802402eeb4003001dd24002408004cf08005ad003d75003008367f30001ec800c08000970222b48006080016f140dc08002757e8c001e083d6930000808094080130700520880181072980086082751d00095c8006080259d006530801008005930053708012bc2a94002a08002a11016e8800203887c00489c2f9c00be080037701072880c8,
  0x56f5000060aa51c00941e467401fe7ce120013e080079f005b2c80080801915005764801820b12c003c080022d1e179c803401a0c4001408005db0baddc803c051b7401840f28ec0240331f5c00502bd35c0036b14fd0002e080166f00606c802060f3740028140dfc00c608db1b5000018809608198fd00045c80b608000170a5500805e52bc0c001a080258d001450803439d6980026902fa4004e08001b703064080f60a48cc024a02454000aa080e831000b2c804603af200044020ea80018ce0df8001e1d3d4c000a0800151052488809e0ad87c006402dce40140080005329848484420805c4d000a50803c080018d8f6628801e0e220c000c0814033000cfc800c08000d3052a04802c08014e7000d9c80188f0cec001e0802635006e08801e0804c9903d7a4803405c154003208047ed0290208028,
  0x801ab911bda0806029b620001e45cc8400fe0800c310bacc880640c4e60001a08002e30a20bc807201f8680178081a245001068800e0802f6f00889c802805a62400363813c0001402d088000c080044312638080180df490006415322800560800c7701249480286c8d9c00c6080007f081f008230b0236001242f9a1800980814aa90000f880a0081258d000198804808079910055688120081e107000be881ce0803d370003b482880801ec70009548020080051b40418c80360fe5c0000c0970753000028803c08000fb08001250d45d100121805440024dca2fc003a08002e73ef2508026c935ec0082080055d060900801201cf74004a08000b36e2f28808408011f502014080280806449000c9085dc080026500ed788060080010d02a46880020802ea50007ac800a04062000080363d00046080016f1f278c8072080012505df608006080050900738c80480802f45001f74801a,
  0x44e68001e0802d6107aeec81400801e71060bd48028080035901694481c20801d39005778830e0d087c00660a163cd000010803a08064f90002948020087ed4002a8ef988003a08099bf000bdc80560b4748001830c08800660652dc00d61d7fc001d06bfde000a80800dcd032c30814e086ba1f000024802c0809ded0042bc802e0a1280001808000c1015510809808002b3211060801c08c1e290000188050aba178000408000615901c0803816dcb0001088299000428d91a4008a08a828021201f3e40388080035500482480120802d9d007bc0805a2a42fc000c02ee6c00aa0805cc9000e20802e0802a4f0020dc807425d49400a00a6f740056080eaf5000190805a08014590018ec80120800fef003d7880341c42b0002622ef14025008000b50b39348020274c34001e231a28000c080095f306e50802208008ad2aff3c8006,
  0x1e8e4003603cf20002246eabc0026080079f0055f080040816b1d0000d8804e08039fb0008f480f00ba3e40002032df8001c080052908dab080064bd614000c79cc8c0110d07284001c2918dc00306a41fc00780800dab023544803e08001a30ab0b8801613083c00060804d1b000b10805c08000fb011ff88034080111500cdb0804e08032e9000834806606d1880002492544005e0802cad00e868801827d548000c08056d5000600802605a5e4004602d01804ecaa8e9004760417ec000a0599100008b0ec40001e082d665000a04804e0800d3f019e88802a08010912beeb4802e0813cb5000288802c0802ba9002c2080520803ec3000534805018cdfc000408096e500048c803808314d10000a4801808004ff00613c804862a4940028020b5c002a08000830ad9408012080fb2f00030c807a19fa38000c08004c1018a908004,
  0x800a7502b88480240800377007b0c8012082222500051080240a6d58001e0801dc500cc6c8056080314b008de080900851df3000100803c09dedfb000008800408002f99be680800608007f7001d7c8062080123100f1d0802808040df01a3a0800c08020a102560880621275f4008205cb800170080026b119360810612a86c000c02151c002c0811a7300056c803410a3c4000e048d600004080215f00211880200802f45000a28801809e258000a11eb0c0078087ef4004a08005770b88b081e608005d10154fc81680eb0c404420800823c58770809608001e701d0f4801e04f75800540800167013e60802a080177b008f3480020801127007bc880c408228c70001808068080263f001d308042081248b00157480064524e000220870259000024802a52e798001e080000b19bfcc80a808010730cf09c803c0800bcb044b2c8050080348b079b2c80661d7298004802aae802ee08036bb0005548570,
  0x81458d0002388006080019900d90480640209ac000208000fb369e80805e0603fc000608024df027c18806c08002b35ee0608014a02178009aaa3a6c00240800f0d00cd2c825208bde2900004880bc025c6000c008008ef00a4e0803c0801de10cab38802e08001fd0c279c82acb8f134022808005510837cc813408054610047d4800c27bfbc001e8cb53800240802c23018a60804e080856f0001fc8024095176300001c802803d1dc000e219770001008024f5000e708018591d8000020813e1f0005b480127c18580048b3cd880028080010f01cbd8802c0802b3100256080b20800a7f1bb90480142b43bc000650105800c40807e2f01740080564fa63c00520806ccb00c69081d6080049300be248060342c6400420ff2c00004081228008c3038e00072bc7e8402fa03d618031c08000f106243080bc08002f508003370082e9001008176f5000228801e,
  0x813a2d0022e082467d850c002a08006ad005b8080f80822549000eb081300803a4b001fb0801e080738500636c80907ad864003e0800aed001d38800401a01000380501e000360805bfd0008248078080127900194c80a60800065775d5880260800d55080b6c800c081d311000244802802547c00205ab6d40048080092f009fac80120813589002db0804ed268740054623d5c012c2667bc02ac119dac003402b5fc008c08010c106f6448046080006d08001330220b10090080122b115e30802c28f418002202742c0530080a6e70088cc80405a324c0006080018508005290153d900660815391001ddc80440964c400520805e690009f08008590ba000220f951c000808000bfa1f17c80dc080012508001371cf4ad002013e7540010080017b00a17c8012071370000e0801ac9002edc8046082df1d00031880841958a000121fab8c00a20802849004e1880d208009a3bd1a94809e,
  0x8086c5000618806e080103f024d4c826408009891527c4809408000b36f6a44802a0512b8001e18d6ec0096080026b069ba0802a08024290009e4803608030e5022e60805408057230006d8803ea5fb5c000a22d8980006080076d0f23dc804e080262700c3c0800608000fb7b354c8042080446500d890801e08082c70012848062080da05000290806008005db051bb0812c08012af01a85881ae08102fd001d1c80e459c27400140b9e64b000004801e1a12f0000a080330700498c80242065a4002a08000610baea080de08016c30028d482f00798dc0198080215f0caaa481aa1f654000040800373055d5880660801051515db48018080040f06a254800208005770655b880480801c0900edc8801c0368d0009e02f3d400f60394a80006080072700c92c806c08f797900001c804c084ec1700032481b2139a0800a6a2b4b4005408016bd0c144c805c45770c003a080443b0005e8805a0801c4500b7cc805a,
  0x8008bfd963c0808209dbe400600a4d39d00000c802a04ed6802880b13d801be1408cc010c080442300672c80120c4c20001e08019150fbe14803e08005d101f4f8800c3f6530001c08022db03ccd88048080009d0c9408801a080326b01168481cc080993d00713481bc06b304000e2ccaf80006329a1c007e0801843048da080160809cfd00084c80140801ca50085e4808a100009d130678800c08019b10116e0800c0800b93003f288006080bd95003c1480a80802467002b9c8070a27c2c00f208114a7004aa8813215bbb4001608036bb005c58804e5b83b400903d878c003c080420504647c81e20468e0004c08476d100025882240872a550001c08028081b0b30007508002080259d005924803a076de80018080015d08002390d3369009e1920440016062b2000b0080295d06b90080cc08062d7001ac8808a080157d001b44803a03b160004808013f90606308012080fb3f00050480a2,
  0x47e0dc00461ee5b000ea10f494001e08003d167fec08026080119b004dd4801c035a84001e080eea3000780801e08008a5041514800c1beea40012080575f00070880260801cf300344c801608368d10000f08012080010f079104801e04aa30003c497e68000c080001d08c460802a080ab05000594802a08000ad2e2bb880d208019310011648006083517700007880e4082d1f7000180807e080beb70008c4801e0800821017b68806e0803e77000acc80f40802cef01869c823c081ac9500071c8048080939500b3e480c6088f9002ec0802975007c9880b017f24800246fe7d0000c139e6800700800e95001398801208006fd013e9c80981d59e4002208124ab000120801808033470018f0803e12f6940054080397900514c804c027d14008a8d732000140800b65341e28808e081ee950000cc805a0800125012b5880e63590d4001208714010000f8815408004459d79d0806208016390081748066,
  0x8006fd14e350800c081e955000168809008004c7080069d00727900c809d5fb700000880cc0be330056a0820bab00083c811e080096b00a14080a204067400786606b4009c08440ad0000548014080121d0fdc8480240820bc7000efc800423010c0042080059f007ab8808c08000c5096d40807e080f5d10010f4800cbd8f8c001204472800d6d3ac4c000608031c70136508068082d34f000080803008003471852a0803a0800067067ee4801214f05800240802fe70041408024080009708000b3058279002608006d3004184802a0802ae3001fb880221c82f40050031bd4000a3a8ba0008013de6000640801b4102752881323a67ac008c080260f0031548462085f5b50001b883600800a21083cd880ae0802a9700089c80100803bf500042c8036c8b0b00006080262900180c8008100002f4e1594801c08001190851c480020801ef702d29880340801c2d01deb08038080017f0800287013881000a592eb4008608031ff01a1208042,
  0x2c4a4000608008dd00ea40803c080017b57add8803c0bca50000608008ad014924801208001df0112a0802e2fae9400062403d80018080161302ad68804a01c31c002822166400240807321003c24801208854800260f32b4000c0810e8900019c808253ca30001251c714001408115430002448126210698003c08005d100914080100800af10049208048080013d36f81080084060000004090cc270000188036080244d00270c807ab033f8010204992405ac690244015608fe0b300001081a208002e30182f4802a031698001208048cd003bc48014080109102f47c8048080092f759f448028081e007000c54802008000adcc03148028080003d0e889c808a1066380014080254304b8008010b8686000060b9574005404544400680806fbb013ec480280829f690002648066080120d1959c0800808729000280800abd1355a080b0080095fae87808028,
  0x80005303c1d48002080035b021830804008005b3005c1080200803ec9002f30802a08009490143148024081b6cb00106c8018188e1c002e0803ca7001788800c0800233009ab080440829f2f0006c8811a0901dc0034349e6c00443696ec004e082f3e30009b8801811f188001e038bdc001c03a50c004808052bb011ba4802a080134902a36080180801609045f90830e08076330010048502338250001a1a132c002a0800a1f5371b8804608013eb050ba4801803990c000e080062310ddb0801e7b955c0004080931900258c8014081fcdb0010dc8030080125311c8e4802a28aa7000341b0438004222ca04003e2ebfe8001c47abd0000c0800595019e1880d4080071359c4d08010896250010202193c007a1ee67800901bf6f8003a080698300321c83a2080032901b24084f828d550000e306634001e02141800185431a8007e,
  0x8004eb1d9b7480260e3de800c003a59800302a2a58002e0812407000f84815c0905af10000248024080010105a5348002080103900cc8880549275500004080005304759880560807807000afc80065f681000480806a87011f00800608015c1001bf4801816427c000a0313b0006e6b7d0c00ca30f9c001e00800df3266b808210030c60009c078d38036c080074f02769080aa0804b6d00b1f4806008006fb007b34800c0610b400420800869005560809008016ed010580802408001e701f4d8800a05fd5400a402651c002e08048a1007380801401b658000cc7aec0000c0802a1d023db880b2080214f0eeb9c800e08113cf0045f8802402ada000360801a2f00257c805e203478011a080094d004efc800c152cf4001a0d443800100801c19020b088012092bec00320206b000a0083d5d300009082000846b850000b086760802b3d02cc4c8018,
  0x807b9b000284805a01bde800060800cb916bd34808208d698b000018806008002f900a608801405954000420817b9900026c800c803b0c001e166948002a077aac004208077ad003610800c0835e75000088805a08852d900004c80160825f510005b88068080edf70007488100438588007408005cf0a726081e0081a95d00046081da06f46c0252080a603004988809a08008ad36a4dc80260800059289588802805c328004e080134500348c804a0556a800ba080043f01b104818a1e57c0006208029d50bd6dc80160975f0001e081117900018c8006080307d01ba98802a0e658c003e0801181001238802e08000c103d4c48038d2ad2400641d223c00320d93c00190081526300066082700e67c001b8082d4af0000b080100800b29002cd08036026c340002080197900e7408058080008b20a8d08020032b9000640aa4d80036080cb0300174c80180806d0f00d62c8174,
  0x82ba77000270802c020ca8004201a2cc00480800bf5077a7481183a08cc023a1220a002b4c03478000c61d860002846cef0006208018d700f74c80820226f800440670c0019e93fe5c00be30d218001441f420001e01f3fc003cb8a68400040802351007e9c806008022630017c480544a7264008608012470e0210807e0261d4013c080008b080020b0a644d002402da14008a035b2000380800191080038b019071001e0fc604000608000490359f880b282c614005c0800869048ae4801c656b74010e099ee8023a095c66700000c849e08000530cd848800865aa28003c61ba000034b94a3800780801b25006b58803008024050249a880020806ac9000b2c802a1030d0002e080f5350009cc8072031a700002080f4850000ec804c080044949d1e48002089723b000070800611cd2c00ae055718001e,
  0xd84f500002080f24000c08002f521c83c80060454e8003a0800d2d08a45c80182f34b40050080bd8b00712c8094080524b0006cc8036081fd8f000390804e0f72b4003e6da7580024080022dcd3b1081f808016070057a0816c121818001e08005cb00266480740801849000b24804208004c18d8560823a0bc8cc034207067800360800e8f0201748028199e3c003c6ddd54002c08517fd0000ec80060815647001550801608343b700029480180ab924001e0800527015078802408005a7893370802a080008b01d4b4803c0800aab0019d4809e791cd800822045f4004802af9c0038904564014e0806a07001f3882722c122c02bc10085400b40813f6d002ebc800244da4000900974bd5000020803c098e480076878c040062080020914e0d880160800a6f243294801a406cd800b8080005980ab28801215ccb4004e0801af3005628803c,
  0x2d78c002a08005bf0188d0803c080051b0225d880aa0801fbb0e306c80220801fa50db8a08054080003d0835c8803c0803fbf000540802008306cd00028080466e2404006e3b6e88001808003b3075bf8807c0d2630001e807f24002c264154002a084a4ad00003880181000f4d001808802207dd9c0002080c2cf002b90805408006f7132cb8822c1614f00162080003b120a7483740801e71001a9c807e19bb98011e08fff4001408003b9009914805a0ee490007601d2bc00e4bd94bc002634b3b00018247960001215b83c008e08000b32552a080300808957000f00801808000a7080017521c3f1003208005e705375c80602d544c001253f308004029e428007e0c404400681285b401f6080248500945080ba080335b00d41c8476274c30001e0803a7900055c80480cc090700000480a6080004f1d7e288062030e5c0036085dc1d0001e8801c,
  0xa54d60000a08003df4bcf54800c25a01c00b6085dfcd000038802e08007c35c6d3c80540235a4000808090fd00413c80541cf94c00100800da33e844c801ecb0f70006e080015b102c64803404f644000608007bb6db060810e45a50c003e08028490020a8802a11396c01560ee55802028e4244053c0818d31000c4c812602c500002a02de1400100801b37000c6c807208066f5005c8880060cb0ac00260803b5f01e97080420800751014edc801c081b179000a5c805a4a4060003002d780004e08007eb00540c804808000bf0140dc8050195f64001208172750004308004103f980020080258d01374881b408001011878608072081744f0001ec8008b7ffa4001e01ab7000b4040838003c08051f50019708010a053f0001877a4800260080bcb9001040833608008dd001cf480280800557005b8c80300800089080024b06a7350014040484001c,
  0x8002932064bc81860826a130000a0818a26004c0006070440001e06291c01d00801da7024944827608002c5090f68825c08000fb08001510fb641002a080103d11169c803c1799f4003c02d1a400300806839001f5c80aa0d16f8001e0804df9001454803408000710231cc800e03c508003abcaedc005c0805e9f00967c800408004d5015024800e2d33c800162a300c00aa08001f300a868802e2549dc003208009eb04ad0880040813157002610804a67562c001e5d8660008253688c00ea154338004e07bc3c001801cadc0024059de400ae095ef8004a068ecc00885aeba40026080ed8b002458878c080004708006a1044dd10022580ecc0006052200000e13e904007e385778001008083d70048a8803e08a6c4f00007c801e0800029319c30801c1422d800500745b8004e080708d0003048010086b51500006c800e,
  0x79ce0000e985cac003008088850009c480a0080103f0033cc8044080074f006c1c80100832e0300032480066bc1f000680829e270002e080f608018b902065c814408090df000454819808e69c0010247284001e08013d50053a0801e0800c7304e09c80660800101176358803c080008bb86aa0801808132f10008108018080008908000a3617b8100207862c0012c144448009a024d8c02343d7c4c004a08002e31ea538805a306904002a25e010001231b6440052037ab80014080003508002f504c94100820800977287934802c55006c00340805e1b002bd4802a1000089307ea884d40800301007b0080900800dfd06a6e08030080035b42c48080020837fdf00055c805a080166f004468800a1c0d940008080014b063c7c80702edeec001205cb20002009ac2310000208048080d6310002b0807808015d70023e0800608024cb02aa948018115dd4001030e4cc006e02bef8001e,
  0x16f19800460801ba700486c8032080bcab004b288048080ac6100b82880340209d00060080034708003d70089d1003e03fcac001607b558000e080035507fb74812c0802a010026ec80c008031ff0045ec80cc0310ac00120800bb9009878803a1d1474003c22ee1c006e08001b700f55081560808821004e04810046c7640096215ad8005a0847d4001e08003a9015eb880420800d55617d8480ea0912d2f000030809208025f7000bfc805ed74390001a080aa81000cac801c86115c00320c610000b29d434c041c080048102b01c80160800ed1003168800e0800de7086674803408111eb0012fc803e08009f5001eb8800c0802813002d20801e08009f701271c80400a5b3eb00000c801a9d88f0001c08008f5159b28804e080014b04c0a4803051429c00c2080040715c308842608001372f3fe480d0084648100009c803c415734002603d3d8000cae1c900076080003d08000670f7a950012,
  0x81603d0002fc8070080cfcd007ddc80320802bf30127a08018080009d080010d06c17100424bcd3c00460818883000960803c50c9b80030080388f02f268803801ed58001c080003d08862081e20802f5701fafc809a08009fd00ee0881fa03dd14008a08005d103802081f20800419661034805806608400540800641039834803e080297500db288082080052f9d35fc80140800d8100f854802808a5c400069007e0000809e725500001080480800175080023b00e9c1003a080007f0665ac803809363db00001c803ab81058000c0858cf100015080680800aed17a10080165ad49400a8080db1700246c803608011d1469968804802c6b8000e087b2f300016c80a603fea0015c0801fe1000a08813e08005b31075d480c2180878051412b1c000f80200b0003a02dd5c0014081ef6b0005148004d2e70c000e0800d3d0029508010570db0007e0800397006fcc8054080b6390039fc80080beacfd0000048012,
  0xd370c000180807a5f0002908024068308000a08018a7000a8c806c0800f4d007ac480ec13bb2401aa08004c73e8ff0811226a0e4005601bb20009a0806817018f6c807e080040f004470800808062fb0075a0805a0ccdcc00f008ab35f0000c483d60fd02000b4082787700034880b608001fd06f7cc800a05cda800480800a6f0027488006100e3c0002042fe80028083575300004880441dd8000012b541c40040040f2c0074080040f03572c80180b0864000c8144a4002e01c2f00002080fef3001b4c801009ca0d500000c805c08007570062fc802a0816c870009a0817a05026c04000800f0b1d316c801e01d550006c08000e901a9e880980263c80046bbd10c00140c904c036a08060bb0146a0801e9e976c0038210e14001c211b8400444aab14004603c25800140806f8f001f40802807aa300026,
  0x803eef027a20800e45ded4007e0a2fc2d000008800c3b71d000760aad24000e08009c71f82c8802e2a12240014362114002a271e100016cfb724005c08000f102e034801c080c07d00579c802a08020770b4f6080e6076acc00600800d794d4bbc801c0800239020244802408004b1002ff48068080817f00029c80640806c2b0031d4800c1ba224005027d5940054095c1fd00001c80220800101023e08801414f11000780803e770026008028080028108003970122d10014081272500240880100226680008b4ebd800ba0802f6f004174801e05838801f00802479028e78845c080094d034e90800c0e872801b0802c6802340800107772fb0804808000df0346208018020010008c08004fd1d168880283690a80008080dc930009c88034a64310002c0802ba9007fb8802408068b10015d08006081191b000794801c09eeec004aa8bc4800060801877001c048066,
  0x209e94007203d06000780846a89000070800a09dd48d00000c80240801eef0b3a54801e2fb1e800087ea918004229f044000408001070605dc80c61bb430023408054d1000be8801208007790045fc806201b3a000c608033790009a4809c0466e40018080142f187de4804808025130012d480400800e9b1be9f4801a0575f80034503a00004208042e3008e8c80e6d2dcd0014e0801d8900c3e483de08004930b83c880140804eb5001690800c63fc2800063f578c00160800a639ce5208044089034d0000288022966b34002c081c6930000d4800a07cff80056080953900cd0c804208061f1000c0880180800eed0ad938805408011d11b60a080a208087b300bf54808e08002ab00f240802008000c508b700802e080047f00bcac80960f223800b603b504003411a4bc00060802291066288802008035d5001628803c40372000ee08006490030fc83720823bb7000de08420,
  0x8001cd008e208036cd905c000e082501b00026880700800b9305ec98805008021a10d27d8803c08000b5032ea082e208236410001e480880800d81099ccc80240801a050f15b4800e1e97e8004618672c00180921037000024805c19a9140030078fbc005a080023b00a6a0806a0801c2707398c817c0803df3001b4c846c0a8bc4003208010c10012e8801808004b100c898803a037f5c002a080fe4b005ca0808a08003fb013224802a0803991004398810a085adb500008c80b808005ad0b813480620801b7f000dd0802445e918000a6bfe1400360939211000018801a08001fd00f91c80240866d0300010c802e080008933a770806c0800a13003b28804a19e63400a80709f4000c0ac9c40052080047f1be41880380802a8900390880341ab140004406605803280817639002bf881a4080102b01236082a2081ed210003dc806c01ec440016036c48003c08001af04ed20800808663b30000508126,
  0x8cbba500001c800608033fd009a4880420800925c2216c80123514a000601e1420000608007550281a4801e16e7e800d601d3c400ba08003ad003c7880620280ac00960253d8002a16ba84000a085553b0001e080541ed6c80054080bdb30001b0800c08000e50d56d8801408059e3001f90805407edb8003c08897000120809103005024804e08b8bd10000508262080013908006ad013d1d017c0e897c019c0800257008694801205b248004804dd18001e23739c000c0807fed001b5480560801a2d003368802a19d71c03905437b4000408a414001410d62c006608000950f4d088028080033b0510188002080340102999c801045f48c000c2a4cd4000c0d1a6c00de08004a309ad88808c7f3ca00148080151f00585081820586ac01a80841e9d0001d480f2080018508007d300e3c90058080042d099eb8804e0800aa904db5c803204f2680004,
  0x80357701491c80b41c47fc02d608003d1166a1081980800b23158a00804e18cdec0008,
]

theorem S0 : RSFrame.seg 52999677000000 52999677997606 0x410400000110500114000114100000414410014410104514400000110504114004114100504414410014510104504404010110004110004114410504104400014510100414414110510004500410114510500514404014100500014014114410504510410114500104414004104100504010414114404514514510114514404514510514510504114514114114400114414104110414510504114514404014414104514514514014014514414514514514514115555555555515545155515555554555555545155554115555155555555155555555545555555155545555555155555555554555555545555555555555155555155555555555555555555555545555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999676991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52999677000000 52999678000000 52999677997606 0x410400000110500114000114100000414410014410104514400000110504114004114100504414410014510104504404010110004110004114410504104400014510100414414110510004500410114510500514404014100500014014114410504510410114500104414004104100504010414114404514514510114514404514510514510504114514114114400114414104110414510504114514404014414104514514514014014514414514514514514115555555555515545155515555554555555545155554115555155555555155555555545555555155545555555155555555554555555545555555555555155555155555555555555555555555545555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999677 * 1000000 ≤ n → n < 52999678 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999677000000 52999676991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999677 <= b) (hhi : b < 52999678) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999677 52999678 RSData.cov b hb hlo hhi
