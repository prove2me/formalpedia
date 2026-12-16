-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999927
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:07.022171+00:00
-- url     : https://prove2.me/submissions/89ba4bb6-0bfd-4658-9e4b-ef84cafb0e5e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999927. Every even n in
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
  0x800959029064801a08002a5030a70809008003f501f330809c08013df00c00880040801d9501c7d080600800b9b004bf08008080031d015bc0802e08018e5001ecc80360800047080009d0b5fc900d2084a57f00005480060e58d8007e080201d0076d480b604016001cec0ab1c0126895e5803c0091358003c0854c07000080800a0800a1f014b148018080227f000fcc803c59796c006608013bb017508802408021e9001770800e5ab794003c297e3c00b4049abc00461888f8009c080017f151e90800c889ae8001a3711a400b83012fc002024254c0006080071f08f318800408856000d8080653f001ef080360309cc003062fc94000608054610006788036080048b00c7d480140ce3131000004801208003cb03fca0803a080296500bfdc8002bccde800540800c5b0042808010080037700492080180801807004950803c0800d690040088012024f6c006008003b92a8904962e,
  0x8009c700b3c48026a5ac90002808018d9000ea0802a12f5340014d2503c02080800b23014e74815e7fb95800043e1210002c2e5088005a08073570017748022080007f01ff8080420e60040060045084009208000170ff20880302533580052178a04018808011814c435481fc083e02300003c807a209918001c04c4a0006e2a58dc0142043c800174080179f06a6c8800e05e10c000c01e80c006c0832f510007fc801008001f703dc7480420fcfa8005c44a9100228035ce000781e71900024080e2c1001b588070216cd8000c0800d2100441080729aa7e4001808013f9014b44803c080138714aef481a0331d5404628601a000b43f98c8004008182cf0009488030480618003c0800e870d90e080024fcef400100800be101bbac8078080142100cabc803081d8e4000202d1180022,
  0x8101c90021f0800608de94001e080067f9a1c8880de08015c502f72480e00809a5500372480460803c1f0006c080320d568c00306ab434001c080184d01728c80fc0828e77000144825e0801c730070b082ac8bb198001e01a1fc000c0803edb03552c803808381bb000064801e080028d025f588004080109301f9b080121ef5340050337b7c002408f02400e2080169f0083a080367a8be400020801d3916cf10802208004a30f024c809c08006d30607d4806202f9b0001e94016c0036080681700995880d8219ae803a8032548001e6be88c00422f69a8001605fcc4001e0face0000c08012bf03baa8812804a30801a45e0330000c081c591000f588316028674002a40d47800261d9c24001008000e9bcabac802a0811e93002418800270821400280800fd308379c807432e564005e0811e870002a0800c248a780006,
  0x80364f00b7848080080078b0c535c805208083d70001e080f008000e30800151013b0101400803079008480812a5f71a401464c7920002e1b9dec012e0802fab0ab57880de0c667c004e040630008e0800bcb00333c80c60800f170455b88006080074501e1bc806001ba8c00b4080013701844480e00807af900271c80e2b348100026437be4003ab91f900012193bfc00180801e49005f1c8042080103905cc5880200805219000398803642b7040012d77a8801aa12f68c05340801b550072ec802a57ccf80012131fb4001624dfc8001e0523d40048080008308001b103fccd001e54d5600024a39b480048080166904483880240539400020080909d00d70080a0080151f00e4c0800c08001bbdc91b8804408001eb05212080a8088eb000cc336748006a03d614003c25f344001e9e6490003208040f90071a480340804459000654802a,
  0x1b02401dc06856400ea16e460001c082044d00016880260ba6ec002a08004a91319d880040812a370000c080507e566000040804fbb01dd7880060dcf5c00721483c8003ed43f14003c080160f16d12c81b608003c7010498801e080f241001cdc8004021c24000608004c708008db002f2900d234268400d208003b905a570816a080009d02420c84f63725d0002008082070005b0804608027ef0006e4801208001b19bd480800c06fb2800020805ddd001e3480d20815edb000340809c0816d350002088034100002b1256a0800c031ff800d8080ae710016088036151dac001863459c001e080666100378080020d8c5c004e080024b0348208054411c68028220dbbc01bc08e0db5000034800c0809f2f000a3c806408eb6a300003c803003e7b4000603f270005a080a4ad002fc480060800c3107d370800e08164fb00012480040979c7d00000c80540804c4b03df748030,
  0x83ed4024c08001fd00954c802c14a25403a66095e8002a1ccdac0002842230002808021dd019b60804408001190800443011379009a080035b00483c800e09da48000636baec001c03441c0032080ea00006145bbc006a042e4000240802d3b03c258802a47673c007808018b306bd848200080016f04d55481541f3f8c002608010bb003040801208001370143fc8016049dd0006e08003df6ac04c822201ca50044e0b679c000c0b4d4400624457c80090134b2800040805107039c308002080c1c300017c80160802947000a80800208004690318ac80be0800623014d0080140244a800185d75f8001008000bf12a0f8801255a4e40056133408008208002d733a0bc802407c3a40014080188f0016b4804208008c322a7408112085b74b000054813208008333195488200c9b04802440802eeb088a7080b60800af10b7b6c810c,
  0x1f5ac003c08003fb03d3ac803004da4c000c080017b08001a50550cd00be369900001e94a1b400060800161080069d00a489006e0ff88400720af95800a603de3c002c080ced7001994816c0b9c340032080004708000bf040379000409f7b000840816655001db8812008000c52c9e9880d40a91e00006080051700959c808e08000e34e940880d2625fec02f008015c10895fc80762211a8007e09edde300000c803854b96c04140c211d10000048022080020b009270802008003c7ca6c7080221d9b2c001e080037100723080b61bb9e40022081a7f1000240800608030a30602ac8014080050907f684803a0807bf1009378803e8e934c002208056150006788068081e4c10018f8805e1cfe540024080006108000ad19815d0006081342d000198801a080de41003a0c814413160c016c080028328a19c800c080010173c0448044080044901f48480a2080006d106580801e080b4350006a480d2080b9f90037a0808e,
  0x1c4a5c013023c99401a608019990496d8801c0b4ab000aa091634007c08020890022d4802a080763300021081e0130530003008040f9023f70808c0808c3b0006e8803c0879abf00002080940805399000618803e3a7684011412149c003c0800eb910c33c800c080065b22dd8c805e027cd800243e81400398ce1850009a227cdc001208000ef01e5b8801a3405dc005208000bf6c20a080200801529004ca0806a08003fb00678c828a0bfbb800060803b0300842c813e082d84500011080f60804ee900a9dc800405adbc000c0700ec003c42e97c0030549954003c080429d001e6c80440801e9500b84c803a356f5801a6048d3c000a08024df055ed8802a0801843004dc48038129c44008e08057b501e528821e0551bc000608009ad41e93083f60817819000bfc80580801dd7009bdc800c08002c56cb874800212b3c80064080024100b5b08032,
  0x80065b019058803402d960000c4065d80024099cc00104405e0802f40fde5000a008670f100003080f608a00c0284928a0c0040080243d0f8c7c81224decb800161ffd4c00500806227026854801e08014e700e3308016022f14001e0803dcf006228803815a088007c080002b080016132c4010030080040700672080f8080f8a1000290801021717000aa31ed640042080371b000d48812008002810176a8802808ddadf0000188144086772100006081040887c80384080d8d70012b0822c073c9800360225fc00127b26b800200bfc080012081140b0005b4802208195ef000c0080568cb87400401ae914002c08034ff02ec04800a9e6d18005003b6d800ba0f010c00ee08f50f3000048800608005db006f0c800ccec6c400aac0710000520800e7105f2d4809c01e954001a08003df00e9308064080201d14c17880aa,
  0x809fc100084480ac080103d01d85c824006aa7c002008001010ead3c801e080033d1d68a0804887b990003002da90000c08007ed0184588010030e5800ae0a29f6f00000c804e3b2740001408008230255b8803a081087300308482fc0800a85d3b44c831c01db140020080033509e18c802402a70c00160801ae306d7408048141c3000066cc864000e08796910001a88010025db800182f4ca8003c08000ef0b5740803e081b6e9000b8480240800f250031c4805a080038b9e7fc8800408002d710494080da0801d69011fd4808801d8d4014c1d1dac0294a6bf1c014a080da0f0005c880c00b1dd800160649bc009e080128f2102c080c05c6b40000408000290800107110a190042084f02700017480785e4d3c00800734fc000c08001f30800295007d0d003a07fea80006080c0bb00113480324ec4e800f4080045502a060809c04b978004a4b22f40006,
  0x1b43d00028020820002c080b9510006f8801c0808261000ff0805a080019108901c802c05ef54001c080044f02d234800c0800d1307a07c807e08062d5000528800208ae22d00001c806c06f8ec00fc0800d856586fc801242d240002808010e715aef0806e05cbfc00d2080228700479083f056041001d808eda000200802b97001660805a0801a7b06ac64800c01fa84000a074ac0001e080fdeb001e2480080800be938f92c802812ad640078064be4001241e650005c08006ad00cab8813c0826689000060807a080008b020c7480283e7c5400aa062ea80082080b69f006e64800ccbd20400780800115080018d02baf500060806f790098108158306e80004eac51fc001808b59f100001c827c01d81c00ac0862a3d00011480420800e1d00be20807408000df457e8880ba080032b01d1648034b61f24007808044bf019b8480b0178aec00780806295000c048054,
  0x8003fb0074a080e60798a4006408000f101b7a4802009a4c3b00001480120800773003718801840eb48006c059ba000164dc9c4003c080184900ce1c86201562ec003008313130000d48004080b7f50088bc80200800a31001c7c802443a684007602bda00042083fb77000504804e1ab8c0002a0817d890002f48012084282100031880560d586c0040081e26b001014807a048f9800c658dffc003c0537f4007e8345f800b403af4000c43f1c3800600800137336468800c080085900d0e08008087d8e5000050802a080328d00089c802a1b1bf8000608019810170d4809454ffe400060808411005b98801e08002230469a480e60f02e0010c080130d00e7d8834e0a95e4029a0398e8009e172a74002e080afcf0007e0801e7ecd8c001a08033eb002c3080120559f4001c088177500003c8008087c3f10000448072092f2000d8,
  0x800d850591e480d8080056503534c80320800fa3027d188226080705101797c807e3cf2d0000827a4600018081b2a700089080424f13b40034081181f00021c80327f436000542b4d38001806f02800cc2b661000420800101034ad48088080055d00e184800e04aa80001888b7700048082f8fd0001c0803608001df008a2c808235d2100216081b52900062481a011fc5c0034907cd4002a16e70800023d1eac001213fc000106023f7c00903187d4009607a8f80014607a8000400801855007b00808c03b9d8001e08116db000d3c800608014cb17e2e0802a2fa9a40334083a0330004ec80f00224ac00082db68400841ac78c003408562f300026480aa08001bb0130f080d20952ac0042080161300a9a88100080061708b698805a08d99d5000024801a1e47e0001605c76c00f20800da30065b080b8,
  0x8037f70173d8801eb05bec00100806fb50075e4801e0801645008160803004e90000840801cc90047b8801e5a2f94002a02a7c8003809be3f5000008801e2ecc4c00464e699000503869300130080143300b5b081c4b6c7080036080993b00158c80220384d800a20814dcb001e848036080432500ac6880020b5bbc010e6b780801ba08002e306fd5c81160800061041de8826e4c032c0032035ee800ba0804dfb008d34800a559a40003c915df8007e08004b10064bc8042083eba30000788020080305502d60880066d7aac000a0969780050080153d298dd8803c033f7000780800be90086e08126033c44001c0800cb95b22dc8002080e4eb0055d8803a08000fb124224826a0800de50925b08114080109d183fd880320806bff002e1c80ee511d58007a08041cb009d848040080012508001510222850014b67a54002a6532b801c0080016701a6b88096,
  0x63689000e208001cf1d0afc81b2040e6800060818955000484806a06f708001805f058002c080094f032c2080762ce41c00c20800b6f0225d0801230f53c00de0a6b70300001080100817cad0022b080140800713072f88801601e23400de0800aed070f2081e608166db00120c80fc1502f400fc07dc6400e40b835c003008005930521ac80480664ec002a080008b150528800808002ef02d8688024a63ac00048b432f0010848052000580800edb11ea10801a08073ab0018a48090080019919a9bc80160800e7d455cd08018080007f080017b31ee41003202dafc038ac911d8008a592e4c003a080002b080013707b0c1002606203c00425015300046080103f018b7c802401af7c00260a504a700001080100886699000030803c0c0408001e6731dc00146df5d4003c0814f570009f480d82bf26403be08012530085b081d0080037707c0f0800c,
  0xca8eb4023e0800dc700f6a8818e96f4c4000a080001308003731e70f9000c0800c7700b190803237a69c007608001510376e08032080833f001f54800a08001b112d338800208118bb000824802a07a8d000360897acb000074802e0802755002a78801a0800f6b00229c800a0802cef0b1300803c08018df009498806296d57c00340800b3f02d03c8278081af9b0002a482be081b27d0000d080220800175039a2c801e08000710800095059d91006e0819b3d0021dc801024774c002c05011c0060bb819c0312088ec800e408e68850000108018259e4000ac08018c71f3ed8804e021d74004e080008b2d6270801408003378af548801604b5c4003c0807507000f2480060cca98002a2f001c00021cee8000160985fb900000c81020801eef05301080960804e1d01356c80de05ba8801b208002dd08004cd00d7e5001008001eb0f4a34809008045c7006d1480146283fc019c21bd6c004808000ef011784c032,
  0x13d994000c080004f3fb7cc801e854fd0004e08000a304bf6c80060b5218006e030cac003c08005cb0e70c4801008001155fd264801208033c1002550808c08095ad000238804202feb40028b4b364007e0ed46801b808060cd000cf880be08014e702e3ec832c15c4c4027c080531d002c4480a208121a50039f880dc0803fcd00573080484f2300002a04ac3400240807eeb000294803e0801c810009c8805a080013d1017dc800a08002c50070e0803c080e9d7003168801e080128f02da2c800637f3e0004a0523c400660801f3903f1008094080160f03475880060255cc00749ccd3c000a0800ef9003f9080321900f40060080188f00733c80520230b8033039af9802ae0806ff5014d7c803013aa2c003027239c001c63768c00860801b2300bed8800c081410d0009d0802802f8e0001a0affdc005e0802a1300a290809675396c0068,
  0x803d0300309c800c0800071ad5e848044080259f02b90480fc4d6504008208007f7001d4080e4080335b0074888210b8f5d8006c080028704c800806ec265cc000608033410005f88012080022306ba04801c08011a510a43c802a079d280044082f627000aa080540801345001fe88042081019f00166c803a080033b0066c0807808000e908001610a8871005008007eb0067108022080026508003ad013c5d0014021404006c080051102ad3c8028080024bae897c803c9b0e74002a1c2270007e08012b30b501482000804fdb0005b4810e080017b03f18886fc0800d1f0022c0805e08056ff00171c806e04d06800345a1740000608017b90346d4800c0803d75005184800204be0800186d7ea800780808843005e18802e08000c50720b4803c0b3e140006080368f00205880660843f5100039c800243b6c800040808f83000240800e038854003c0806037002f74806405174400c60800083095e9880180801a2100ebf88072,
  0x8040a300225482082410a402f60802fa5000818803403e61000180802c9f003420801808000710250508032bbc07c015021d94c007803de7c00ea90d8f800caddd99c0018080b0bf0002dc8018080e54b00026480385cac8c002a080017f0a59b08076080302900651c805c9dc4fc005801a5bc0074116c4400060804997002eb8801ea49c8c00340a47c3100000c80480806d7300108c80560801edd098eb880ca01f584007e48aba8023c0802e030035c080cc08ad7802440b68200140a2d36000186de370002a071b24003608021c70032b0803a21e7b400200573a4005808001190198cc8030039684000808122750026b48034081004900021c804a030ce0000403b868005408000c1080015d3774f1002605164401725a4b00004808000ad02fd308030207e70003c080121f045a3883fe0ce89400a0,
  0x12682c004610d95807b63df85400209f5be4002e17ebc0002607f084000a080161909fae0802a080023b080026901854d00140416cc006408000c1262cbc800e0801999030380805407b448003407b75000300800b2300a4d08014081b0a10001d8800c080006d046190801208003fb833644800408011d1067a1c802a58017000360800abd00465c80a408083d5000d9c8052080010d023e988032080d3a500077c80606a44ec00de73b9f802b80802d3b000ba882b21a9fec03480a4774000a080004708002652117a1001808055d9002eb0804e19314c001202d390001808001330ac9808014080040700bee8806a0804d9b000a2c802a080136d079d1080302c0190003805dd60005e08001512f2c7480205316dc000c8e92dc00460801aa700c9c080983febf0003a9da8ec0060080607900390c802a080089f317298808c069d700118080006d03d2c08086,
  0x703e2000340800c31010f38803c3663000036080135700c4bc802a0817d230003c08014080f8050001b8805203e0f400783e92440012180000708000892e5361000e346d84007e08003df070b98801c0803d0d03bcd0800c0803209046a2880020800c0b00190c808808004e101e264800e0801efd0063c8803a2be6fc009808008f511f3a4803c1c92ac003404587c001e085b49500019880e408023530009c0800c080002f075c188056080c8ed001b1c83d20806aa300d708801008002391d85788044037c10002808000250800047163021001e08067310009848012080721100618080360811d650000cc8044029b84000a080c2e3002ef8801232f7e4006c0ec85c003e45290000341e13080024080260b011b5080380800a39034de08024891958000c34c780000c08006550024c88030af4108000c2ea4b0003ad1e11c001e0800f951f62c0815e4dbfcc000a88b87000ce,
  0x635e5c002a080116f005b0880060859fc3000174800e095a715000010804e0802027013f24804e08030c7006398800c08004d50213e080162362ec001a0804f25000e80804c0800dfd001a88800e08008ef05f2ac802e08004e14c42b080147806e8002261c134002aa81dd000500800095080049d03a1b100821440240110039e6c00a802015c00b80800c91009f3c83300419c40396039ba0001808026ad01b330801a738bcc005208061b5000e8880180800083080009708c0e9400608001190115bc8086314990002445e5e8008222aa9c0008235114000aa0a5e000140809ce300e2788042080a2af0013dc80880899c130000b4800c03ea0c00f008001a308003d101fb85001405b6c4008408001cf01459480a8080ce510032748024019f1c00ea08463b500007080c608003c70256ac81740800bcf14180c87380821bff00044c802a519478000a08027e30433a48008084dcd50003d4802a,
  0x801271000e0480240801085027d44802c097814003a08027b9001368800c1263f0000608001cd7d139c803208000f1080015d03e12101060801db704c0ec8012146e500138081e76900018080a20805c7501bdd4843e01cd4001e8080028d080061700ac91002a16d1a4002a04d3a8002806f648008c080010d562b20808a20123c003a08003591d6ec88002080074f01794480dc0800199032c1c801e080023b08002b300852100506d31c000ca12f1440002080075575e5a8803601d00c00220801615004488809644d1d4003027144c00200800757232c54801604668000da0507d4009c080c6cd00263c800608065ad008038808a080392f0008ec82320dfd10001a080d1b1003ebc80c0081a94d00022c84660801aab05ed10803c489348005408007450032108024080002909f468800608000d308001070e20d50018080f035002c64801e01c230002c08090fd00095881f6201fcc002c08184eb000ac48034,
  0x800b8919afe0802a08013571f8194801846b7dc00d2c72bc8004c08004070fd0e080ae08090950006b4806e08001df012118800408022850017a0807438d1a8004032f808000834cad8003c3173b0006c3ec828003422a790000808ec32300002080e83dbb7000180800043035fa080600b90a0008408000c101d0588014089a10001c0808f5300a848803e08003fb08004eb004175001008010fd032dcc80c2080749b010c58814a080008b080009d0f7b9500a208572db0002c0863608a632d000074804608186a30005b8801a07806401300800f43002a8480080800463007b448028080072701293c80200800d2d02947480100805df101c6ec803208018d10b7bb080be080b999006144801408031f7001c34800c0204bc00460868c35000048802008003cb007888801c040e300026080703901b38c8064080035500a53c801e0807f5b00348080480391b00042024f6c001e080015b03d47080661d5b3c0054,
  0x8084470037188078080030105b9b8802408010fd0aac3080d2090c04007215044800185409380004080193300219080081e71c000160800e3512eab4801a1044e00130148500001e08046c70276fc80ec0802a4f0005d480ca08035510018d8805c080a4210071e0801008003e55b968080424b76ec001208002cf08004fd013519008002a05800660800ef900434c80ca2a02b800ba024aa401700d718c026e342ee8010e0804627000744809e08608270001308066080011b01e58c80163dca5800480802b8d045bb8806c080282102f6d0801a0263bc004c2e335c00628adc00003c080108549d938803c0800d1305f830808a089668f0000dc8138041a74001008dd5c002a56344800180800c41002e9880aa08012c100449c800a0fdc8000f612ea6c00de0801e3d0080b88042d0e2340056578e2803e208075a7018a2c826c0806a7b002d7c8036,
  0x41dde8004c08002510c2610802008004c72eb350804e537e5c0006080e4c7002368807e0e19c400be02eef0006e08002bd0a18c4801608114a7000be880020832b40006080094d0a46c88034080116348a23080420806df700ba3c809c080143b006cb4808a080031d7f87e08092080ce990004dc809619a5300022080db8f0066cc80140bb574004c080049d01c5e481ec8fd5040566b16058001204c50401060823f770005e880ba256f14001a0b1dd0004e94abcc0016080028d08003130162790032452dbc00060820d710002a8802a037d24001605a3a800620800b15308cbc80128b28b00034080c7630070688044024e00009a08080650057fc80800806253001094808a0904fe700002880541e8830002e21726c0096276ca802e20800dfd7ad62484560800101080011b01285900020800eed0696f4802a0283400094cffdc800126e712c0056,
  0x4bdfc8001a0508dc001e027f58000c08001c908003770210710046c5079c0008085666300028c801e080009501f23880160811593000834808402c37c00200652f4000608002e3079928802808003b98e21c88116107c6c002401a8fc001c5c940c00262befd0003621478c008208375fd0000c081fa07b6740154080ea4d00056484c2080a153001920802c2df178000602dfec00460801f7b0f6330805c16d16800120c5e837000004803c080032b0053448006039ef00010080095f2445f080200a0f3b100001080600590500004080062b08a5b8806c0a34d00008081b179000940805a2d102400361786a0001208042c5000e24805483f87c0094080a7b90008c4802a0230e80104082e6910003d081e40800137031968800c053610027008015971a3250800e9ad7a4001808074e100bd34803a08006d30ad6108174080512501d6588320,
  0x800e7d021ba08020080049306a5e0801c02e4e8001a027874001c08001f301e7a4805a08002a145bf88802a080061101338c8096989f2800f808e628001608000c51286c48024092f52700003c81340f129403c00800b7b011ccc82b801ad94000404fbcc004a080074f09c6b0801c080080f00679880eab419ec0030a3ded4005602e328001008005d1080064d002b39003844a3b8007c66ccf0001208161a500015c800291e788001808033f1018fe8807e080504700037c80a608005bf1a6df0800c80bc98001e0812121000f6c800c01c44c001a07e1d0001e080804b00053c803a2cc76000920800e2f031b4c80ee080006b026be081140800b6f7056788330027078038a080018d4c05cc81b019e9b4002acb1d50001a080021d080033b01bc4d001c0b5efc003e0804555004e98802adb5c8c008a0803feb03afc0800c3f17d80012a3d4dc0016,
  0x80010d011220805a044c940038080207700721c8156083c17500041086a608011c50140f4801a08017cb0009d08090080046917225080160802e930006e48018080094f003e648024086424000878a61c00060592700028495ae0000c08006b92391788072080169f0011c48024080846100477c8054100e54006808001a301757c800a0838aa700033080b4cef448002015be18001875c7a80088080010d011aa8801842f078001a0804b8502eb9480180815bed00011c80102ff97c0036080e3ff001098804a0801b4f09b554801e0343580018b17ca800640a800000de085d119000144802c0a3e7c02b2046f4800b408008290079608430080015112d2c081c40800119551fa88066080113904cbd4805a0800ef90992488046967674000608000490916e0802a03d1dc00420805539000c48803c2a3150000e084a72900011c802e043ba80036080b39b00b5448006,
  0x855f801120800c5b1876a4802008003e505bb1c800a650f40003008b548d000060800e082993b000644801e08139270002d88006081fab70006d4808217a468002c08001f700ede0808208000e5012dec800c080170f0040a480363fc4c8006e01a26c00060804f630004f0803c04e9880268080092f003a9882881b0fd8001e0807d3f00b634804a08086ef012338800c08008c302b49080129bb4a400641e2034001a019f7000a6080063d3aebc481860a4838033e080387d01fcdc8010be422c00185e2e1c001a03f818002a110254008201d220002672e14c0004080007f160aac801a08282eb000ed8801208041f9000404803c643a1400482047ac005a0801a7b082f28801c08007131e570080540804aef006fd8805c5909e0004e09de44000a0393900012080033700765c808a085c89f000198805408000d30800641013171001a08e833100004c805e,
  0x4af5e80010080009d04f0f880424353b4012623a2b8008a08010a5041e448096080095f2acf4881dc0801ef70094608006080164f0019e48018072bfc00104ee9ac00ce25839800b205abc40068080561702bc7c804808ca92500001c809a08003fb026a3080200cf170001e063a4c00047011b4034e5cd69002b208001ebac478480b408015f702295c80140802ff9004dbc8040020fdc00e608187ed0000d08118081065100012080120801307052df4801a080824500315880040800d2d3ac200800c0803b03000498809208010510021ac808a9e70d000960800e09012344804608002e75e7cb88014080094d02b8708046084d95d0000e4800e09ccf2b000008805a080115f02953c80061671380016083e70d00030c80320800d030015b8800c08105190002c08048080167517c39082620800df300e364846403ba04009a022c500008d82f2000162be8c4000626f4d80038,
  0x80c42d0001a0802e080521b000b4c805402b26c0066133ef00012023f040014080119b01192480940802285015c84808c09120b10000148082dc26c000480803a27000b10808008021fb00091085d608475990001dc803624da1800a60a50fc0012080035b349998802a0ce49c0072090eda3000030800c1043e8004408011ab0010d0805a08c61ed00002c80460814d8500027080068d1254000eb1fbd800220809b170002348062080018d08001a300a0a1006c0c06f8002e2e745401520acea9b00000880c6053cb400160d5870001e3253740012021b100036038eec009c080993100021c8012081a353000318803e0843475000154804608006554156e0804a95fd2c0028080fd6f002d54824e08006410778a0801c080012500e5c880c8203d0800160344340014080058f00e2c4802e08000b308000c5bfea290084516a20002408000fb091ba880c00822acf0012488008,
  0x3af29000500800851047110801c080009d08518880146e6770003c90a858003008003fd02a808801801f0d804300815035000a3880182d71b8005c0800a61082780805a0801ab90024f480160800251082b60800808083530048d0800c08001bb0800269016e8900423dd8640090080315d002b1c807e1ccad8000408024d70026d080240800e9539c738803e0739c4000c0801279003ff4806413e65400300800ceb015b94801e0804aed0089d0800e0684f4003ca3bcd400540809d610015bc805e08002f500f228836e04bf640018354644060c08010911a8ab4803a0636000002451b44002a06ec380018260ee800100806023005f58801808005ad611358800c08458690002d080126919ec00480806dc3000bf4804ac835b8006a0801145015d74802008007790169248016b8a298002c080015d1baf10800646b334002e142c3800aa0802f7d005834802a,
  0x80161b0760dc802208001070135308050a1311000e206092400548d540c0218080b8af000734804c0d112400fe454c600028085e7a1000030807e64a9dc000808020a100220c804207348003240800d69001678801208004930044fc800408078bf013e9c8014081fd21000164809034757c00d6082e8f700049880f078820800aa0827d79000124806008009eb072694805208007570a0c8080c008003b39cf00080021899ac00a07591d40008ce9cd4008a0803dc9015748801201ee44000a0514e0002aacd42400180915e4005ad9daa800920800b7b0d85a481663a096800d415c7f0016c027558003cb03040014a4b28bc001a42e848001628c614002608005d53020008066224f3c004c080136900ba8481b8080631700edd4827a01d89800960a253a100000c800818e32c00040800463004f148012,
  0x20a260005a08000a7117c04802a3f0f580058080c221000708800804f8e800360542ec00a00801ad709a3a4801e0805b67006030809608017bf0038dc80b008294850000a4804c3f4a34060e080046314a53080280802849030c6080089d0db000160d70c4000608946bd00007880a8080032906a8188006085c0db00009c809c080bdef000924800285f1800076912c2400260821deb0000b88016080020b01bd14801e0806811001fe08140390260003c5eff88005e0806c590164c4804a08049df00dc48800c37028000040803a670288d8803605cd6c003e080568f001a9080a2654dcc00ca0802add02cf588018b869c800420948c9700000c81ac088db050000bc81ae03be5003e4602e68001a0825b47000c6480606b92fc001c52fbcc000c01be040068515d140024526cdc0054022b2c002808033cb00eba4801208092bf011cd080ce,
  0x8001cd0c4644800e08012b9000dd08010080631d001b3080361e85ec00260801b65001768803cc3a2200042080283f068104800c0773bc000cddebdc000a020f2800260800089080024b0591150018066854004e080031d57b08080460802239008c4c8014080fe2f0009ac80ac0800b89135b3480b40333fc01940807a6500324481aa031630005a3447dc01ea08a7cef00001881580a2bf5b0000088016080044f01b9cc803c080e455000bf48002083d0c9000130807e0802b55018bcc80f6081e9c70000888006080a34900330480be080017f08001e70198c100720a60d400600800f1705fb2c802a2f6628009809e39590000088018083db8000a087694500002480500800f4f251e34800408025f700095480081f44740022080d43b001b48807402b25000160807de900f3cc801e9992580062059e34011a029cb000a2024584005808006fd002c1c806008004270068ac818005a2ac009e,
  0x8090430009348022080a4930005b8800c08023b111a30080200811c0000a03aeb4007e0331b0002a0803e11000ec4800c08000470734ac803e14445800a6080026b20538c806c0806845000cfc80ba08081b30046b080124195bc008c160a3c00be3aa7a80014081c64500115080060800833088034800c11ecac0004080031300e21480147b55b400040800a4919617c803c044b8c000c080071f1c212c800209b420001e080a3f10036f4801218b50000120821cd1000be48064080096b00180c802a080028d1f02c0800c0aa7d8004e040ac400960800065035520802008f937d000020806451ebf8004e05d69c001eb4000000260afea400f608008ad0139d8829e0804ec1002b2c80ea6959e8008408004270179d0808c358658003c0803925001ae080ee02073c027009012c016e0812eb1000108801a21518c00460801d35008d78807e,
  0x2748c00044080036d0060088082467e5c001408357590001c4801212f9580064139b600018089e843000030800e4199bc00100806803000d7480e00802e37000e8c827c0ca9aa9000004804008002f5026c7c8018080033500462c802a48ae48006c0801541057ba08006da51ac0054332ea400b0080022d0800265008aa50046080021d1ede0082d2080017508003b3046ec5003a081cec70003d8821e2d55dc007808015c1006d9c800c0263b40046492138006c08027af00b7c0802c0820b970000e8802e5cf2ec003e7a4c100010022b300060ce517000560800089080018d1332c5005e0802ed3009a98803808000c7021778803451645000329f352c005206fb8800a80565c80104d0fe1000ca083647300027c804e080005908003a1050a61003e080ab4d00881c803008116f3000b74801c082b17700030c8008080510701169c8082080386f002e38839808008e1017288802207bd1402b4,
  0x802b6f0159f0803008045770006f0801a08006416fa4bc805821a644004485350400d605c898000e080015b08004b100df6d0016082179d0011d0800808002f5007ba0801604680c012c080006b0276b4c1580202ac00040800dab001d7c800208002f9016ee0804008003df185be0800e0804aed0033d4800402232c003c0808eeb0004bc800617377803f2323fb402f2080087100fb108006253ecc001408008290530a480400801df5035c1c8078043f8c005c03664400820273f0003825a120003c0808f69000c088030080d50d000e4880dc0fc630005c2636f8003c527560007c080068300394880da080f7730026a4804241db30001808008c300b200803a080017b2b43dc80c80800fad0337fc821609aa731000010823e028cd4000c080065300cb348014256ebc002a459dc0005a089208f0000d481a208003e59734e880ae6d065c008608002775cd5e08010,
  0xa5a080006776b74004208003a9ae580880683e3cc80054380e3001b0d365d00004080d29d0002e880860801dd702fbc4839c938f2c01e008125e7000fac800644d448006608437d70003d480d6868140000e4974ac00280800493c5f85c80720714f00030080026b0469b0803e08000d301e69480160800c5f069828801808050b70133988054041670006c0801a69001e7880cc085f8e7000060808cd7b6d8011803280800c60272c40116113960002a1e39dc001c08006791232ac802008029d7024244800c37367c0132288688017e0801025001e84802a780b880038025418006c0b0240001608978ad00003c80486cc87c005c08000d304051c801e0800049080005908107100460803191007d34801a0e9a7001ce5ea38c03840801a110447bc811e08059e3002070800608010850131c4801a0202100046028e9c005a,
  0x80279d00dad4802a1136a801fc19e060003c4a1d98003c198b1000480bf2e0003008004c10585c08044080b6d70002388400080013d0800493016c6900240999f00072809b1400200801229036c1480063d7fc000160834ed700018c80300506f4005c08202bb0000a4803a080015b79a298808402c580004401cef8001c080112d00aa4080240809c49005178801a1310b40004081a34b00009c807e08013430666c0806e0800c5f00c094803008009f52ac8cc80660800edb00e038809a1c81d400bc10000670bcd1482380806fa301746c802a04fb1801e25c140c00060ff7a8007c08000136b4000805408cdd80018086863b000228809e08a82c017e1acc7002f008053f50224b080100a7fd00062088e1c0024080116f012a4c802808002ef4749e48036a7998800320800aed001afc802a0801e2f0d4cb0800401e108000e28034c000a,
  0x14acb40018083fe5100009c80180816889000b3480b0367724000c06da24001e08085eb000c80805e080927d00018c8074c8ec0400160800d0f0016508030314d900008081c4bf0001c080880bff10001207625400485b87440044080026b02099c8046992f8800480811a910000d880360800805968d3c8006080029300de60806c8663b801320812f05001404813808058d30093e4824c326b2c001a579bd800540c34c000820b745c006808006df1703d4804e08018f50d3270800a08b085500003c800c0d4afc00ba081690f00243082f4063be8007e0800593004254800c0800ddb0494f4800204a6b0018008021e500cdd0801808002e701e40080240800985002338800608002dd01786480220e2368005c07e13000a2080035b023444801008010a301f8b4800e02069000424ee3840010081135900357c8014226bdc003008008cb829274824c,
  0xdd390c0018602b1c01001c45bc00260802a13086810803cd88d6800cc183dc000780802345003f10804c0800e6b002658800c08010852e40a0800e088f18b00007c8040158d0c003659428800421008b400b60592b8000c08090c1002870804c1ab60800600804e79000f18806203625c000a01e4200188080159b28b05084fe0825ca500055c81d2080078b3568b08024080707501a118801a0822ffd0009ec80225aafb0006008003df3ca050806e02380c0082080024b0cbbb080200803929002e30800604744c001608007790048a8803e0f1ea400161a4c9001222e7aec005402785c000a0800a1300e8b080ae01e984001408001a3066c64800605ce60005e080014b10e4bc80140380b400de0800d8d001300821ca52c4802a602c47400340b61cc003c08002236a8d2c8284092983900002c80f602b888000a,
  0x57e31c0006080018d11481081ee080569b0009f4807e191e280048abc48800e40801e49002f8080ae080534b000c7c820448b8cc019801bf2c00a60807e61008d60801208009430021cc800608045a3001e90800c088f3f5000078803e7a1acc0016080006508001a302edd1000608026f501dcf480320808df70006408016046f2c00782863bc00600800c11009c6c800c03413400c23bd27802bc1de7d0015e0800599025eec80a0080a9070003cc8060080008308002330876cd004e080268f0b7948800e01fd44008a08004cf03d6a8800a057a44003612760800da0805cf9007f848010085120f000054803e040ee8000c273320001008000651143c080200803607024b808096080441704342c806c34780c03761c85d00012034be4000608001cf01812080e00c9820002416f2c80066080606b0026d4801c080a061000ccc803c3d9efc014a0800a63b47248803e,
  0x80cff70001788178080109d004218804a12e8cc00fa08001c9723b40800858973000ca0840e910000e480fe08008230058a08004080f9fd000e58801e088ca0d00009c80083688b400d216c1c80016080079d00791480260809f7d00073080480803d210021e0803a34e0cc000e8ef0f000040800443003c48801808224e9000498805a080a26b000354802a080035517f190809606861c02884576d403cc08001cf05db04800e08106430001a0802a0800bb9001d2480485b6b140118080115f060a7480a80800fe9001be481ce08068630037208030080002915ea0080200849c1f00004080460602c4002623e0d8000c0670d0001c0800aa90315d880140aa0f0002208023d5008004801a0831cc9000118800c037a60005a0b7a86d000004806a0813c69000fa8800e91b1ac00281218840056036ac0007208000710364c480c6206ed000360e1acc011808a48c003c,
  0x4ccf60000408021d7004f08805a08000b35e2a14800608002a101fcf88036080774100093c803c082386d00009c80207bd67c01c61b78d80066081a08d00012c808c08009770ed97c8070080c91100023480080412e4000a118500007a16d534000c0801c3d001f6c809a231fc0002a080335f00927c800e0262d0030001ea10004e08be66f00001480c008017e1023ef4838e0801e07000df880060812fc10003cc800c084848700003c8002080163900991080582907c0000c2d7a88002608010fd11fbac80483dfffc0132081b3b3000698800a705b04001a08030c707ab60802202b314000e151640003a0809f8f0003fc80860934959000040804008001a304b24080480800a9911c01080900be0b0001292e5fc0020b13fa4001008002b33b921480f20801e8901386882c4080030500cda0801e080074b16a47c814e035478006c08002cf0126308042043614001a,
  0x9ac1340008083c3710001cc800a0805615014730801808013bb1795e080e402a70801f4080bb5b0067f0801c041a780018ae7ff8008c27fa30008a088782d000044804e0800b990c29c080ae080050900aa9c80ea02551000c464f81800eaaa14ec0054081c1db001bcc8020d39f1c00ae01cd30000408008e9206388806c08007d34582b08066087328300009c80320802605006160808e0338ac00aa08993bb00007080220800c893daf6482480801f4b01633480be08001e70226e0811008003fd7a4d0080c61337a4001c0817d7100012c806c53f484007a080c98f007df08066081354d000674802808002770c444c80120810337000870809e078964007833757402280804a5d0003ac800a080038b069960805c0805c6f02d1e880d2d7c69c003a080005302f0d080120800419004fd48066080239501fc2080c0080b17300036080320803e0f02dd9c816e05c920019c0698e80044,
  0xf62b000285f39a00218187a5000d006f87001aa0722dc00247397dc00080807183000b8480ac518c34000e03523000660800959036fec80ac1f36bc00600b574c02344cc17c0006080020965f4d880ae08013c317400c80380ca61c000c0800e75008ad4806602dc380058957108002c081a45900022080cc05838802340815af30009208268b8fb90007a08025f70025e4806c08008e11c1f5c807c08226b10000fc801a08e34800ac0800647dd5a408044080058108852880220811e73000c0c80a8180001f21a8cc803208006cd002bc0801808008cb0176508040ce1ff00084080006102eab8802ab26b8400aa082e1a10001608058b255700002063bec0238080757700047480da08022bd04ca78800408047b100b58080080800137039350809a0802bf90018cc80540809c97000c5482300840a5900005c81780808e6900144c80260685a80082,
  0x82136100065480304694f400860806a93002e78801602214c004e081e27d00054080123376ec0014080017f0ccac48064080e80700030c8068080015b17f62c801008030c7017dcc800e08a5919000020806a08007610077c4831a12fc98005e080052f5cd9fc820a2c017802062489e400f4095964001e0840a270000d8800c01e480003c2a6ac80060105c4800800801d7d004798802208004e101c3bc8014049484002408009ef1341bc80e2080004f08f79080262b5d6c00340b9cf4001808002ab00fc9c801a0a86c800189a57580084080016f00cf80800c080085f890d8880708162e802d80d7588010c080115f309e40800cd15c9800740809787006dc0800a01d82c0156080004f08002b30e880100f808004eb005b10818c08027a700a41880400802c39004a2880560b9cce300000481f2171578003006b288004e1462c40016080b6a50003c08008,
  0x5657e8002c08071f5011ce08028080a3550016b080301dfd90005c085b63d000148806c0801df502726080f6032ef407f808958310000f480fc04450c0022019ff800500802f45016c188004024de0002c0812445002f18802a021a6c001e0807efb00ec388046085990300006c80063411600048080118101a2b0803c080020b09e7a8804e3212ac002028bb74003c08000a71dcbf4800a084fbd3000030800c6d9f380050080006d02a448806406dd10001e0806e9501655480548038a400d80c48e400380802c0900d82c80cc0800dbd06d84c81300a608c003c08019fd003d5c86da0801807001828800c08001fd08003290162710012083b6210002fc801c080020b05eb3c80320800815013d3080460803653029f04802a084be110003f080a80800fb506f9008020d9bc40001c78ecb8000206f704002abee5f0008a080c07d000e0c803a100023b214b48802a08000f1080015d19e1bd0030,
  0xd6a880090080e1d10058688012080b6b1000ef4802039535400f603f72800460800bcf015aa4800ea17580002202d36c005a0803afd029208804a080526d0077e480a26b8630006409fd221000018801e16b27c001e08002958f49f082600802593053650826a0803b4500b84c8022d675c80086082aec002816f0d4003608001df069ab080300805f27002a30803608003fb022e24801463ae7c01a208013df095118810ac098b4021c08000c708002f90b9f2d00700802669004ac480368d2100000623c724002c89bb44006047e424001660b3d000485fa66001f8081d52100027082180349000054080bb43000788811a080029390480480341a5c8c000c080529700b5bc80120805e0d00108080245b4bc8004a1a71fc002808001cf104e5c8084089fd570000248050083727f0007fc80280803373004b9c804e080045500c3c0804404d78800a0,
  0x243a8001a101dbc003c08011d72a46f4809c0a0e64006a0801639024180803ea0285c004208002ef18098080b4082368700026880ba081443b00025480d00803983039a2c82a0210a8c004e08007f70def18801e074364023608000df080020b0d738100180801faf013fd0802e0800e3b011d54813208078590049b081c80800511012c008012080521300251480200813e8b0014b48016080303704ca10809230cea4000608001510800277014d4100040c4c08003c08000a708002f9028bc1006808000c108001d3054b91001008a9f0008408003fb011e6880141b95e000940800d8b0caf38805645ca94005408004e1aebccc801801f1a4017a5c9e0001c00fe28001940800c4100b398822e048bd4032e080064932c9a0800608007130833c480263be738000a026e8c001a049000001c0805e31006df8800679a2a400c0080291101566c800801b2440046080775f0008a080380800209028150804c,
  0x3957400880808d23005c34802c1ada0c009608ffb00006023b3c004603aff800020801b6b00cf1c806c1b217403a8081b37f00016c806c08011690021f4802e0800da3001308801408004a32e98b08022080007128056c800608021f50013e080960802821008cc4809c8611d40012386808001227900c00480800af10116f480300800e6b357fb481f20424e00092080413b0026e481f20f8768008401e85000460860c7d00014480380290a4006c02180c006608011a54226b0807c02fa1801201621080006046b9c00600a2b04001801ead4000e5f88200084bbed18008808006cd00ccd880720800935002ba4800e08002dd0800599010809004c9cab9000081c41a005980800dd301875080060800e2f78198c80620803277040de08024024008006408093ef0071108018080194507692080246326280018068ef80018,
  0x80b7d1000258802c0455f0004201f4b4005408035bd02e15c803a053af000320691b4002aa2fd88004e081531d00016c801201ad380028d775580152034de400782581dc005a5d9980035ed5e454000e0808143000478805a0263fc00060800af1003db8801c08002870231f08006080092f01c9a480185e9644002408008f90e9c1c8032c161f8005808009f500dc0880b601d4f4001c0802f090625bc8192080a9eb00093081c20801c1300332480a8080e521004374801e02964000300578a0002c08004090061b8805a2be004009608190d3002338801e0770b400f6298d80005a0800bc300193c804e09f890001e2ababc002a0932600058081996100033080420817f9f0002ac82cc080010d0157fc803cb75a34000a6aa748000e098ca4001802e5dc0016080d4f90002d080986aa5a0001e,
  0x8008e1052950807a0e579c00360406d000280800371c7d640800608111bf00476480380803707002b848034029574006208057770323488094080059f02df3080240377e8004408009253a0420811807e8d0001208009a90051cc800e0a4339b0000108010024bd000a4080048108004bd0093390064080040f04b480802408001992b89788288048e2803e0080059501c138814e03a71c00064932c0005c01c648001c080d3430015908008080a8970007c080280d29f00056027f1c009c27ecb400363bfde0007208041350010b480160e88f0002008069e5006710800c08625800360bb3e4005e08001611b56d0803008027a709e9d0802001b010005a080db25000e3c80169eb6b000240800061080038b0bb3c90014103a60002a0d8ebc006a08106c9000498804808009ad00601880260803b5f00176c80a05f0d3c038a080004908008cb039b59001e08191710000e48042,
  0x566cd4009c0801459002d2c80a80802b55002a8c80060d0ee00016044304000c5f1f9c004e34a1c0000c0b2938000608058b50210b4800608003470800359018451000803c08000160800a4900a3ec807e08000830612d880780812ddf0001688090080019104f4b880c20d13a401ae0806f0d01825882700801a3f04ae0882d608176e30000e480f0080042500f8c48032059228005409a4871000010801c0225d8003009dd889000018802403dcb000087c9d000016080013908001af1a01fd002607f5e800481c25a800e4080121f002050803c080201b01da58801c04d580001408045d9008318800c0911e2700004080120240f4003a080079f00835880602f6bf80054080005308000714281c1007e0817eaf0002f480500fe21c019e0386d8059aa00d4401069b8d88008c0a1470004c08146e90008e8800c02aba0001406b8a8000c12c9e00058,
  0x819b910000f480044b4a7c001208151e5000870804804f98000a828d9d00080041530000c0c8618004e08627a30000748060abddd4001c4695cc00027ebc80001c0831a6300004880128b941c0066026988008424e4f0001a08007792c05248052059ce800b06214d80126b2318402da08006a3c00ca880d208018ad01128c81340801d870014b4804e259bb00088259b600036087f5bb000054805a078240005008001390649a080240a1ac0d0000088040c16cf8000e12cf5c003459d9e4001208005110050708024c9a3c8007492da00017a03cbb40058080457d0010a481160582d002a008056ad029bd083240800a8b051a5880b8080136901c3f880ec4ea460007805f1d0004e08820bd000034806a08046c9000900803c3ba9a8002408001df2d1bc080428f5e6c001e0802a130007808026,
  0x8057d10002ac804a3c00f8007e0802fcf0004e480060812eef001930802e358464003c0804cfd0080348044080130d0347448028079b240024080028708005db007a05000808004cf09278c804c08001c12fadd4803e87dc7800280800ab5028cf88072080044f00c66c800e0288680040080349d00046882420811f59000c94803071eaa4014aaa1fd004507a18f000300804c8d000d70801c4a9658000c067d4000360804bdd004e6c804a9c76c0001e08014d50f5fcc8036bffd28007e08192830001b480700800c912388cc80180801b6b0059948030080074b00438c80420801bd1000b58805008004450509c8806638075c00181949e4001008006ad009f2480182ca0cc00300809d6100017480080800d4f04379c804608001a30102c082300caee0012a13011c0216051060010a7baf1c01b023954c00d620fc40004e02919c0012080007110c2008062,
  0x80321502f3dc8032082ec8b000190801c53bcf800240c7410002c0800d6902de6880240805deb0130708018080178d13afe080dc08007730036188038524588007e08029d70027c4819e0be040060c08031f7005a88801e01c694002808001f703e5ec80060806c77009030801e08027e300375c806608003552ada28803c08003ad909930805406f528001208dc05d00002480a20800443004c8080420800d2d0ea81c801e084effd0003c080787fb1b000080f584000a023568000140805fe3001fa880040800293589d7080ba080a6030009fc800e0b90c0007005fd60009c0805cbd000ac880080802d65005be88060080acaf005648801c08024670218a080140a7939d000008807e05c75c00181d4a640076261420016a08711ef00005c85d40800b9b00bdb480260800bcb1a1f6880280803a51001db88002080051500caac803cda236400060806fb50026c0805a080763f0001f4811a7c48a800a6,
  0x8448150000b4804e25aec8002079a6f800460be3d4028a0801e8f16f468801e08077d500170c811a08283e7000f08808808005fb002dd88090156b8800bc080061f01081080a008001b100e01080bc08007d30f7318804c080315d0009008086081309f003dfc80ea08004ff0039a0814807017000bc0800a970015f8800a0800a81007dac804268fb8000800800425045080802e080bc83000da48042a1a5a0004429463800c0176dc8013c08000534b9f60817a083a213000054803808016330037e4801208000a708000e362fe49001e08019b500743c80281f8fcc004e080015105a87080440807087015908804259db44004008001010a5edc804a080079d04d470826e08001191f4acc813e0804a23001218821010003d70078788048139f0800140801b2f0192e0806c094c28004e0801181001ebc8022080020b41455882184e3998006a037a1c00f80802089028cdc806408063770067a4800208003cb30b0a8806a,
  0x83c689000084802027a7440010080055d00cf6c800c0850440020080eef10004b48028080094300879c80240800eb90010a4804e2289a8031a4710ec015a60dd7000f2063d9400040800cb300df7480180825105000684809c08005ab0158ac80060a27b0003202119c005209b730100001880201399e80046089bb0d000054807e0800049a1dba08018692eb00068779ce0016c080027708003a90281e90002025d5c0040080031d01da6c800e080052f0035f8810c08002570775b081ce080128f044a3c80ec8c555c002a34a0f8001606daf4006e0854a61000340800608000b30bc3ec8054332b0c005a05e148010c080043f4d72408030080148d007aa0802c080cca7003a5880be080e1fd000dec801a8d567800480805df1027128803c60eff000182ae6e000602000005ca096080340801147007ab8801e5fd5040042080035b09a938801408054eb0337f08016,
  0x4fafc006cbf4cac0024d6010c0126080036d00ad0081200aab40001608086e900123c807a08a760009abe56b4003c2cf85c001a08023ad00184080280800f3100129083140a0e680012281914001e0800455005b1880040deba0003c08006fb54b148801208000e508004cf024ad5009c08a681900009c8006080089b030f008038080068312b0b080300808c6f0002b0800408003732ff718813e0800a67180f9c80cc0806e1500185480327c27d000246a4348002809d698006c4feb400056080ec2100083c80c408517bd00012c800e080010f00f85083d208043e1006d0c802e576090001e055fbc0024080041964458c8018080af430022d480322475580106080015b0177b4818e02845003cc089dbd300002880300801b4f000838807c0dfa40003c0b90e8000c080f0a9002f70802c0801a170038088024080259d0011f0801e10bfc4000a0802209001440804e,
  0x90df950000108024080154306632880820813a5900218481f249e84002400285c0002c08141ad00054880600800ffb001df8800aba0a1400420802a97006810800e081264900043c807e08001330287f88030433a48007ccdc3200002080317300520480060279700064344388002612701c03340806aa301f43480cc3e4fe400260800827023f5080de0800d8100146c801243e8b00046515964004e02713800060a3758700000c810a0800e2105e498801608002a1028584805608093f7003ef08054080c68500030880300800dff6777088048ca7e5800d008001c9080041b014209006e06df9c009a05c1d8016e0800025080002f30305500080802881001e44802e0814c11000120800e081972f0001ac80720273e0003a093d92300003c80e4083046d00006c80147a6654000402322c005008051c1003574803c12a1fc004e080006b038e00813874d4f0014a7444640048,
  0x3eb400060075800000a08006850057e4802c0815a5700016c802208022910142b0800e01bdf4003c080059310b67c80d808d0d400880801b9d05025c8012087b2030000d8801208000d30c2a2480a20c033000120408e400080801c8115cc1c802a080443f0015b8801c7f54b000d408014750ac32880460284c4002ad7d2580092100001f51139c80ca0801e6d011fd080c6080425300059480980c504402f208335f500051081e60800095080020907641d00c208324c500058080c40800c110242e8802a571f440128080d2f1000d9c802a0800f2500be00800408eb1e3000048800e0465f4003402bdf4008608043eb000b9880300801f0f012e488030146888003604dadc0076063750001e080220f0050f4803e080254f003308802402fd5000a208028310d4734805808001a304077c822e080003d080010d042f010240651780001214c13c00500802f110010e4801e043e800048,
  0x331080002080006b08000c1d56965001c9b7954001e5bb300000c0802db5001008804e080ace10008ac80f208038ff000d58802e759c2400fe0812d51000490806c08188b9000488801608030b90846e4802608000b306b6c080180cbff000be6a239c0018468b340036080107b00eec8807e21120c0018083caf9000054808c094bac004c7a469c0074081518d000194803a082e5010006c080c81167d002dc08002576bdff883c008005d10c116880820802735001cec80420800115383790803608009a303af2c807259d0600002080dc9d003674801e036a60003a08005bf080079f003e7d0068022ad4004e38ba800004083bc7b0002e8802c08006fd1ccca0800c08001af00d4f880540805ba30047208042d0daf4001608214cd000150800202c60c0012089cb1d0000f880a6080152500390c80061aff700080776290003069cc100604080010115a6f882780802aeb000a58800c,
  0x80031d00d4bc8052080d925002d1880244a00d0003201a3e4002e08001e7354a50804e0803e11000abc80480802a13000a2c80300800d1f29856c801405bebc008e1149c0003612dc140068080011527823480100801d9900bd0c808408034f1000a8c80fc0802be700327c808a0800407036e7080c808009f70a03c0834679ffbc0024083803900009c801a2ef2e80018080109d0fdbc8834842e6980060081721b0000c8806608046d300d40c803c08035c30011a480168cbb780012080018d0106ec800c08c3b23000024802c080133701e5d4801605a528001408044c9003b60800c08021f1002ab880345011e0005a01b50400c6080021d007020800c0dd80800420800107080043f04ea5d002a46b4b0000c0413880008ceed38009408000432e176080140949daf000028802a080092f03476c80960812f050003888016080cd310056648320080277f007484840e1c627000100801f75176d90800c,
  0x805e1b029fac803c080006103b964805008027770253fc80641e6f3c0032052e5001905eb930008a08013670f3744812811264c013cc1dc4c008c08028bd00221c80e40824c79000484839a08001a311a06081d008002f500a880800c11cfd8006629f0b40024080067f0831d4802201a0d0001e06d4c4001208001c9437970800e080a59d00160c81d208030d7000690800206839c001208025cd007148801c59efb00036080031d5f1804805078682c017a023690002808001013a32c080a808002c500b7f0800202d49c009a7ad048001ecf183c002634f0f000700801a87151dd082300db95000a80801e2500cb6082220814da30000bc80a244a45800fc0802543001120804c02728800240801c810d71c080b008006b908b2e0800c44084800065515c400340800097029bbc80120801a6b002f108036080c3c70007d480265723a8001e,
  0x800c5b00742880263003bc0472080025908004b101033900120800de70f039c808609f227b0000088006080a18700351480608eeecc000a0803cf10057788036080016708001b70561b50050066d04002ac8a028001c4c2a500006080035900c4448008058a140006053ff8000608000e50800329012ba5004c08001bb035214801208017b902a54080020800047142e04801c08109c9001524811a847fb0005a0805c290196a4802c0801aa7002e9c802e0800d2b0e47c88002026fb40070085d82f00009c8108096205900000c8192080100f123db0808c081b7cd0002088372080b639000cf480d202539000c60800241021aac81fe048328009401e300000c01a29800120800115019e84807808049ab00536480141036240010071904000e0848d150002f08034100002508000c10ffbb90072080123100141c802c0741740042080069d34b8a880460813f0d0000fc809605a9f000180577e000600e01600096,
  0x80ac37000f04800c042d7c00d20800125080037101bfb1007c08002e30092588020080417b000a2880fa08000950a7cc4802c0801813022cfc807c0811527000edc806e52fa98000a0326ac00920a1c0000404a4d800614260648016c040c80000e083c4f70003048052c1a640001808001cf080022306447100860803263000e8c8030080116300a24480849d24940024087b54700002c80042196cc00069942c0006002a00000ae08004fd018d74802003befc0012031540004208161050003f4809408117f70002ac801e2921e8001a10cb64000a080139f0b7ff080360ab198700000c807e0496f800480323e8001482e0100016080004f08000651fb03d009808010f1016bdc801c02f5d400b4080038f5c264480320827ba70002908034080025700757880e493f1e0002620874400460d9968003c080075700ad70806e0434a4022e7743980268,
  0x80d085001f04801c02e9ec003208001cd1972c080100801ef70133e08312080006108001b126a00d0386080022d04ea3082ce0865b1f0000b4802c0816949000ff48046080a3db002d30801a08983c001208018370befb8800a3453fc004a0dcb100006081908b0005d4800a0801cb50bded0801e0e46b4001a971b60001e080ef71000734800624bb48004809203800281ba608005a0808fb900050480380bebdc00f60a9544d000008800a71e59c0024080008908000e302bfd50002080068500338880582b8e28015c08030850047a080140802d4d003fb880843e20100046026d5402be080469d0169c884ce081a64b001b2480021b9148002208023510162cc800e0a6240f000008804e08005cb0082dc805a12315800180821029000c9880062cbfb400040845c3d000144805016a11400c4080002508004090eb2e5000c08001cd2a4a4c8062051c70001608012df002f4c80840800e9b00114c8008,
  0x1d8968006c0800841a2240080240279a8009201c9940090081babd000124800a0802f8300bee0801a0801f9d008fd4805a6ba9b80016080359b000d7480f01a80440066041d60001812c39000cc0808a6d0004c882300a77b804f2104a4c004208207cd00035080d22ef6f40076d16b8000480467100006091190500003c80140807dd500116c805a258a28000a0800ab51b5f94802a04c5600024080002b080002f0a91b9001a94f94c00280802a6501eccc8026d424c8001c08089390073508036080008b0229a4807e09c018006208048ef000f5c845a080bfe3000210801208bcf7100003c804e120a5000d808002e708006b900ae01005008018ad00ffe0804c08020b90007f880080d96b80004080b8f90001b0804201dc64000c080564d003da4807a12ce200088d4aa50008c405d7800100daaa8010a080032b00de44802a09cc75f000010808a,
  0x15e490006c08085a500dd88801e21b2bc03de05cd6005340800b9b0013c88038164a6800280800b1529fdd880080843fe100005880100558d800080801e0b003de880700806c65002808803808905b7000118803408002abb7558080560804393001afc802a02698000400a0b00000e0800ed10b0b4c800c0642bc001e0db6500012080b22d002f848042037828006a080009512d2848014080040f0616ac809a0d1c880008080179b286fe8803a08003ad281c3480200974fc003c080595700e764809408001251c02b4800e0cb1e800f6080226304955c805a080055d05822880b204e32400020f95b0005408000c502b3d880ea01d504032408010910426c4827c080dfd500640c821c59507c0016080022d039210802a08004b10800a310031bd000808015c5000b5480dc076584000e3d02b800280800de7071148800608002ab02ad148090031e6c002c0804b31001a148016,
  0x8002e7c43d70805c0804e350031a880b80e6e6800de080217d001554800c082600f00093c8038081d8eb0001c48022080112d0199e080140803e8700b908803a08003d7006b1c805408074ab0003b4801e0379e000305f66400030080006708001a30b85610002081815100040c801e080534100a7e0804208004ff160ab4802a19bc980064080049d05f28080ae33860400186268a4005c08002831bf9a4802a0801cb7003a18816e0b9da4019c0855a8300003c8036054798014a0a8961500000c836ebf0d28014a08baac300001c801c63c054002a08074e101c578800c080078d1b7140803602c424002c5d74e4001c089e2c005c080a457007c34815c0817603000dfc803a33dc20001a08018fd03868480180800a9700a2a480820806b5701b4388024145ef0000e076184004608007d30208388048aa683800480ac8a80062080048b02f0e4803628f94800187a7398004c,
  0x8003f52f7e40802a08007d300f3fc806208008db1bc4d8802403a22000100803b45030fc080320802aeb00067c807608075890036f080b608c3fc004e0826ac7000ae884a201ad5400080812e2f000284800a08000c5336180807e080014b02a29480063fd4b8001808117d10005b8805c08014e304e890803c08000ad02a878800402b6500012080368b00ff6c80c0080003d0b1dd4802608015cd01d720800a0806899000864804228dcb800cc0759f000b0086bd0001608007370103ec80b608140d1003c08817e0801ecb003f6c80f60803a2b002670800e08042dd0034f480780801421015cec80b83c41c4010a0827df9000080811e08000b308001f304860d006208203e7000e8080a0b286c001a00802e2d00070081686b68d000300806f0d016d3080280800151080022d00c7810042083404b00072c80680800ce350cf8c8060080021d014644800408000bfb2278c8006536238003cd22220006e53fd6401e0080fe41004294827a,
  0x57c08005222a43c003c0850bc10001ec804e08ae4000080eda300016080048b0069fc80ce082d3d700005880cc178ff001cc0800c6d23b308800208098c3006764805a01c580014a08033cb00050c83f6080057700f100801608002d707ddfc803203895000220815af3002e1480240800a7503fffc805a586bf0007819cbc0006e084bb03000244801c0800097080028710686d001803ca2c001a2fe538009c4a82d0006a43bbc4002a080485900c048800c024750004a4b63140018138c3400280805c4700444c805a021ca800020ff28400b4046d2c018c89768c00e4080671f001924802405d98c00400801505018ef4803c08004274e1f14801810e984008a08006c5112e488012080f1af001014809c0baeac0062081d491000f58803408095cf006f30803ca0bca8011408002ab39a53083f20800061042d24806c0c478d5000004800a,
  0xa2f0c0018370044009c0801b4f000c84804e0803c35001ec080624f8cc407de08b2c0001408866e70001488036c9effc000a064698004207893c0006080008b052698804e2103e40006048a20001a08009051af054801898ddb40040080032910520480b6080162501e7d0802a020c3c001e083f2ad0000808048082dbd5000470805e8618c4000e0802dc501ffa880ca08001d3007bcc80180800fb300258c8018080045d005724806208012fd29a0e0803a0800ab53c090c803c08068590002c4803e080013902a328807612d49403d80801a17000c3c828a115f780028cff0d8003e1f928c001e13154000b2080010d45ccb4800608000fb08001370127b1008c082b6db0000588024080089b04057080185f4f40007246a14c00c6187f9000040509b800180800239080044f009109003e0814441002d8c80cc0922abf00001c80420806409000a008058082c23d0003f0802c,
  0x1dd5c4001a0800833028468803c05380000b20c4614043408c8c4000408010af32c55c808408000e5080076d01c225001a01a9f001800801c19006ad0830a057e1c0078080164f0027e4805c082b1d500005c8022080614b007e30800c126768004e0800ef94bda94803e080dc3900064080187da950003c087a759000158800431f8f0000e0805c0f0081648010061344004a0883c0002a0391940046624f6000087a0b30002a16d5c4003626fad000d20875c5900007c82f80814e0d000114833e080364f06d4808004a404180002307414004608002bd03e6b880320809af30004f4802e080022d08006550084a9000e080b82b001174803c081dd970000c480ba0800841010d60801e97bcc4000a080357100195080860803d7900091c80e20800397024900801496386800300800dd3042cf8802474a430000a0800493008394804208000bf0b7c7880680806ebd0007488082,
  0x81c97c003404f38c000e0810d81000a10804c0806bbd000be88006083af6d00012c807203af08001a062ee4001c114204006608030e5070e9080a2080ecc3000f24814c0578d402440fec6400b00812acd00015480b208006bb002ef8852404d9c000460802383036d5c8038103a74001c080024100a13480480803f3b00425480320807e7d0002088004080d321000ed0800e0803229002cb4800408051e302c9c48044080189d003304801e023938006c080030100701080280800d0355ce00801808008ef036db08002a5275c00580282fc0066080314b00bf70807808009550436e08260dcba60020a08534b300005c80780800e5d01ff8480b2080432503eb68803c0800b9b00dbc0806208032cb03311c808408044db001a14801c080046900bd2480f006138c00140800d8d02ec0c8030035564005e0800d8b008dd88008080062b009e98802291f9a400060217c800bc0d6dc0000a,
  0x1f4680046382e9c002c0800665044dbc801e01f0a80070080413f0004388012080103d00d08c85641b9c2402be08006076a0590806e6bae54002a08038d705f1a0802e0800f250e67b4803e0800a7505b47880120888bf100001c80220800061035ee080320801357000f34806c08062db010234800408018350365348030ba1614001408001f704f7bc805a04bb6000340800d3d00439880c208014e3001eec806a080096b004e608026080009d08001fd043b4d007e080ed8b0001e88036022954006425da0c0012669cc0006c19153803bc40dcf0003c087c00f000068801208003df32b6b48012080040760aa90801608024cd00183c810237a28000c60800335004a1c802a0800a310b6b2084d0080028d02c200806a0836d0f00005480680800191042c7480063b6530000408023f301c75880424c5534002008008515c6f0c8004080489b00066c800808004a300430c800a0258a800080814a01000f28802a,
  0x149ff4001a7b57d0006608007d30f4e5c808238202000265e9a24049e082b5010000c88004080008905ab1080180800259031020800c24b14800300845c430003788006080036d08004b100afbd00120802329005b98803208000df08000e50242b5017e092e0cf000018810a085b55f00015481bc080179500927480b8080c83f000ffc80b0035efc001c08248630001bc809c41825400860809b8d000440801c0cd1b8000e084a3230000f48042218a680016080ed6b00014480060d0fb00024080094906d5488038080265900ed08806615ebb400a60800101080010700f361009c0800223b1cb88865a08000d30704f4801e25be58000e0807ef700280c80183309d401261285a0000c7d580800040800f950018008032081eadb000314807801bb8c0016055c80003610c95c001238181000060c8f94005c01de84001e1760b0014208003010926ac8050b6d044002a,
  0x345f44004e08154ab0003408060085c321000080803a56ced4001a02ec78006401b75000840800125049278801ed3e99c006e0808461001270808e5778fc01560a3fc801343a6040027402f3280008080565f006398804699999c0014098f8400640816307002934805608017f51236e080181968d0002e080019902a2f4806887aef4000a08009351b5a90803282dfcc002a080070900ef38803a086c8e100008480740812b3b000274803a08008bf0c3a088008080908b012e08803a080085f626a6c80e017bebc00420805f2700736080b80aa430006008b5d39000030801e080013d08002870148a5040a2ed3e000700802773001380804e080035900ef7c80381c0c9c000c038dec004e08006fb5cefc08022080013301812c8048082bef50005c480180863ce9000054801e080007108000c141b081000c0805da902b4588050043dc800ae08006852bc90c8108095256900001c807c,
  0x1f63c00065921200048564eb00052336a2c000227b458001008007374939c880020800107302434806414288400261397f000040804bad0022f88056088fedb00006480301bd43c001002d62401460877dcd000050805e603dec00060901c80020080e0530001a880f6086d9c900014c80ca080035f16195883d4080673f000640819e0801fd30a51fc8102235600001018c4e00038080514902fa10806a3fef94000c0809751000ffc803208000bf020ba0804c54dab8002a0800fe9013e0c80e0081bf2f0002a4803a0800b030eeb0081385856f0003008012fd00c2d080325d8074002a0804fa902c3c880780808047000388803698a994003441445c002a01bae0003802bc10008202e16403565eb34001b4022ea8003607968c002603dea0004e341f2c00601d9b3c000a49fcb002ea,
  0x294fd8000208991af00006480220800b2345e490800810001df0aff60802e0804a8900072c80cc08004e1006ec4809c381564016a08000a308000c70bd1a10034080044501f218806c4d472000320803ad500aa8c80280802735001734801e08236230000f080780800047033cc0808c6c3fb800160800bf5011ed4800c08009ef0430d48038093659d00001480c62243f800540800c8300614080c015d1c000460e043c007e0802fdb00e628805c080095f3075808454080bb9d00016880080807fb50053688028075228000e5e992400480803ff105bf9c806a0800a7b00d548802634a96c01900807e290001ec819e0802813015750806e0801529010774801e080b07d000c38803a01f4640030080f0a3000174809801cbc4000a0805a01005be0804a24c45400e202c8f8001408007e102ed60808a021efc001e08021c70282508064080079d9ea558806624d614012001e57c004808006d901b9548020,
  0x80038b00536c80060874bf70000208042080cdd900032c8076080115906951080240800bcb02ecc8800c3eb6b000860800607008a4c8252093e0e50000208066080016f08005a700eaed0004080926b004df480240800a9759685c801e3f45a800cc08001e709b67080d8bc25000066063c9c001a080011900f20080461f5a8c000206239000224605fc006201b02802da0802a8302dc0c827c08002511e9f6c803e08005110107c0808401ae58000c0b1aa0001c2fbf680002080955f003d6480241c249c00820802e330018d8804407627001140853db9000068800a082573f000c8480500803afd00061c808a08000e9026fe081e603572c00ba05c7a000100800409597cc0801e08004a90265d4808408058d300042c80126badc8001408007790063b080042f200800b0173e7801920800fa303be04834e08058c700f188800403a8000012080001d0f0dd4800c36fe040006,
  0x80098900277c809c258dac021608011270025008028080059900e730801a08009eb10291c801c03204c000c0801a21005604804e1b987000ba080180700168c80e41b98dc00661329180008027068004e02911c00a803d91c0028080340f002a0c80780fb3ac0056080042d152ae08418327e700030080238f0b2a7080020800eef0095e4801c080060d018bdc8014069d0c0016080545f003780806c080048b004308802608048cd00400480060b1d90004208023090126c480dc080472f0030fc80080dea9c00100816bdf00096c80b008048130099ac822008017b912354c826c08002c507c834805e08033a1000f90802a0800dc7003084800e0803fbf01d2c0803604198c001685afe8001808112ed001308801208004cf058224801a088992f00002080520803c4f02a59480300f4f14006e0f6bc000dc3bed2800e008ce023000038833c0802ae30013108118080011b1c9260807a,
  0x57624002a082116d000348804a0801bf704133c8030080074bb60a1480420861849000040805208000250800115423985005a080bacb0070f88014080102500104080520803c7100b4cc802a080016f017e9880e60ff7fc00880802fc306a91480d408007bb02c654804e0869269000208807008b4cd1000018804e080035f004efc800e08009a990cb5081fe1dc6fc02ca06ed80025808000c58094d08046080090513cefc807808297190001bc8002084a9cb000050805e08039a70006b4803c0803d4300072c80908f2674001e08002410252c0800608105f50009fc805a08001759b760080321aecc40022080025904432880180bc6b800440820a010006e080400800059080022d0fa9e1003860c7f0003008002a51869d081ba083e71300003c8002080009508000c102691900700809ba10001f8801208013d9001074801e096ce55000018806e08002410073348258080a6e7001bec80420800e7d3a0348807cbbb63001741755a80060080030556bf088020100006b1bb4b880a2,
  0xa31c5f00000c8044817f3c001c08000a308002590463d500a8c131f4000208367030005c88034082bd8700012080063b3a84003e08016f902f5a88106080387100f6b4802008023f900167c801c08010f30013a4805a1bd3e004ec37e4f803fe08003d700925c803c080033b0099dc8012080309500529080100bc130001e02799c002008018e524886c8046080011b0b8a8880020804dc900ae44800633c298003c080066504bbc0806002e28000a00801c13067ec0800611268c00200275d4002402c28400241b71e4001808015d702d11c80181b655400103b27dc00200812ea70003ac804601b37800360bcbbc00c8085364100020c804c080028302c934810407e70c00be8b1a00005a030e1c018001ffbc05360800593278920804c08007137568288024080001731a10080c20800a7511504c80221b09480032467da4001e081f9430010d88046,
  0x80582b00609c816e0e42d0001e16ff8c05540801a110016b48006312500009c08055b10354088046080002b6d0e84802a08006a3008fb8806c01ca70002008145f30005b0803008000b307eef0800a0851f25000384802c03103c003008100b7000ea480b2080003b112ec08044891a180016080091d003d2c803606d7a0001405f91800043e74b0002a08016d9001eb4812e3641c00046080ae05000444801e08000c105f538804256343c003e653e48001808206830013e8805a080226300199c80ee03f588007a02fe6c00a8080077301c2d4803a080007f29220080681ecbb000dc08046d50016c880da01f624044a0803dbb0007d0819e13003c0010090f9c000208052db030d3080700846c9f00027080188a48c00050080aa570001a080b82aef10000206991400040830b0500015c805a1a8c5000f0050e500068025fc00052,
  0x80f60700106c80a609885000681d0660005e01c794001808d474f00006c80380521cc00362a6d28001c080013d64f3208080080033b05146080480803923000eb0802808003f508005270043810044080028d00677880040801ba70225908024051af80024080044500ff6080500b54c0005e0804f7b00d6d4803e0802ac50040d88046080086906767481880826b2b000b6c856477dafc00ba0aca500016d01844011a08022e5002970802a085128100006c801a0c3118001e4b418c001c0e1fcc0036080665b004278802408003f102a060801e043c440024080010f10e7a4800e08001850800359045201000608c236f00005c809608019ab0029a88018080a52b001f58809c2852600004025ea8002a080006707146c8078080023b0120fc806e225f8800760ed6cc00600800151074184808a06cbe800129faca4003602b5a8006c7508d0021808000493b2420800a,
  0x800acf08633c80401bf5ac004804e8c40006080156511fa3080089de5c0015008002ab1f64608022080205100a8cc807430f61c002e080002b121b78800e0b8af49000004800a407598001e0809b27000354800e022cd00070080165500c03080025a64fc00fa080089b0021188008080385f02ef1880764b9174000c87d7dc019408000a308000f17030ad00a6081b9470000f081580801169001d808586080363b034ca4801a4c4cc0000a046fa400180d2f54006808001df23b6dc803c0804c73004f7c802a0803b2d00086080a0080aca90034e0801e0804a57000e1c80720800a13139500808c08009590107a8801809c448001c080025108c28080320806dcf003c14800c0e003c000a08035dd00fd50800610000c503bc1c801a253b70006a080018d019d34803e080d9910012a080700805ad3000d80817a429504005c08082310009dc861e27dbe8022601b2c4002a056808003e,
  0xa6ab1402e20800071ccbd48814a080cb650002948002097ab5700002080a20803b39002fcc801018135c000c0800265008634801a1a6a1000540801a2d003028820a03f15400cc081a98100014c8162080006b0800283066cc90064080133709f930808a0800e570691a4803608000ad018cf080060805e450031ec805408024b5007cd480c68b5cf0000608178e700057c80140d12ac0010b23b54001a080013308001df015389007608049e7002bbc8074ad5d6c020221f7b0011404669801407c6d7800a0082d4bb0000d881440768c00014080ac1b004798800c08002a100730080365af05c001e080dea70002c8801c26a8a0001e080364d02afb48026080015d17bbc88018035f1800be0800761024c9c800e080266500d69080705db5b00084080103d003e28801e081095d002484818237aba801740814a290008c085500804c0d0169e08086080824900046c80189ebc0c002e2ba8c8000e,
  0x8020ef00da5882b43622c000fc0800265069158803a08002091e6b1c805c587fe4003c08fbfc002e08d45910000488036080062b27f3cc80329a9328000c0337a0001e15db340028449514005408016b50e222480540832b990007148096080259f000ee88008180001d4177888030c61fa8000408005b31491608008080f4130045b0809a08284b100048c805008001f30319f4808a1fd408007002098801da4c7604014a0800c9500d8c0800e080b52d00019481d80650ac0012080d939003f30810408015d7124a3881720801fe702c8a481ce0d087800420852fc30001a4811a080eb5b002790801e04c164008c08008ad006bd48006031ed0004291b56c002e0806673008bb080024f598c000c0a711c000601ac48003629653c0010080127d3618fc8050080cdbb002abc805208047cb00b1488056080458f0031b48048080092504b064801208006df0a07c8805e,
  0x2ad268015ab552c4001a2da4c00060080d2e3001400802a023a7c0046080090700b760804808003df107910812808001eb40e340819002a12000084041700016080416501110c8090080543b001a1c801a023230003a2e00ec007a0807895007148803a080001dc49a1c801a024280006408033f10015a882880809b770024d8830c08018b3003db0807a0801d6906a6b480224346e8003208114bb0027f480240b9f415000004804c1c751400781b1aac002c3b652402c208004431007e8808a08014bd351aa480020800665005b90805a0aa8ac0016080022303e070805608001e701253c802e02e8180014041b6000040800161059f2880600800b1500a3088032080535d00165480120c25d00030080024b00695083f00801999001b5081cc05f478002a0801025002f94805abf9910003e0800f47003884801c083e95d00003c801e21a200002607c7840046,
  0x31004000c0b756c008a08008bf358fd8802eaf69a4000c0802f27003da48062058e200018121c3002ec08009710039a88066081000f0013bc80b00a4a8c0016081972f0003c0802c6166a8001c0800ac10d293082360803ae5056e54819e0ef37800dc092fefb000030808c082de5300005880c0080035b00ba58803c08043e700fd40804c086ea11000078800816134800ac15a2c0002a08017f500b0dc80060800ed5007860803e0882ce700010480820800977d6b5a08066040d7c000608042230141a880060801613001c44800608003370da070804a03a0b4004c08c62e300003c80da02989000d801c7200006080153704d9a48076da7a08001e0487a4005408129fb00060c801405650c001643f4d0005a08201550000cc80ba0e242800201bde9800ba0866a690000ec81068457d8015c18225001b20c81740166064aa0005c,
  0x80044f19d388810e08005c9027654806e2c429000c4080035902f1d88006080043f6256ec803e3b7560001c0839ddb000078801208015c10038c4800e081fa350001888012080024b503f0c801e0800871003f9880a00801ecb0023288144080528102b50081520808fad00031c82580800aa904384c801e08108a70008f081500801183006d3080240804ad5000b78803c0386900010081fd3b0000f080e408003ad2f908882fa6253a400080800e1744431c800c4eae9400220826315000eb880300800469d58988801201a4b4001403730c0036665c90000aaad75c01da09c4a8900001880de0800da35b2f848390bf0e44003208845d7000058810e0806d0f01aec4801204e95800dc0801471159ff0804408001df0800293015c09002208004e13c0444803201a7800046080199903fb7c8030100fa400500800335082c948012022570002a04c2340082a998180030080acab002cb880380801807216cc88012,
  0x8003770eeb78805602b214007608070c7000600800c080406704f6c88048096154f000018803e042764016862fe4c014419ca9c017e796788014a080493d002f9482de7213180040080214f00a4b8801855bbe8002a080010f01f68c8006c156d8003232b48c00b208c1885000060802008017e12907208082080010118cb9480480800a2100de3c805008121b7000734801208006a104a768803c080044900f9b08018080d7fb0002608024085a895000028800a34658400140807ef1004b6480ca707dd800921017f400046ce1e4003e089fc5b00002080400801127001ce080720ce76c01a6080085105b2108006083998f00035c803411be240098039c7c00f408021b30028bc82c6080042700dbc8804c080653f000c00802408000532413c8800e08002230b74b4804c01eec400aa08033fd03089080180800dab002780806a2fc84400140232e4009608002570079188058,
  0x39b5000300820e0d0007d0800c049288003004c0180124080044f004770811408011ef000c7884ce0330840138486e1c006c0801d2100a14c80141a4a2400242e12b4002e08012310018d8806e08002bd0cb444812a0803dbb0067f88140082523b001118802a21fc64000c080330700a96c800608214cf000e50802e08031db014a9c800e0800397319088805e5894c401020806c8f014e388068080685700443880180f080800520800611002ae4804a0801565336be0800a080ef9f0001ec80440803f0b0005ec818408001b70b44ec809e080348b000740802a080055108186c80be03edf001a408006ad070698800e1983740072031168009a0800e4b187fd480748038e4007031ccd400660407a000e4032988006203984401bc286eec0006205ff0002e08050b7003204807ebd7338008408000e5080018d1a6f71010e080048b0146648044d0c0b4009a,
  0x419224034e08026b300062880220801ad703054c800c080022d281ea4805a02f6b8006c083259d000810803c18f5b800420555240042080358d0007b0804a0b0c24001e083b4290001008016085e22500003c8284085161d0001fc804e09fb7f300001080a007ad30000c080031306c9d8802c179380001602178c001208000c10140d080500297d0002e08044a5004ecc800601c908002aaa9e140026080c24b0005c8801c3bc5b0000208001af00a7e4802801df4c0446085a6fb00007082a408020510094988044095cf79000020824a34a31c0018080064d00384c805008005290b7ca48018080042d00c68c808a0800f670012988004080143b01dd9080920802851000b2c80162fd7200050055c000028080202d0064b080240802ecd078eb8802a080040900b70c801408006f70a34bc80540961dc00220800a31020a00800c08001370fb928802c5cf1100028963cc00008,
  0x89ebc3000034850208a0d3f00009080320800b8d0063dc80a80800c770022048010086ef6b000144800209450e70000288016080009d080043f02f94d000c080014b2017748018081b865001c2c800c0800bdd162f2480622cc49800060fd98400e406133401aa08d87150000208040029820003c06d758002a08035c3004df480540800f5b001224800c080006503125481520385300024080004f5e326880069f4cb4007c0c5e8c0062081b1b500022080e2081139500027c8144093654029a073fe0000207ce3400160987900030080017f08859080a408000bf0f119881369dae44004203f1380008a69c78002a08046d3033694805203153000b070321000423dd0fc004608004430bcb2080ce0800dab7ae84c815c080059901f73c815008003f51213fc8010084b4bb00003c8020176b0400165dff60000e17a604009c6b79940132040768020a,
  0x13f374001208008a504d9e8802608002dd0800481008aad0004cf3b3400380777a4000a080001147f7c081100800059080015b046421005214ad14000e0804ee90011208028081d7a1001650801808005a7256ce080260ac27400400800cfb13961480149b048c000a06b0880024080bf5f0002d080b60801a110012dc8058080001f08006790db54d007a08005f3387b00800a1220f4008c79b91c00c00804cf103f53c80e208012df00ed30822897d04002d008005810058e0809e080032b5279fc80a008034ff0121ec80146c7384005ece0ac000d2030f3c008a04ab6800980816bf1000238800601e9c400461307400018081ac990006f080068b2b1c002c81cb0c00780819e8b0004b48036411890005a09768bb00002c8024aa966c006a0805b250159008008080263b0140b0802802be60000e518a5c001e08001251d7fe8804206aa140142080006d45894081a6,
  0xb07108005002ac980030088f18000c4680a0001c08002ef00c19880b6080006b0769fc80fa080472f0006d8804e080076d2d6504800c0803ec5001c748014059774001c080775900021c802a080083f5f922080081ad830014e77fcac069e08008cb007298816e0802fc3019594800a08023c5004e18804a02503c000a080012508001fd0be7a1000c08021f50ca878800208195850000c4801c465c6c000e02c450003a03cb1c000c08523d90000fc802c08533390001c48082058ba8005a0cecf40032093010005e0805ca700e784802a0823833000120802c080023b01eb488018080098902a42880340800a390532b0800601ded40080044b34002a080460300d61081b005fdd0002e0873cc00242cec74001ea80d500018080011b5997608056080374f00a0ac800408fe8c900002487340803ab700d0cc80703f1fd400300801537219c0c80600595440024,
  0x922f0006c0821a090001b880ac0802e6f0029a0812208003f5011bc482fe01d820003208003ad01aabc8016607c50004407cfa800360803029000c5c801c263d9c002a08000ef1027b080d4cb904800720800d0f1027f480d85ea3a4001202bd50002a2d0a6c004cb495c400863d34d800063fbb3c0018080019900b7048040103854005c02257400180805539000f3480362828f80004080015d06402080f2081abcf00028c80187bf88c006608019b506a7c0801657036c0006080065306f5e880180a9b48006601cddc010408000494daa4c86ea0b1910000401ed68005c77fc900064d1bed8004402db6000a202024c00040800139080013d1b1fa5003c0802d3b013e6c8026c06f50002e022e6c007e18ed48001a080026900ce548076b086f8003c16722000421a72ac0012,
  0x4ad1cc00361bb1c800469e8bfc000c30d34400720b3370016a081794500143c80dc084f83b0000b480fe7a26b801a202085c00300801e490012fc80660800751004518802a300594018e08005e73a66b8803a2626a4015208002f9035530803c03713800520800347017994815e080393d00174880dc08000a34dc6a0802008002a5172160802808005299b667080080801d95001b808034098088004e08010f1004d1c8036080091d0084f081200800419005f70806208023e3000884804608005b3107e8080260515b403660207280040204948016a08085e1000f04801c20f8440024101d24000608499af0001c8801edb0dec002408033c10032648012080469d001b60809c080040f02d3a8800e92bc54000c0801c090051a4801c73c7f4000e0804dd7035ce08034080058107c698808c080026b0ad4a0815a04dc4c004e08001670227d0c0aea35e340032,
  0x80bea9002094804e0225300032837e240028421e6c005c03922402bc1b80dc003c0800c313c855c80020802c35000610802a03a9840042081ffcf00011880e4080035900ead0832a0803aa9002ccc814e080008b35da8080c6083d1bd00003c80de08000c70974e8802a08007cd0c9bc4801a0804021000550807608001f750d5f480500800b6f2c1ca4802e08014990cf678800e080187f01148c802a12ad68001c089160005008001cd475a80804608001eb049c44804a08002410a6de080524c5e4c01700800607002d0480a626031000c0cd41f0000e0833d910006ac802e0801279066a08800e08630670000bc8024080139f08f0fc805208bc81f000030807a0802a6501067c807c09e33402de0800dcd6d9a0881b608009e32a2f2481088e300400ba0803be1003688800408000c508001eb04a0d100320800283016784807c02a96c0060080047f00b40c80060800e7d007a5880d245ae0c000e0850d8b0000b88072,
  0x806e6c005e5b023001fe4a60ac0024080011508001af12a29d005a08003a901cf088018080083302dc788002027b9c001020225400200807115008884801c1251240054082515d00023480ce0a6ec800660808a5b0001ac8024097564009a080d3fd003d20801a04f94c00c021325c014e080018d1f7670828493d1d8021cca027002ca46880c00840809f37000fc480220480f000a4713848004c180001732b830800c08ab87d000078800e080474b00124c800408000ad11b83c803c7093d4002a0806cfd000258802a080580f00123c80664e97f800060801ae300639c802008503bf00011c801c613cbc00260602a8002208462d900033c808a080001d466a4084aa080094307db14800e08003050211d0804c0bb39800320800e870baf14804c01bd14007a3a3fa8000c08002874907b08054081b6710002688048080052f0057f880161468440120,
  0x803b4500196c800c08002230096648018083c69b00007c8006080035b0846e88016c922a4002608008e903430081ae08001d305fd0c801e0d315800300800fa3547a288020080009716f058801e080bfe10075bc803c08004a300ac94805e0800049051ca8803608013272de67c80ec083c2c90000d4815c01a90c0502095d4dd0000188014079eb000ae080ca5b0001648046cd9ed8007208f43c00600ab21c001807005c003c093ee6f00000c80e408003010258b4800e4123e8003c101de0000a080031d080048100612d000802d34c003caa912c003021389c00e808005cf351d1481be080307106df488042080106902ab3c802e2fe0680018031878009208064f70038cc8030080083f5c30a4812609848805640801993006250804c08098f90060a880321c5eb4005208004d501db50803609fe64001e083ab5f000378806e080143b0072148010080019901d2a4805002bf840030,
  0x10785c000c02817c000cba0f24005a08091db0019808008080184d020b70803c080165504a8a88130085275f000048802c080796700b0c0807e0f65fc00ee080010108001fd0462d9007e080031303f63c802a08000d307933880140807a11004b50800a139f5c00a40800cb901cc4c80a6080045d21b35881e00800ad9130f38828e1f9f5c02720800f31008f98800c080676f000b508030080014b277db0806c311c480040080411501e798806c082aa000322fb804000a080178d0dba38800c08000d301af108032085e5190000bc800a0822b6d0003a8809e080215f0049fc80120800a6f00c9f8804009bdd410000188048027af8004432e9a0000a08003b93a5e7c80300801dc50043bc803e080238f0f79308268031fe0002c091fa6500003880520803d1f00041483d40802659085b2c801e080da5f0001c0807602712c00f2092710016c082d96d00010880060fffcc0042888768001e08001a505a21c8080,
  0x8000f10911dc801a0f6770003c0800095137a6880ac080034705ec2080060848ba100008480cc4d121c0002c4b6c8006c291520006008001e7207b2080360805689003184803008001f700f06480180800971005bfc801010abbc006cc04b3c00149f72bc00640b301c000e10d0e0004208000df02020c800cccadbc003002e00c00ba1390d00004061fc8001e08011d70073bc801a243278014e10c0a4002c080099bba7e148030080690b00cb84800c0801e0100263c800a080119b04141880140826087000110808238aa5c00560805fe700422080fa08055e70018fc83206ee0940078080038f01fb048024080236b011d5c8010be46dc000e08038c900fda88064080078d011f10806c0800fa7042678802614a884008208000677c50d8802c157d500150024d1002820d3a5c00de0803497001990809402ef08001a0815c190009048028,
  0x801c2719e7f880060800977005ea480b032422c001e0800a21010630807c01cc98002408009256e3610802608175270007fc801e21ed88003c080230905e6d0802208275ef00027c802008017e9002dbc80d003efac00740800d79018bbc81c8020a3400f60806f1700719880340800623009c60800c2f377800504a48d80006080071f02f47c80120746c800360228dc00e2a5b5380042080059f3212c4806c0800a7556147482d605850001443871c8002a080040903072c8078b600dc00ba026340003e22ba94002407945c004c08004cd006c24809c0901edf00003c8258088f9330000b4804e0807e4100462080740828111000ea88082080b683005cf4800e0255e8002aafcf6c00300800e8f001dcc8064022584001a0806697002f4880a801faf80066098ffa700001c80060800409032000803608055790186ec804e08035170015c882500800151013428823a,
  0x80059f00afc8807a58aa2c002a08011f500a0d0800a081e4e5000114801208015c5009378802402ff100006080095500f63c801e41abe800c60802b6f00186c804403d61c00d206e7d00054122968001809492800640656700032080619d000e6c801e7a6a50018a27afbc009e0852d0b0000a0802819311001e8034b8001a808101270002708132b0022c02224aa978000e02053400242ec76c00120801a690e620080420806f3d01b19c80161783b0000208dac6f00004c8028080248500192c800608008410061b0800219783c001e080222b01649080e4376c8800168d6b3400c80430e4003c080009d086a74805802ac3c00aa0768b0001606453c01940cadcc006a080028776fae8804427460002147fb40803741426100012081101d004444800c08180670018d4804608003f5005b388018,
  0x80917c0058081cab70005dc802c081315300064c8186080d64300047880721c5e24007c6be56c014a081fba70004f8812c080139300e34080aa0802f7500056c800c089d94013e0600c8003a0801a7d09a1dc805422fa34000e0534a0002a080157d00445c80287bd73402de1b214000220802b69002004801e02fdc0001e0800223054d7480d20801693183ae080f00800b65170b808042080037302a7bc808c2208d40082080975b001b60802612c3ec000c0823377000b3c80ba08002c501cc7881ea08007092c0c04822e0804d9b0055388014072350005e0c896400441beb6c0016080025908002cf009cc1002028f100001205f5ac005a02ced801c01a3da80026080420701193c812608012230200f082080807219000600803804f730002a080151f00dd54805a08027b3029c988070080303b000af880844c52a0001e02024402a81865d4020e,
  0x8002cf00ede4806c09822af00000c80c00c4a7c022e080009702914881e20849f400640800be1001374805c048efc01b0080006b0c665c801c08511ab00006c80260800ce315ce80801808025cf026210822695ebcc011c511214005e080048b0033308062081a53f00215c803c08098e3000794802803b31c002c0800a49005ac480225e97b8003e081259f0001048066081306d0003a080160801a4d00e2bc80800c630af0000048028080310908cd3c81987e390c037a04c400003c08002950095d8805a0801f910017fc800408007c3002244803201c76800b4044300001c0800049b7a068807808018e5003ca882c681f29c004c083185900051c812c0ba12c001433cb5c000685bb6800460801d71007104801a08001af81f268807008002f90050b88002b7646c00460ba228004a545c0c01cc0812faf0001bc8072080586f02227880b00803f0b01ef08802e0800e950020dc8008,
  0x834d8004e080138b017c6480ea098748001208001a500b2bc804808011ab032c648032043750004608039fb004884805a0864da5000030801a08001611962d480520ff948000c7f28a0000e08002f90247f48072080018d68ce60802a08031a909916c8058a7e9ec00120807fed001c98803c0800029080002f23fdc10014080903b000ed88034563910003808004fd43a9c0800c08003ad0105688090068cf800be0d635c01be0801ca50502d080160800f670011f4801e08366c100028880240800049041760805004fac00040bc9640025831f5f001e80800acf0bedc08012083c0d90000f480061381f00058080059f004c2080120802881024fcc8026080fb000040806ff50004c8800608035bd00780c805a034bd8004a08005fb00f41c80424a6d1000400800a67001d7080f208b53f900001c808a3faa3800e20eb3ec00380298ac005a295850001cca4d18004e,
  0x38624402360255f803f6ba23d4015a080013703658880b408149ef000c30811008003290ed1d08010cb67f0003c0800d796c6108800e3f6c34004816453c006009f93400306cf4f400100800199080027703da1d00a40381dc008211d9c0007e08010bb00141c801e0812cdf0024788014dbbc2000b808000ef15cb70801e080a5fb000ef4802a08005db00fd2080a43ff9c80234025db000ba1e8b6402a67184b00094080015d08002410246a90012080099b2e2e64813a7ebcf0023a08024b50a62bc802408076030003a48006327c080082080024b30e3f48024080468d025b84804e04e600004808003130498908030084d677000270800c08002772c887880205f8cd80084081a8f900101080060886e210001048022a088a00018081a0f30001508042096732700000c8006210a20004a0868ce100002c85c40e7d9c01440802d4305ecb480880800463126b64802a,
  0x45636c0008080181d01298c800c0801ac9000c74801c08015c10027e480b0039664000410000951611fc801a03c06800600805705000698807e0800f67006e8c801208008db04952880229564840008080081505ff148018118e94007298c7d00024738ec8001c06e3d001641aeee800220801093000ef4802a46155000140802d8900bc38801c080828100399081560801ca5016ac4802c480164007208000e9080015101d64902a04c09a8035208ab7ab000084810a080006b08000951173d10046080aef5004524801864ecfc008c080202d023df480760800c5f02499080561c021c002a0316f0004e11147c00ac08004e100567c80ae9b8320003047eb0000080801675002030802a99dfc4009c080384100059c80a0a4c19c0006386718000808001af00b8a8807608023ad00e04c8012080010d08001df0ced7900747fff10008808001b706270080842d7cf8002a,
  0x8012bf017430826c29781800fa036f24000808099c7008a1c802208006f1005f10804e08008830039e480b40801ab9010284824222cbb802f2023e4400d20235e000140842e330000688034080007108000ad069931003c0801aad006288800e080019131261480543e85440016080099b10a0288006059d6c0014080109d0f8f0c803c14515400460802db300069080020803acd0269b4803c080393d00059c803408912d100002480a408000fb12c23c801e08d1f0f00003880180812db50001788012386c9c010e081284d003688800a0a0104002606e4e80034dd31f000ae0e2ca400140804ffd0007ac8024080095504e50c80e401c51c000c0801b910a3354800c080c6cd000124801c0811ed90023dc803ec689d8000a08048ef012654811008006a1011aac8004080247d000bdc81b20216f8030401b45002f427f1c800cc080189b001a10809008018430f3c3080540800989002928802a,
  0x91312c008208005f3ddc238802c0803143000890801608017f304ad6c80140800bdd00b4148174274654029a080080f019180827c08083e70045e881fe0531340010081eb7500012c8002080ba17000298803446ef00004202d21c003061eb4c007e0800a611b94208024080438d0045d8819408021970146f0800601eadc0040b1b454001208003ad03330080124d5044003208002570f5b1880400801ddb0174d880380805f65003fe8805a080d5b90008fc801c080348b0093cc800ccc207c0072081279f00012081940907d80226080018d04a42482780800239a1cb9c806c108e2403cc0801bef0018ec80462ea040005c0800b157bdbb8800c0801f01184ab08006082baf500006480545be824001e2dda80003a792c8400060800097112800804a081e0f700019480161977c000060801cb500b16c804e8dfbe8000606c3b400180800a3d300eac800608021b500f2708060,
  0x1edfe000660802ba3037f8c8026082b721000658800a080003b0b6034802c0813dc900013c811e080561701f9e081fa1bc5d400220817dfb0003d88006056cdc0038080ab1100c184802a081f9630005a88042080004908001cd3f7d75002e08006a10024a880da08cf44028604f728001a11e924000409061270000248002085c929000028804046d0280068069a880042080f241004d5480600ed01c0052080493701f5c080480431d001c808001af0f906081920817f2100048c806e080021d01bd60801208a17910000dc81cc666bc400c208058ff003fe0804c065658006e03d324003a029bc80024088569d00015080bc0802ee706fe98802802e7b80056080056500c0148298080015100c54c80566034a000fa0a3060500000c801408019330047b480180d2b0c000a0903000024080026b080079d006f7900840800a139c47d0803c0800089026598801401cbb000a04e999000c2,
  0x800049092000800c08000bf0800683022a1900547732c0001014f6a0001e08007bb6955d480420807dd5000d208050043e400058157cb0007e08003d708004bd00b22d02340803db5000d8c81e608000a351d0e0811608047cb024524800c0800f5900232c800a080af330008b880089129e800489ff9c8001e080526100331c832808009fd0578c480620800ed5001298806410002dd005730800e08373eb00073c80be0e2cc8005477e71000b609e2b40018046f8400ae09a988002208005810479f4800604a92800200801381052198803408054610262e0802a48d4ac009e080010f018950800a14802c00088799ac0016080013d0e4e4081108106e000be081f2cb0003cc827ea82af8000a080033b8c63f48044aaac94013008142430000e480420800049443ec8805408104bd002400807408005db0a3d6880120829a7100013480960a447dd00000880700800f4d00151880b606bd34002e,
  0x97768800181d59c8006c1e0ae00020156aa0012a38b1f4002a0800511029778805011d4b800220e826c005408001610534b48038654d4c00520813c150024188014082cd91000190809a08000dfc84f84808a05047801a4082f12b0006608300080753b0049208012128e7400202e26ec001225ac780004083a25b00009080080802c410841c081201f1f00009a0800b570173ac814008025d90a0d54802408006f77dde84802a08020fb0055f0802808005ad01f8608008c83bf001920808ecf0002bc800a08000c10f1ab8802cb887c00012059884004608003cb07d7908048bec6800056080058f88778c803408379570002dc829c1619e4032245c030001208000a38aa8cc80187dba4c00720800c8900c5b8802c080d4f9001c60804208000bf08000f106148d003408004fd1a877c83180801da700531c806e1ede38005a08014b7004cc4803008004930143fc802a,
  0x804bbb005820800c080310301ce4880c60801ee3003ad480847e56640188080017bb8fa54802e0805c5101777881b00305b80372080032b870e348252080011900eb20804a08004cd0887cc801204490800182123f8001e0bf97eb000004801e08004e10a1380807c0fa3f8012e2167cc003c0cb1c4001e9d39d80022080595d00383480446feddc001020040c000c08003f5238c14800c0800679002514802a08007450059e880f0d94b98010a931d54001e02217801740800d87015b9080660814c4001e8cf0a8006a284844006e08003010bc6d88046080684b021a5c8090029d0c00f8042fdc0378652a0c004e080006d03fd10802e080118300231c808c1c4dc4000a08009a30160c88024202ec0006c08077ad00bda8805a081e2570000e480cc5bb26400440652ac0090266da40010080722f000294802a153300006c,
  0x8000a706ae0080fe055c04005e2b8bb800020814bff0003ac807cc924fc001a0816280058068d7800a408004fd012760804602b04403e0045634039404d2ec001822a55c001a852c08000a080013d09450c808608ca8cb0000388004080009708001250a22a1003211325400162fbe30002608003cbaca20c80180288bc0006084f9c3000248805e080206302be8481ca4931a8000408020690192f0804a08006ad00e93c804c083cc4002c0800de702075c80100800097080059f029c650042082c7b9000078800e080629f00419c8006382660005e0d127400da14bb100024080037308005cb0063f9002203bd3c018c0801697000c84802003bd94000a0801c990161e8804a08292a90000c48022af6e6000500800b151af08080540806409006a58808e08010c900836480a475e624000c075c7400120800d55002368801808984800124a761c0082,
  0x80075502e60880ea4bc7bc013218ebb000da3dbd4c00ae080db550063a080468286b4001e02a348005a0800053080018d09021d005c080017500a88c841827b19c01c40819ecb00133c80100359940044085dd2d00009480400713c40038081435d000904800a081096300058880780800cb30011b8800e167e7c001e08000fb015bc0806412859800320285c402ce040b780078081ff6f000618804808014991514888006ce58e4001e3ece50001a775054011e0800209008ac0811cb680d801a20802a8900ac2c828a0a759000700800f4f39177080189f2be0000c08006792450b8804a0856ec70000ac805403004400460800b030d4640804a080010d01858c800626bb20002e44bb5400121721a0000c0d7bf80054081146100426080022a41e4001670c710003c8dead8003e080058f0114bc80cc08047e10184c48052,
  0x806ae70009d88018080229d02c6e880a82125680030080a805000618801208002cf02cf64802a1d4930002a04599c000612cf30008405ae88005c097db11000010827c08352e500017881180801e0102c688801e08061790088bc800601bde0005a0a3f3fb00000c801e0b265000b40809041001668808608009a906328c833a08000e308003fd03bce9005a42fd2c006c08059e90015fc8014d8478c006a08008dd0acec0801a0812497000b3c80c608020e7000700804608003974db344801408a72e500005c81200800329041cbc8012080003b0679888064080a8370004e0808c08042b500044880061ede4c003a0800061630b88801a03df4c00640800dfd0016a4810a0fef0800060802807000ba48036080042d029800800a080bdef00101480264edc60002e608034018866739400340800f0d001adc8002082bae9000068801e08003472680c4808a076b980060080280d002978804c0be560009c,
  0x5685d80026080045d011d4c80400800e3b00d2fc80500801a2f001a848064082956900011480301e34bc00bc0806b27005af480660800281020440801e426bd4000a082387b0000f08048173ee0002008077a7001a608018080059f0174508004048ca8002408039eb00e2208014b78f48001854822800600800abd4aec4880be03570c002a30a63800120801d350ac71c80ae10fb7800b008010af042ef88018124fb804f80a319802942046b000363ba56c007c080983b0004d4800cd801ec002c080059900ade4802a0482d8000acc072c00080800dff00146c8006030d4800a608000892739cc80721ab2a8002c08085ff0012d0807e08007e101fa148010063d440054080157d0da934802c08060bf014abc804008004c7052854805a0806d4f0034e08006080018511f19c80143a6784001e02dad0000a0804541039b04800c01f194001e,
  0x80394d008c7480420226b800401239a8003ede155c00520800bb70ad2088050080188f00dd08804251f9c40042080003d079000803a0b31cc000c29b9d4006e0801723001a08801c08005cf7fa6a080743c38480052080028161434c806c8edd6c005a08027ef007f988072b541fc021e0ac77a3000008800a08173a70002c486120808927013410803e159dfc003a74df00000e17d7c4000ad7bdd0002a01d274004252384800b40800c8906ba3080265fc53c015a080085f007d7080626ad46400129efbd8001619bf0c002608040a30118f080340803a1f00193880320363040006080030502198880220cf6cc001a0800e570ea9e0802a08001390ef2cc800a0800335012048803208000df013a74801e08bf35d00002880045b6b9000425b89fc004e0948609000030802c17f1c8004c080044f01134085481a7bb001cc,
  0xbd3260032e08005ab065bd4811c0802bfd0018bc8130080836f001fd4800209de20d0000088042080029584e4648046080abc500aa28816a46f4fc003a02c970010e2b1f4c00200cddaa9000004803004e41c0046b380f8008a72deb4002a0802d07003660802c3116a80012611c6c00e20fac20001a080064117faa48018080e43b0002fc802e080092bb0352080088de470003008034a5016c10802a08038e30154c4820408053f3014aa4800cd7c65c0022085ba800061c578c000e08012af1f1290802201b8c4001e742b900018080032ba249e0806c0ff61803ec52d71003643c0918000c2043f00056082c1fb00067c8016c75168004808bf68005605ca44004e0801837002ce080100806f170024c080384e0610005a08573c00160800a7f0c0090804219efcc002a0407b8001808000895070d8800e,
  0x37f64016608007cf02b620816a07dec4001603a320002a36d344006008006070816b4801e08037f700717080781f6260001e080042da31844808c08087350105f4803a23bf0801a40803e05002e5080ba0803497000624800603705000620801ca300f304810808017bf000cac812a08095f90010688068081fac50005188028080a7950012a880140800b3f1434e080ae080076d12524c80fc7e0c34000c10ab7c003409192c00120814e4300217880021f29ac00c6d59e48033c0800b510086608016080672700044480b40c80ac00060805453003240800c22f8a800c0080005908002231e1f0902960c296c01c00819e1d001d7c802a0800161080038b019549003c08008f901daf08006085f65300029480621ac060002a080c6dd0002448012035b5800240921765000020800a080067933465c804e08010c1004590803805470000345b7958001408004090a40b0803c080079d004268812c,
  0x1395c8000408016b5022b9080a208001fd016734801a0800c6d001d38803a08abe5700002480b608007f709a0d880b4080613900163080582962200354081a5790007f8819808005cfd47c48800602eb3c006e0bfd20001e40eddc001e087a357000188803c1be7b0000614594c00401e2c1c00683ce69c0018080044304bb6c80703e7e0403ec1566c400162d8e80000e07cb7c001c080075104803c8014080afd5000e6c805813a934003608019fd019608800e0802d1f0005e4802a02352800a00806c55001338803e049bdc03660809d9700b7d080c6083464002a093f8e300001080521d1e7c001e08174890026d08014c4e6e8003008035c3000d88803a080157f00648c8030031a3400840800757de068480260804e85000380801806fad0009c083305f0002c880460800071080007f090fe5003e028cd000640f2d78000c59dcf00062,
  0x80010d0738c0800e083502100005c805a081c53b0000b0800408061e1010878802a6e6a540014080018508d87480761fdb80008603932c004605e0f8000808001b100845880180822f9d0007b8806c080d1e3007010806c0816399000b688048020578004c05e9b0009c08001a50400f8804a47468c000c080503f005e9c807c080bbf900032480240800551002d3c8170080028746a80480842c8db4003c080292303e65c8396080134f0af7e082589781d0007c0817a1f0001088030082f1f1000618800c2a930000b40854fc1000048800c528180003c16c57800500809df100146880420bc9e40004055a040012398ad80006084e28f0000cc802a561af8006e25b3a400be0800a3903cf0080200810bbb0004408028080286105fe508044202718001c081816d000990805a0ef6c4000c08000ad080018d1caf35002c441d04006a0800d2b34ac888288080161b067de880c8,
  0x8001190242e8800803cec8011e0802b2700f9e48314089b71900002c80960943a8001c081f675000ff0801e080033b888c54803e03c74800107cfc980054080254b01407080080806e8900730080300808eb10001a0801e0806c650025f4802a01bc100022daba1c001208009fd01d74880ba08001b112981c80d4082124d0002e480647e5004000825b34c008208c1c8b000030802a080799100fc6c80722a3eb804040800ed10043f08006080167505240c802a0807243019190801e08003b903b68c800a08026ad00b7c080c8080164f0016d0807808006550139c080d0084bf6100006080fc03f40800fe08039a7003d84801c02118c00120800269058e30800e17d23c0024026d04003a0835b69000198803cc345000032080406d0004cc80ae9ecbc0000c1edfa80006080025f0303f48034080032ba950b482e2c77a90015ca897f8046e080042d4769c480061c83300048,
  0x8008210021cc809001ec3c00064c0e1800740678d0004209da4130000148040082f965000174801a08000c719629880120800059418e748024080072702a16c801e3d4e90001e0801e2f00089c80065c65e800400802a6d007608806c0800fd300d5f080500806179002ef080580ed120006ed360e4000c06afc40094080017b170f34800e3dc888003008a7ea300005882560218f400260d1030000c082f3630001188082039a44002c0800a9704ac84806c2291b401f20399e002620800aa90120848018080f26500174c8006211ce0003609e9dc00ce0801d7d0525f8809007e0e80118337c3800180376980042080ac4f0027848014080312d007b8c800408000fb08001a3016e25001a6a0ab00064081442500010880ae086e093000024807e0800f5b0196b080fe4ca90c000a0800bcf00ae008368080008b08001fd122871002208012d1050d54800e08002412b0a508034,
  0x802f81002b5080aa100cc4001e080035b080047f00d1810042100017501697c805807ec9c005408008f5005d9c81680815fa100212480020813b290002508012067d7400280805dfd0008c4801a0844e800160800a6309162c80022c8348002e081201d002784802c0b7c21d000004808e080334700a548806208057d3002d4c80ee081514f000438835001d6f8049808063b30002d88010078e88004802f778000c34e1b0004419ed18000c0800fb5062e108024080098f124e68800445090000867d8d9c009c0800373018104802209a1121000018805c508340006c08000e5055048800a072ad400365197680014aa6e40001c1d4e580048080078d1c420880427818540038081aef1000a9c802e3f5c280048089abc70000188066080344500776480f608000d301da6081922539bc0168080756b000e7c848614bfe000080824acf000770800601a0240040,
  0x82e6e50001f8803c8dfab000b01fd590002208012792e1d0c801409193c00580800d85005d84800c4d9394003001b24c00020800a491d9b18813c08006f7054a80800e0803995000b44803a080346d00087080440800b1101e9588052080df01001914808040e6d400460455b8002a08003e501b954802a080015d02b8f0805608023450014a48052080064920184080ae080e32900077480186e9db4000244165001020ca264001608004270043808050080078d001ea080a008009d90d70a081da81cfb400244af484000209f32000ac18b9e8005601f9b4003023616400b403c7f4003c027b5c002e081dd8b000600828e0800fa717ba94803e080153d11dc088012071edc0042080060707d6c0804e08046790006ac800c0801d5d00cf1480100802a730bdccc80a408006f7003a0480120805cdd00188080a0c332400020082762b0008008042b1b49402b6,
  0x2d4bc8004e0883daf00001c80820862e610000488042080e0b900078c801e3dee28003c0802cdb0100b08024080018d150f18805011fc38000a0801db70189fc801408005770697e48030babe840046080221b0048c08042088a4c007e10000473710408018080c8dd00021080260e85ec005a02597000660b863a1000004801c080fd7b000114801e080b5ff0043b082d20801c4f03976c802e08003050c34b0805043111001540807e6700061880da080022dad44fc81300871f230000e481a005aafc0064022b0c0180080c5a10078e480661541a000380800f25086650801e0800dd500123480044c1a0c000608362ff0001e0807822551000140800a1f00660880461ff37400200805123006634803c9e42a4004683b7e800f2080e755006df480d20800293005bd080c60983cc03900815b4000a1163d0004a080018d080044f02dd9500040831f2700015c80384c5a3c005e,
  0x8020e30e437c803a0800bf5026370800e08013190013fc805294f1700108080047f00d260804a4eb65c005208016d906f318801808069d30037f8803e14e22c00b4081511300238c80ee080014bc112c8806ec0d0f4007002b32c00020806887006bd8803c0dcd00004c15eec8000218df940022032ca00062661d44008808005cf05fc048144080025711ae3482960df8f8006c1b994000e80641d0034807ad60004e0801d7b00267c806e1beb48001608000a702568c804a08001c122aca880c008008a50277b8803c080009707a170803c07f9b8001c0800ed100198080146a9628000a0a0273f00000c800c0800199043044806c01cdac001408e20990000448006080093500aa208012580f1c001008000df080018505e32d00360801ab9060ab0800821142000ea1c0844006adcba68002608106450001e4843e0e05d0033a08026f5002f1c80aa,
  0x75a8a0003a100001f651444800c0802abb000c6c8032080015b018d30807008000ef167fd080060fef1c001e0823ff90000a881321b305400e60800c0b7c5958805a1a38340004080ff1d00039c806e08009717a2e808048554dd0007008098090003f082ea0800557216e2482a008022bd007544805a0805c1d01592880467dd3cc002c083e8bd000544807e08029f3005078800c080160707f6f0801c0800dd300e628800e08009c7015074804608000e50549f08042080141b00f1a480260800ce3034a6080ba08cb9400220898380072a2627c0020080922f000bfc80060804f850090888018080a03f0015c88040044dd8000c173c7000540baca803a208007eb002334816e073fc802a6a7dcfc01b049f2b4004a0801223051718803c0817c570000d0801e058e0400287f9ecc005608004cd017bd8805a262dfc008a08000c52bbad0805a08079cd000c74800408010910148448008,
  0x80025909de1482bc08026cb002de48026080038b422990804c08494a1000138802a08002810131dc80120422a00042079d1c015c03ab84013e130d58004e080078d05145c81280801e71004a84807236180800420488cc003a08020470cc720802a0801a35043d7c80f832dc7c0160080011b26736c8026080946d0007f080ca41838c001a08007e1007508801e035e1c00460803aa5003fc0800208005cf15a7ec800a08041800621d21bc0096080066503860882440804115000a508152081ac290000d48022d34c8800320290fc002a08000ad080071f029171003a099af7100000c800c1d64b4003608009c72d2dd8801a0248d4002e0802069000f7882a204a3cc034603ad58001e0e268c000608017632ae010803c034c680060893328001a08000f1080010d01afa5004602afa80020083f8dd000088801e0801a510cdd8c8010080ea4d002d84803208057a90099c8800c,
  0x80096b001a68810c080014b080019106c421003c05da68008c302cf000662e8cf40046080002b05f5c8805a6aca340018088360500009c80260811b63000868802a0c8914003a048d80000c0a63f8006808177d30009b8800c08013c300988080c62e418c007201ee30006a080006d0800071b3265d001e080189b001b00800e080708700037480a208137d5000ce081ea709ecc000608006fd021fc08066021bdc0134088987f0000dc83b80f786c002408236410000fc80140818d9d00163c8018080050300bbc4804e08552a10000a08040080184302b9e080180801d89018090800c080089b0057a88054080035500fb70801e22c65c007e080004308002510351d900200807c3101823880a00800313031ae8815201b56c002806ff54007a05a490004268aa040018080108700268c800c08059e900da748082080003d807600804408052450054e8800608025ab00857c800c02a8b4021c08007551bda8c8054,
  0x8003f1003cc080080806f11009a9080f008012bf0d4d108418080010d1ddc60803208529750000dc805e0e7c00005008006110050e080406f972000420330fc006e08001f3008f80805a08272fb0008e4800a273a68004e3787bc002608023f30023f080520369e4001e080083f08049080660ff204001202ca00003c08005e7005da881200be7580296084530b00005c8012080366d06ee888030a8ebb8000608095f900019480b208092cb001458801a080868700ecd4838e765b280146080833f001744803693d66000dc0809f7700b9e8801455d00000640805c4701b7f880723643140012069a50002c080790700dce88006080398b039f4480460d8cc000a40802e0100305880040a167000360801997063d5c8012080676f0010e0813831893000562ddb6400062d25d80006080821f001bbc80b815c3b4002c080175d082f8481f60800c770461b88500,
  0x18a07400f0080dfd500182480fe0a02e80006164554007208013eb21ede8800638d86c0012080729b0125d8803c6b3150039a080f8630016bc81a60800ceb80005080fa0fce6401e20a2a48000a4d3544001a1f0c70002a5124dc00120820a89000de880647415d0001851aec0006226fefc004c0802897001134800e080352d06da08800a080082305e05c8038080074b012acc8036080975100cf288010080ebed0001088024087262f000030802c05edc80006029ce4067627f6600084089508001e031efc004ab05538000ab22ef40060d1ea34000cb6bb5400320800cc700410880160804b2500057c8012b2600800624ac55400041be2a4006c14da2c00660fa7e801ee05d43c00900801a7d00d874800c08006a326773c80241c870c0084c04024001608082310003a880b4,
  0x85b9c00141b4f04001e080a21300163080700808b07004d108008080001d080001f971301001878d3f0000a01b3e4003808078ad003b24800a08020ab0ae76880022c8ebc021c1764a401de08071fb001a40838c0800185d46348807e080b951000ca480229ec9e8003608654ad00002480622320580040084521b0000488014080276d005330801808039bb01d9e0802a080055766f79c80460800053080044f03930101020808dd90003cc800c0aac94005408726d300017480080801ce1026d1c81d4080127120b354800a080247d018e708008080013700d1e0800403a7b8000208004eb08a434808a34964000341ac05800360800b570058a4805007dd44014e08041210033f0824c0800fef04b8e881b83c561800fca2ba10013c3d0998011a1000011080004f265b2500269053480004080076d0302708006080ca750035f4800c08005a70069b4803271aa48000408029c302b32080260800e4b0062448058,
  0x8003f1018abc801a0e08900028086019d0000608086080a1350067f4807e02d0f8000c04bc80004e08024af001f348042027da000c485bd0800de8c71bc015c08002dd00792c81f808062ad00035480322fb550008280e1f4000608001e70800449009601005008003f18020a080b81218f000960800679004c74801a436430002a0806217000b3c802a1d79f8003c083ba130002508036873fa4002acd46500028080002f080022d0538e10008080235302645080540374c8007803fab8003018d41800120c6b14b000004802408037f10042c480421b73580084072460002412b6d800060818199000224800a922e48002c0800a750602e08052080f35b00102c80800803ff101eb8c80d808037d500b854805a098138003a043ac4000823e9ac005a0808db5000320818008251a10002208030083d409000100817808030370625b080960815ad5000a448048,
  0x80098f87b2ac80522c5d8800140220c00024082b82f0009088006251204002859b7c4002604f8100012080443f02cbdc807217210800c60803c530046ac805201ca88008cc53a8000d6080028d0f4e3c81b82ce67c00a208005ab0069a08210080002908001eb057e01000c020be8002a08152f3000524804c080b2a9001f5c80d8080006b08001a5024a8d001a08005a70336f8800a6c5dcc0030bb0884007208008bd2d18c0803e02a68c001208044090391a08034077868003254eb7c000a080024b013a4080082e5d9000160711840054080023302979c8048aa2b840140b148ec0136080009529fd60802c08001d3080025f00a809004e05659c00c01cb404007816be5c021a0319f801740800329083be08006afadfc000808030fb002204800a0821125000090804201b30c013208002ab08002bd039af9012605001c00140687ec0058,
  0xaf635c000cade6bc0006080074b03be98804e3800003ba6dec801810c2cc00509cc1e400c601d3800094040368002a082aea500099c80481dd714000608001cd00acc88036080585b0009e480b42df62401340802d07000a3c80fc0827adb00029c809c08002ab00ab4c80280851d390000cc8048080366b00b25c81800814bc0018080467900351c80420800cc7013248803c06b190008c08019db007178801202fa2c0226081a1f1000498822e55a3340002314948006096669800240802983040d00807c08006c5007ed880480800aa90fc288802a0800a617fe9fc83301b6bac003e080c9790005c8801e0e450c003009a2ac0046162ae0003e39e48c00283a014c002a0888000150888d200050080013d01214080540801b230015e8801649e84c00180805c1d001ddc802a08014d5001d88800e08003c701475c80360801885003ce0802a,
  0x80fd97000bd88018085d01d000038807e080055d0a3f24803c5d3424001608058d3001c988020080b9ad000338804213363c01260469b8000c0802c3500160080460805b970050c4804e0801a7b000e5881920800bb700d4f4802c08003df0076c483e201a628000204b89c0010cc630c000e0810543000218803c0888325000020804e08038d706a7a4804208001611d084080c40b6f88000e262c54014201dbc8000e1051cc00040815065000114801a08056e7001ac0802e080095500657c80f87b5b04000a094da000c2081a8b700079c8102080044f0bdcb881da080644f00509c803a757cb0002608000e30800665010c0d002214c2200018080000b1478d080200800edb006310809a0c8a2400d808ecec007a080b3a500a4f880a8080033b1d00d8813e088c55d00003483de53f5300036080076107e2ec801208023e3002bc0801c224d4800140812f710041208018080174100d150800a,
  0x502f20006c0a0f9800da081d51b000154805e0b0418005a08083e90033e480060800265051e2880323041840298217aac045e08001af02685880281f39c8003e080353b001444805e08000bf08002e702a0c100206b558000180629b00028bc2e0000a80800059028710804808002690091e0808008001c900bc60804c7a6538003208043b5006afc805210000436619808066080134f21fb7c806e08000df080022d0e5b59006008046390037e8800c080024b0a870080467042d400262d8558001008085fd001638801e02b1640030080160f003c248038080c24d0007b4804608000e90c88b0802a080240b0017ac833656bb3004340804a6b0311f88268080123700cd68811c0806cc701894080061eb14c0010a7cf4c00029160d00030080097101a81080041f7028003050df1800320801ab901edb48070080003d08000c5240e35000608073bd006888802004e5f8004e02f6840012,
  0x81338100260c80343dcbcc00240807b5f002fc480a208000bf15522080140ccf880090080055104a8d8818c080035f026200812c147ff802020800af30028a4800e1b7708016c08012470e685082a80800259013a2080605e7a200010100003b087d808050080178d028ae0800a2e79dc0006080305907fbc0803008450e3000120802c743158005208024cd012024800e081cab7001cb8801ea159e4002e080263b000990801809fa80003c0f51d8002c0800d1308227080460753cc001a0800137010d90803c100001f07eb9880a65d91a406d412fc7c00482c695401a808004ff555f0c80fe0834a81000718800a3f414c000c0802795013c8c80382868c40052a76fb800208d1ec800220a13dc003208000c54efb80800a030f9c003e8d6170001808147410005c080100c8fa0002c17b1d800421314ec005a5cdd7000b8,
  0x235ec001100800c9d0033e0800408055270011e8804208001a504d454803208068ed005f508648080010108002c5010961008ec6fe94003cc3a794001808918d3000024800e0388400054080095f03fed8803c0800f2500152080640206b80014080f9cd00025080d80805671015b008024080094d5be2988132743434008208034550004b0801208000b34c1cf480240cbf04002665ab18001c081d5a9000d2080120d9014001408046d5004744802e0800dd501ab38803808035dd000c088028080156707dd48802a083c51d00015c8048139ca400a8080f1070000fc82c616f8f8014a0394dc015a266fd0020c0cd768003008019ed000b1880120826ac000408075b900165c80927cba58004c0a3f50007e08009ef2b7a3c800c081c87100018c80c805951c005206b898008a0800c770fcf84801a0800301143500802265f91c004e08000d3080029304272100c0173fa00026,
  0x80fdeb00015881ce080e915000ee480d00801ef704ea44802608002a500875080a0022650007807e1800090080016f080020904f321034273410c009233bb78002e080143b01af7c802c08016db000f5c803c0801aab11fac48006080065b359f80806408003b91943588072080904300ed2480260814f53002668803082b65801c60815e9f000d2c81d00206bc000608000bf4dbfd0803029dcd0000a0800a6705cba48030045dbc003e152aa0003a08005b3013a4c804426dcbc00360801583006de880600391b8002a080033d2862ac80760815da90000d880960b31e401e6080800300324083c01b6cc001080812c470002108108080001d0a1a6080500800b3f003400805a0a0814003a080397d01a29880083b32580010082a3bb0000d880260781b4002a167d280010857118001209444c0092cadea000420a238c007c0e6b44006e08251270000e88004,
  0x8022db0021bc8346080005308000c7193b61004e3c7a640020080a54300df84804808004eb120fbc8024492cf400700800edb009ccc803e0971b59000010800a08001f708003b3020ab500f2864bc8000683bbd400700800bcf1ce504802608002330141e08040080783d0002a08290091000002208010512ece3c80082deb1c003a0804b65000348818001ff0800bc080cf6d00094080ee1bb6c400440803c29007504803408087f7003714804408002a50197d480182a46fc002a080c763000188804608077e10027b48036081b0dd000270816432841800a619baa40258080130d06abe4808008023090014fc807e0801d3505bd30801208016970965d482f80a2ba4900000c800801a5cc000c080010f0e67a4801665875800120831ce70000548084dba8240050cb222c002e08028f70005a081040421a8009a080099b02d96c801225dac0003e15c574006a080153d003ed080500800047080032903bbf1000c,
  0x803bd701e87c8006541c9800360a1a8d700000c805c817e640012080003d16b820800a670ddc00020803b5f001bf8801e0805aa100071c80300804973004ec480ca08126f700016880bca354a0002801c530000e0803a03003064802e4722a8002002ba9800b808033670078a880560800de5040c54802a01be0802be08070c300022c820e2b3d10001e08002f914ff64802a0841800014081c8bb000a18802408005a7036430802801b9c0001e069774008c08000bf0bedb4801e664fd00028c37b600014080e131000278803418399000120c9084001e225d50001a0b39b4004cbe187400a40c112c0036080109d009fd080160800d2d00111c80140802f110150f4805e2930a000187efe7000a408000610e1428827c0a1570004008023c500f7b0800c0807a4b0024488042080179f23c10c80660806d2500097881820880a0b00004480cc,
  0x2d310c001c0900cc002a0800f6700c00081021cfc5c0006025d70007a080e81b004d6c800408006830b4d2c8054abff84001468497c00160e7e28002c933860001e0846f6700032c80460cb118006008007270029b8800240d6a403b8080056505834481025120a0003008000e5c37bc081ceb80f2c03960801d8003c08005931f3b0080180f66900038080473902dfa080b20800b15027d74800e080051b00f4a0803c080bfad00036880061532e400061190f00042080004704d1348034065244007e164a780050081adc1001c28802e01e024000e08000ef050150800a080042795034c803c08001b71896cc803216a1a00036080007f08001850532950048025f7c006412999c00260a13f3d00001080880800dc723c340818203edbc001801c024008e08301fd0000f0829401e07802760800ce501a1e481bc080bc41006dd48018,
  0x950bc0288080094909aa9c80de09a3219000020802a,
]

theorem S0 : RSFrame.seg 52999927000000 52999927997402 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410004114500514000114104400514510014410104104414000110514114014514514545554514515551515500555414554555555515555555550555554415514505014554514454455551415555555551555455555515551451555555555554555551555555515555555555551555555554555555455551555555555554515555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555551555555555555555555555555555555555555555555511555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999926991808 0x0 D0 7501 = true := by decide +kernel

theorem F : RSFrame.finOK 52999927000000 52999928000000 52999927997402 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410004114500514000114104400514510014410104104414000110514114014514514545554514515551515500555414554555555515555555550555554415514505014554514454455551415555555551555455555515551451555555555554555551555555515555555555551555555554555555455551555555555554515555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555551555555555555555555555555555555555555555555511555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999927 * 1000000 ≤ n → n < 52999928 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999927000000 52999926991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999927 <= b) (hhi : b < 52999928) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999927 52999928 RSData.cov b hb hlo hhi
