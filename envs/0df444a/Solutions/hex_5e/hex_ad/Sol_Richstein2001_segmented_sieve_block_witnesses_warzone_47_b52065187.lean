-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065187
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:16.821487+00:00
-- url     : https://prove2.me/submissions/cfba0156-f615-4416-90fe-12a2b5014a18

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065187. Every even n in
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
  0x28315800300800c5b001cc8802a08019db01146c808c5fa40c001c0c23f40006080223900dcf8803e6bea2c00760931f81000030801820fe2000f808004b1015d108040080047f010110801811c700000c08003a9847d5880140328c0003a0825b0100027c802c08001a3080024b012ff5002a0800517178a2080100802f81001680803653661c002c1314ac007c08000950197dc80060d3ea80126080be07000f5485d203c068022e910c1c00300800f075ba3fc808e08002f507f53080543464880014138fe000041c7f8800020a4efc00162f10a80008357988000c0295c0002806b8b0004408045e3012db880460802f4b00056480a86f807c002c08586e5000134802e262a58003e02038c0072065618001c080034701c74080120805f2701db14800e2c4280001c0800f4f06fe5880a80801d7b0fcaf8800c080067f011e209634,
  0x2b22d8002408000b31d67d0805a0a1521b000014800a05db88000c0801c4b00f270803250234c0034055a04004a08286030001708042080002b08001253581850054c1afec008205f9a0001a0822b4f0013f4806c08004a903b4648064082090b000b4c800c184c4400900877cf500006c80f011af3c005c08080d70024a4801e01e2800016080098900ca2c802a031200000e04e5cc000403caec002008006c500a28c807e0834897000820804e08047bf007c1c8004558dec003808051f5000cd4800c02478400180667b40010087a2eb0000b480320802bf300e24080400801039027b408006080068304ef0c8054196ddc003808bc7a3000014804e080285d023a8080e25868cc008008006652ba114844a219d2800161e1e6c004808011fb45f9b48266161620001057d380011c0bc7b800161594ec00320bc81800780802d61013bc88040,
  0x80bf5f00019880d208a594000826e5a4000c0800bc30015dc8010080009d0fd6ec80801a2a440022080006708002ef02abb900240807f630019e0804a120e3c001008002b300ce4c8006081db3d000420808c0805e0d000a18806408010a30066c080b4089e3800bc052ca001c00801f9d077e20814c0b7cb801180813d470000d882d803950801da082153f0000f480a808472310001c4800c030014006a0801f750046c880304c057800180802f27009528801a0802a1d015cec80100880cad0000248062094021f000010801cb29f08000c1a9b8000080850bc9000050800a08687050001a4800e080092b00bec080280d1730000608004491f4c1c804e0803bff007cc886bc08016130b80d0801208008232361bc805ea44db00054761238002a080c3d1000b7c801408000e908001911f6f1d001c01ce3c0020021e6c002a08089ef008800802e07235400900800b2d2182a480920450200024,
  0x29718020a5ba6ac003008003fb042aec8330215724002408002930f65c48054753e94003c080addb001b0c80a4043dfc00420806ae7001cd0806a4df3ac003808007bb003d0480162937c00002090bb3300001c803c08003cb005ac480060800853ca0238805a0801d75006b44800c084e5c000c0800e4b0086fc80040802593002694806e08011ab002a7080045cdd38001a0501440004032b1400241664ac002c01a0e4006002f4c4005a5c6488001808014bd002038802a19000c007e080049d036bc8806c0398c0003c08016090028b880601d9be8001e0819c450000a4802408004270088cc802a080059900ea5080240406d8009c0804c6100515080ba22324c007608004490063f0803c03df0806c24537f400ca0800101080011907ddc101d60801bd1006bbc80043d9bb400080809737000494800608474fd0000b080480801a7b04c7208004,
  0x97b40f00000c804406a75c009008001eb00ac3c801801fd440070080010f08003010123cd00c8080025f031a2480de0805a1100576880be0801c811762d48006080166f0179a080060800241080026b00ed9d001208002cf08004a300e311009205df7c000a17d2b8004a0804ffd008e9c8016ae13f8007208052130005c4801a264560011808002dd0669f0804a051d3c00f60ffdd002ac0815d730002c88004080be750003f0854e08008a50026d4801c12e43c0006080b8190007b080360800853008a548024261b1c004a08000c101f4f8802e031ee400266dbb80003c08013070081c880280408d8002a49149c003008019b50d1cc4804e02749800269c1b1c002a080a28b000c08801871a388005408000df080058f0297d1001e08001f7011104808208011a5006ab08036080031d3164f4801e9e5338008a16b804008c9cfa04005212e65800b60802b6d0007b4816c0804261009cb4819e,
  0x57c8c001e030478003417cf4000429da094012c08007db0c1fd480087c518400060800257077f78801e027f0400221a14f8002408000e34ab38080680800bc300a3d0805a0800af30a9ba4810016e924000e737060002a04d65c00340800599002b8c800808228c50006a4802208121d5001cb0801a62357c00360476f0007844d940000a080fdf3000204827608234610000c0837e08032e900059480060896580032080099b009e448006093215500002880700800ddb3f9a68803e165844001e36c8f000120800b6f0040cc80300369d4002a087103f000088800626e00c007c95b7f40012080037300447080500800eed000f5080122c08fc00421fd198011e08008150106bc805a0839923000078810e023f6400087dbc3c005e08310e10000908038b7b5a00114080092f00b6688108085f0150000388412210444000c,
  0x798b8006a084e60700035480c808081c700a1248046081d0f90003d8800608010c100188480120a7838005c01cee000ea081507f00131c80ea08005db08008dd002949015a080406700158483ce6b25280058baea780020080027701d078802a083fc2f000074805a08001070165b0800a0801ab918e01c8036022d1000420446f40072086b2b100010880240834b830000c0804a080007108000bf2edc5d002e08006df0044d080080800337079fc0802a24a36c00760800a211c2c0080f00800827003ba080a21cb84c0006080c773002c1080360801ecb0007ec801e47b18800142e100000ae081317100135480b80804fbb00126c80a8083c32900003c803c08001cf1d4d2c803c06abe40044080263b0de604800c082705f0000dc8004ca557c00381792c4000c4973ec007e020818002a080fa97004c5480940248dc05e2021c18005607e61c000a0800083ca2768802c080031d59f9f080c6,
  0x8904510000a8801e080015d025d1c806e5ffed0008e02c13c001e03b8f80002019ffc034808092d50025dc82bc4658f400200800f251312c480100814669000924804e08000b30800167068f71005408005656df6988102080321d0251ac80086fc1dc005e08020e30149e8804808007db00ae18801e0332640036080127300c900803e080074500fd84826a466e10007208051cb00032c801008001193e7e4c802008083e90079cc8022086b84f000108801a0380a4003c08007570103c4803c080aa3b0002e481300800425007dac811402baac00ea08080230041e881ac83d8b002a4024318001a08037a9008d748094080071f003fe4800208039dd007048800404e1e0006e14947c000a080f8ff004b30800603c90c002403a0d40216090e98900003080bcbdd8080030023bb800342687d0009e07e004012603fba8005adb6c4c00640800779001e5480da,
  0x8000a708001071badd1002044a1d000ba0800dc703beac802208053ab00e89880b408382d50001b0800e70fb6400280803c5305b92c803c0801f7b00f45c805a01f3980014240a3000063340e400422fabc001e4bce128021203ddd4009c0800d8700238c824c081671100052481961742280042a8ba9c003e024b48001e9a418c004c0b38a400b61375b8000a08010850018248050082eea1000064803a27045000180800fa30039c0801e083a99100057c801e09128b3000018805009047800284a88a800b403d53000a202954400140808b0900031c827005e48c02460801f0100cc38839c08072d90005e0807608025f702805c807a08030d700ee00801c96c2b800060800101b6dad4800604aaf0002c08001614a2ad880521ac37c00300ea84c000201dbf0001621b55c000c029bd400080800c7300c604806a,
  0x27723c0032524d98002407fca0005a081659500034c815a080077326b728845e030b0c002826112c001e080076d008cd0804208cad51000054800e08078250005b0801e22424c004e08004090179088022057e64003817695c0004080202d002f04801a08007c3009f3884140be660006a5c342400180800e8f01887c8018022b6c00aa080160f0028e8802a0800301db15dc8052059520000c03a78800420808a49000a8c806e0205a8012008020110017a8800493e2e0004ea2f9cc00080b23dc00be1076b800321f6ccc037c08009770095c4800c080bd8b002cf48020127cb40054578dbc00420800907003ad880ba0800eb101430c824403a41c0020c9dc4c011808001c100acec807408052bb001a14808e08020ab00cbe8802608060bf0002cc8010081d8a9000b1c800e080cea5000ce0800a037a34007a0800b7b183d788034,
  0x80c655004bf0847c5fb49800780804787000c2880520803263004164801e0807507000618801209888bb00000c800e080076140aaf8804c12bc10002c03b9d8007808012790028588078080065530db2880fc6d084000240811d310033688076080ea2f000414802a5b7688001208000c506ede48006035028001201afac000608001cd032268803608002dd08004cd0065ad007408000b379accc80ca0800313015630802a01bf0c003208008e10413a880d20800b11006e248064092303700002480a289cce800321ac26c02bc080204d05630480c619236001160800d2b0015f48064083bedf000294803c06237c003208062e90011308016080b54b007a34802a9c76500032c2c7740154d058ac028e080016100e8c880740801511030940803c0387380018080028108002a50157790066080cff7001784801eb78590003a0800dd50043a48014024a9c0004085774500005480ba090daeb0000188036,
  0x1b27c0032057218003a159ec4012208002090123e080de080293f00235c803a4fe1b0003e8a53d4000a0800aa90afb6080b47ea9080078205d880084028800001a06a84c0048ae2cec0016323f1000ae380b5c001a92a980003a080268f00e0dc81a4080bfd500015c83000a5fb4012e0be468000c08045f500caf0803a080031d01c11c80ec0801ad70016548024122aa4001e080281b014180801035e260006208192b500016c80040814f81000a44802604c5b800901b79a8005a41b094004e0ce198003a080010108003fb018c5500446a478c00a010920c000203e2d800720802d43022954803008c542500007c80127395100076711dec011a0800a6f09c27080680b0ec000d6080033700c09c80020bd470002846dac0005a0815c4100245480120801db700c6a880b008004070088d8813c,
  0x800f5312472c80e401f0f400fa0800aab03804080fc08009051bae788060581028006e0871ac003c0d996c00789594dc004c09b0ca900000c802608006fb0225e0803a080013301c32c800e080cc2b002290800a082fe5100006c803c084e2d500005480304e7944005a08086a50009908006080551b002004802a080060d003ed0803e03778c006a08002dd080067f008281002c3d8338016809ebfad00000880e402c470035a04cab4001808d91c900003480240910d8b00001c8010080003b3debac8060080008308003a102a8dd003c26a5340086080137b001d00801048c060006801a6f00058083baaf0000608048080036d004c5081aa01abbc00620339f8000620a7940040110ab400420818b65000738816208005510079ec80b40800fd90026f480ec080160701762c813008006d300411c825a01c75001920808c1700290c80121105a8001ea0a7940072aa29a80076,
  0xd22d4c009c0800cf7281914804e04faa800ac080006110e8708198668340014c103448001208364790000d480180803d7905327c807e0a51e1f00000880700800419014c58802c97dc600064080006107561880083542780058ca78f800180808d230026b88060b53a88002c08001cd00e93080a008000ef38b47080063e009400780800c5f0ce3c482a80836bc900008c84a8080020b013c448020080275300190481080800065080026906c3d5000a145950002c08afb6100008880460a347c000c080064d5ab274801e08000350e89f880182ae688001408006fd0029808018038cb0006408000470800287109f09006e02f48c000cb7f5bc006408002a101b4bc801879893c003249362800280800f4300628880b4055f80009803e03000580db2a0003608002ef017cf4800c080492b002a8480d20c99d8001aa6870401fc01ed2c00b40449040374,
  0x8001f701b318830e38e50400300802bbd08291c804c14c424019a0800fa1005c508048047720008e082575d00026480d2080b263001f2080aa0803d6f00abec803c097c24004c077d8400020804a890011a8804608020770006cc808c08022310044fc801802ccbc000a020f700008587440000a08006a143763481340800bdd80f534801e09bde80004080003d080023b052e0100301849e0000202761c004208000832764d8801620021400080800da30017fc80220943f80014a535500526041dcc002401d7b40036084c945000030801a080a4d1006814800c08006fb06523480521bb280003c08016150afc98803cd3917000666e135404821fb7c00010061320003609f0a2300000c802c08011a7001064801c4da594003256f540007001e36000a208013f30db174800e080009d0f2e00804085ff80006608003ad018c3c808c,
  0x99815d000020804c0827ad50002888098087aebb000118809a026154006c080032900e67c8272085deef0000e8800a0804429007bcc804a082bded0000808052080b76d00018c80862a47b0007c0902e05000018803804b448003408065a1015900813414d0680234080fa0d0035f080be0a838400ec279d4c001608007370026708068081666d001160800a1b126c005a0801e8f07b1988006080033713f3bc803224afb8008407bbe0010c0804ea1034f0881a4083ad830003c0815602832c0026470338001222651c004c0406ec038408002415eed4481c2af5c0000120815dfd0017c4800808000a30d271c800a761bc800bc0a27c000720804c2d0002ec80600800ae5017c0c801e08472f10003a080067a342c003a0801993002820802408020ff00a6f8801809ae71500001880389aa108009c08026650e9ec08006082192f00049c8018a6eafc001208001af02ee208154,
  0x801fd3045b20805808000fb029610802008038710027d0806408018b3039f18810a07d80c0018dbe8b4002e08000d3014d48c00205ad94001c08002f9079a0480e608008c34242808054081400b000f08803c057560040c0244c800440803c17011140818a086627b000054808a08002a53d7e08808408003df04053080c075c2d000060807c8100cbac800e08000bf080024b14bfd9000a434ab4000813f9dc010c15d074005a7045680002080059508f7ec802a027ee0000603be34001e08002090a0d98802208748c00360800373012bb88144356520002a0807489000dec800e0801aad000dd080609c281004c8023c60014208169fd0000b4801208088ed0005e88006020064004408003fb0a5ddc82a6a886a8000a0804e4002003224c001008103c300474c803608004c10073988014063850002aa2aaec002808001b7014874801ac59c48000c,
  0x948f91000038802208048470005c4803603b9280006080552b01919480029fca18002a08011ef42fb24808e08000b51555f8810201b38400bc01fb9400b80802af101230c8050073d44004c088c03500003c80a80800a7f008ab48086832d08026e09c865f00000c837a080051b0573b8801206d18400060865ec70001488034080aa4d0001e080120804087001494801808001eb01806c805608000bf089020800c02a788000a4911b4008408093e50004148056080092303cac08046082663f00032480d80806dc3005c4c80c2080101f015a008006080395b001b14803c0800de74f00cc807c0800251027a5c801e0637c8007808895db0000a88054080003d08000c1d28c71000c02f6b800fe089c3c008e0800c95048a8083b402d0a80002082f1cb0002bc800a0800191016800805a058fd401b608001510eaae080540539e8018e080119b034b3480580fa52400fe08002650471b0804215ee1c0006,
  0x40ef98033c08003290952a0816020fb20004a02d394002e100001f40eed080627fe434004c043614001805a1bc00480800529041c1c803208002f53fee9080900801a21001a30805808f760003c08058c7010d588062296f6c008e15d3980048080021d66dff880600800059080038b0d9a5901b2081de9f000394821608003e50083088220080083f4bce58801a080908b004c9c8042cf91f0005a0806e0300ba4c80040800397004134800c0808131001f2c808a0deb28006631ef0c0210080033708e7ac80021a5fb800763c1f7400200809f2300f3d4800408001a51b828c812217bfa0009c0800191048a588022080c03b0011c4801e08085ff003378801a08002ab1ecddc806c08c1ad500001c8090d62a3402d64211f00154081bd7b000198816a353e3c004e0840d63000178802e081201d00252c809e0faae0000a242934000c0800e6b04aab480aa0803c0d01f46080b4,
  0x800eb9001b448004295704001417224c00f66892a0009a8ff3640096080038f03ff00802c0800115033b68804805c378002a096fc4000a0ca9b0000208052b10104e4804c1782fc00a808004430339cc805c083dc4007202fe48001c08003d104305080e608003d700ecec80a0074cdc017a030930000208a41e300001c8012032b1800de0805a1f00074c802e03963000a2b186f403f0be746c00a407131400101eaa7c001a0800463036b308006420d4c000c08052a50007c480c60801ec70510408036360ee400220800dcd016ef08024029cb80042080037700830480320801e2b0a5820803008001bb5b9900804008001f7009780811065452001a8080178d003330803866ade000a80892f00030080512501e23080a203434c002808013450110c48012080e611000e88804a08acd7100005c804007067401a6,
  0x1779a40004080108706531c803c080275500b9ac806601be40005a080e4b500012c8032080c27700057880a8080a70f0038a8801803336800241835200036053eac00ee303f18007a0800335111a4c80b43c3b1401200a57e40106ab46b0003e02e60c008a2f2ae0013c08006530113e88110089c19f0000288346058a1c0018080001d08520c80203d06ac0010084a7d900003c800c2eb084008a362400002a0801933000f6c80440876aad0000dc805ac7c8b00076083e60b000174801e080095901864880660800859020d3c827e0801237062180801e021b5c002a2014d00108080afcf003920805e0801f0f0a7acc80420800355444de0801283616c001a088f57b000058803608000a3067bf480660882d0020e08001391610ac823008005d1c7919c82641dfbcc002e08008e12040f0800e080001f080022319ce5d0010080a26b0031d4803c2831640020,
  0x808a6d0002d080140430a8001208177dd001f64800c08014a100e59c808e080092b00b3d0806257c574000a1bc0d8003e05c2fc0034021fcc01860817d0d000108868c048cb0000a143fac00182ee9e400380814afb0009c4800c17cc2c0006080183524455880401d5cc800a80806737000bb880541ad2a0000e081c1b7000274801628ae3800b6080448f005584800a08108d9003d08811a2b1b5c00246f6e040008088f9c003608002f5d61ce0802a0806c1900fee4801e08108050020b0800a080528100318c8012034b1800b60817e8b000614803004f384002a4dc5a8002e0801d53006414806e0801bf70406008208080035b0134708354158ce804740800eb9006d2080600800bb717af60800c080217d0009d8800208111970036f4800c09c307f00001c8006a9dda000180800779008f30802408001a313cec8801c0801051004d10805008005930042d08042,
  0x80e7c50058788070080013d04b618802a04e7ec001ac0cc2000728d7edc001221950800363971bc003608034690005c080280800f0d01dc70800e08cc98500001c801c0809f950001a48014082b04001c080035f048f0c806608862af0000f0801403432800d2037ab400940801d0900093c8146450ef001e60803e05038a04833408003df24f0cc81740807f8d0048b480e60800eb70261e880240804f1901eac080044253e80044082c30b000af0800a08374b700047480120800a853c00d8808408002a5024db08030383190000e14fd04000c08007610045f48012080f0a3006a8881ae0810efb000e04805617f450000403bdd800264383ac0082080056500acf8800c04f1400192ce4f8404460823927000d3080226dc94400020817e390005a880220801c2b0064a4802a08039ef00f4b0801408005170053488054081fcd3001060809a080fb750002dc80aa5881b80124,
  0x195330001a08027a7003014800a1602180002080062f5a49ac800a08002d700f690808005693000060c09f4b000004813e08074a7006d28800608006850c1e8c803c23103400dc08003d700d68c80866861a000f00810489000bc0800a08016b52915ac800210c028002e0678cc002a08256bd0002b8800201c75c00b4177dcc0036445d2000420837bd300011c8006080085f2b43f080487ce880009601f444012a08000130800617101d0100e00802ec10056c0803c0800e354e4748821ab3e2cc00a8085b0a5000294802608196970000e8802408287150001308018645e80000c2bf13800283fc52800c608018490010bc805a083fe8001a02789c001e080092b02042880040482a000540800bcf00d848801e426b7c053401aed4021815c5fc001604c398005c080002f1b11008036052c7c007e08010032360a8807c172260008c,
  0x802b9700123481da0801cb7030580810842a79000360805b870002d480240805d7900154c80a68b76100036080002b08004c717673d0018780a2c002427d80c00680800593023ca4804208014e3002588802e27990c0054080d53500015c816401bbcc002e01b21000c0080127940e030815008000d3080017b0aad31004208057d30006248036d00b000066cbfebc007208008bd006b10800808c6c000460800139052074827e08002a5005fc882384ff7580066107dcc00180802ccb0035dc801e4dea100014c003e8000411a2a0003808077ad000e90809a1708ec002c08024050043fc80100aaf94004ac3be30002a0838d250001b480220815f4300058880020802f5702b46c801e08018b3002cd8801e08002ab6301b48070086df6d00002480f27211f80102080e377000d9c810c080df87006dec8324081af8d00032482d00805a67006f9c807e0f070800080803c89009ea8807c,
  0x800e9b002b9c80040801e2f00ec1c802037d23c004008041bd0021cc803caedc5c00145a697c01841a12f400260800985003c5081620a6d440120024c1c03be087e8f50000f0806c995e68002a0806e7700495c8002080b98d00052080e89911d00062582d4c000c0d9294001208034bb000a108028080224b0018c0800209a4b40004081ea0d0001148024080048b232e84805a697f6800da30c9ac00d066669c003e08340e1000068801601c8240074019ab4000408005e70114248158080085900239c814208001a5019578827801db58000c08187070003b080040810edd001c0880b0024088002208013eb01a40c806e080ea7d0041d8800c03ceb000040abf78005408617b30000c0807e02b614003c0aae2c00b408015832536ec802408000d31bb5d480fe044da0007208019a9005ecc814e08001af03f7e0803844263002be,
  0x954cc00140214f4000c0808eff005914801e175b5800220734f4003603ec2800444ef6b00018080003d080021d0f59210004081e923000498808c080049d0c4700805e080011b0dd15480020b9540000624476c003a08005b300354080b00472600012083eddf000224801003c714006e08146e900304080e80800b3f1585b080c8191ea0000c3421480076080004308009f50390e500660802665103590801e0803fe90160a4812c081594d000114808c03365c003a080753b00825084b008003a93e643080aa08079d500571c805e2a49800014225bf800900ef9f8000a1b5784000e080118d015ae8802821bd180060342d38000c080af9f000d2080260da0ec005a0349600186080081529b51480a017f004000631c6c8001a0800e950063ec801c0801b2f000edc80d2080b5010013f8802a08037df02a06c800808013370079dc801e080c6a90019888006,
  0x80010d080013909dd61004e08018d700332c80aeb88c98004207be44003408004fd005f4c8042054eb800066ef1fc0032082ef33000448802e08002ef108024800e0802a0104af50807c080543500dfc8800e080232f003cec8156330610028e3d7bb405b808043f900584c80ca08000950362d080623ef3fc004208008efb15e788004188ca0001208069bb00b3c4802a0800685006e5880060803b9b000e348038080109111a9c4804038a594002a084333f000168801208003ad5bc34480240e43e400180273b4001a480ae800580348d8002608020c50a936c8030100c6c001003a8e400140800aed02857c804c0800377004a4c8054081533b00050480420800047073aa080181232d0000e089ad41000074801608b6dbb00007880144ab3c0007205818c00401338cc0042084ab790000488150523b18006c0800d8b003120827c08002b384ec2881dc6475d003d6,
  0x8025970263488106080567500033c802408014b7013074808a08e08d900003081c808003710274e0801e0800e2704874480120e25c0002608016ed001784801c0cd824000208004550097b880164a328c003e779210001205d95c002408001d3023e1c80360805f35000778808a08009ad0377e48432080299b0160c081a41313a8022e4a5d2c003aa21ea800180800e09007cf880600800d1f0037c880543a12b0004208002ab0ccd44807207549800140f1780001c08004cf39f4c880321b06c4002e36fd98012608059e900f78c80325bc5b8000a01a9ac001a083fa99000170801e153734005e08001e7080024b00cb89001a02125c00460e0e38008c0800a8100754080ea87343c0232069eb8026077d538011e0997f3b00000c81c433c46c00ac037a94000608000955c766080747e0118003a080006504caac801eb5a8080014,
  0x299b800560800de70c01e481b015b7c4008a08016e1149c088366080edbb0006148034080052f003da48030080cf0700023480140804d1b000e6c802a08840eb00002882d402f2e00012c5e83c00ba0802903002bf8800eaaaefc002801a31c003c0800cf7004f8c802408007eb004b5480d8080092f0ba3e4802c6a9204002a08014e7003e80802a07d9a400460801f39167d60800c7ded88005404cda00140080e417000b6082021285ec00800803901000974816208004078de548801801c05800720801ca50842fc805808000ad0ccb6480780c35dc00204379cc000a12b610001e05d7ec0060080c5a1004f44819408004493498448172343368025408109990029608022242724007a26cff800401480f800420bff4c00260682e80052247a6400fe2d8948002e080205f0d6d0480242aff6c00120432f0002c,
  0x8001990e7f7880e60e5ffc00ba03a3a800044b15c000320802089003acc802e0832e09000180803606033c017002335c001c08081df00513c801ad8152800120cd18400160801d990111a8812608019cf000a2c81c40801a1700dd2c821a08002951ed650824607ab5c001e08000e304945880c2081e5b70001fc8064367164002408010e71e585c804abcb580009408370db0000d8802a080d1c3000114802c0800095143cfc800606fbe000d20fcc1c00186e09cc00160b85600014060f68001c08008bf0c0840800e01d5b4004e080006d022ad8804e08008f918fb6c815a080007f0849a8800608556eb00021c8008081ccdb0014e4804208311170002788010080055d2b1538802a08001c974f94c801a37eeb00040084abf900021081c20802821041a8480427930f80050177688005a6f938c00720804b250004f0802a4a5234004e08001014008408064,
  0x382f78000c080089f0019c0802208b41d900006c801ab68c180018158a68004605b2cc021804dcd40514749a84000e081ec310010d880040705900030080024b8c9f1080480800151012960801208004c700c3b4806208005e7006b38800c08001fd08b2e0800409a338001a0b1814001e04f8f8000a0802a6b0263f48012124830003608809a70000e4800208002410ec800805a08083d70001c480400800641012774805008266f300040c8028088ef6100009c800608062fb000510802c0aa9f8000a080035b00cd7480960801223006a38801408043c700d2b0809a4de74c0008080080506ba9481985b912404e4080047f03f174800c62a7ec00620bdb7800f0080fc610005c880ac0801c8b00b9408066080041b101064800e080183b00fc38800a080635f00087c8020080eac70026d48028080015b423984809008088190009cc803c30c63c0006139e30007808005fb1b2e20800c,
  0xc40d80046cf99cc01c4132cdc02ca0800d03002ed0842043b590004c05fe38003008006cd0a1ef8800208d6bc002a06bde0006002d2e000226c7d640080831bfc000408011a50d521c803808031b100062c80166440e8000617286c00020800665026098801c0a7730001808002f97c0d408026031664001c080098902a7a4803e0d9e4000523d830c00300802047000e4c81fe080002f3b7540802c080198108acf881840800aab090ea080ce43bf6400700ab7d404ce1d4e58001808003d1004788801a0800115080048102ed9d000c080514900a3dc802a0800fb30030288006080015b00f3348028080061f00bcac808c03b81c0004080320900f50480260800851006350805a6a759c00be0800097b18e808006080597500075c8032179a50003616df5400660808a230005a8804e08011692206cc801608030fd01fd708294033a080008,
  0x892b01000024804e0800029080002b203fa100e40800dfd6194e881fa0f52ac007c0807993000e7c844608f8a0007e03322c00046d1b5c001201e258003008024f50017888066082723f000294804802efd40002026fa80010080b14d0026e8801e080082903645c802608003293c09d0802a08cdc1300008c808a09c6eb30000088022562e3c00080802bfd00eca4805a08003355ed620802a87a1e40424084dfc300005480140a874c00520aa4a802547375d0010c0803661000888810a0820d470005cc80120a94000042080187f00d8ac803c080052f03c40c8024080075100a82c807e080059508b240803c86c018000c0cb77000100801625030c30807e025e3c00260800a7f0057e88046081be1b0004a48002080d2a3004be88028080251900f2888012783864003230d160002aced3dc002e08002690aff50808c066e1800640800655004fb0802a0ce4cc0032,
  0xd5f2400487270a4005443368c0056080092f00c3508004118d28004408007c3019240804e08000ad024f0480044888a4001839780c008c4fb59c002801a5bc00381375c4009008006471a0d94808e0800d870174a88066031c8c0008080538700e1dc80540800d5557005c800a4ee7c000140800cc72f19e88054080a4ed0002f0828202202404269d8560006008e2c91000020829430c3880010080143b064728805a080246b01116c80124137c0008c295f58002401a960008408212770000c8800462e230003033e7900006a19034001e5d7f68004a0811bdf0001b4801c089eb7300003c8036065c1000440570c8002e08013af023ae4801e06ba900020027970005e08003595e4cc48024080d51f000834800c08006c5002bbc80300803119012714801ec8cc88001401f310011848558000a2,
  0x80085d0020e881ca0ee1d4002e08091c100bd4880de080011b03609c809e3961300018080007113622080460e30ac00060803d33003858801808032c90602b8802608009d9c3eaec8094080263b00237c800c60aa7c04f4605f8c0010080008b0800301043345002cce30cc001e14edf0000c080049322cc4880340844fc30000908024080002b080002f05f539003c108990001808143cb001c80805041c56000ba080a2130015ac800a08011450056e880380e2048003c085b25f000110801c4a5cf80098062c4803c4081ac0b000480803608006850200dc80742a3274001008008e9022e54803208000e31185088018100c180066080258d002d648004080312701dc34806e08004c10873688078080013d011bd880180806c5f0002c8800c0255d000360201040046080c8e7007ed8806c0800035060e40800603b07c002419326c004e086610004457401802d425f3200036,
  0x1fea000018080042d0213708060080206510e050803a0800949001f7480421940e8003c080015d08001a31558e10018080011901deb080ae080fc7300048c808a0800097080010d584d010002020284001608024bb01aa3080320807d75000d24808a4cae180102d022bc023ea9d9e8020c507c400004236e68001437beb0001c080bf33000ac8803e082187d0000ac800a08000b502a1f8806c0800c252bfe30806c3acae800420805deb000264809e0800f95004c7880e8083c2fb0000a88050244b8800040805ba3003c6080020818f7300015480900482fc001c05c73c0042080001f080031333000140b40802b4b004a28824e08038c900187c80d60800f4f00207080062c1a2c006805320c002a08018b30e3660801808125000420244cc0088215994006c041b5c0002080d1ff000280801808021950829f0805808cc14500006080620ff1cc0172080382104486880e00b2a1800a0,
  0x8137a100345c80380804553045bb4803034ed3c006002090c00827e7c8002b223bee40006174990011a085aedb0001d4807e02d360038a06b124001a080a2a9000d48804608013491e48e481ac0806f0d00037c805e080010f00d5a881320804b4303426c80020803a2b002d50803c0803b81000c58800c08096e5003e00804e08000530791e4801231acc00036177b5c007e96317800460801cf3002e44802c68964400f088f03c012008039230153c480485a5cb4002a0801241012130800a6844d400ae080064700be80801a3f533c000a49cd5800960800ab500dac4805a19e40800f60804325001374810408011c50027ec83700812fb300012c808608002410800251048c59002809a3a1700001881d40ce880008c0805b49000a888048593de8007205bccc020a052ee0000ad92894002c368f0c009a08005110069c0801e08049630014348002,
  0x800c8346db4c8072081abc30001a080120347cc001c080003b05df0c80da080cc1d00245080d2cf9a4c00603f340c02b6080047f0b0e8083fe080092b0045c4801212d96000840801391001e28802808001eb08002090137b9000e31d41400121132e800060807c67002cd4800a08001513e6bc880602d1ae800060800503017cdc801e01ed200048082c09300015080600800d21006990808408009f51e0ac8c03e08023f9003be4806a08c9a1b0000188086649784004602a5a0004e080006d0df5fc803208004cf0030208012087164017808001c100870c80aa0809a1b0012b880f640f4fc037208005ad002908802a0802cb7015a848132117bf00120080636d0007f0800c13008800122194b40022080736100f21080069acd640006190098003c08055b700ca20800608000e30492b4805a080010f015720806209401c000489a96c001e03f8580008044ea8009a,
  0x8064930008f4801e064c680056080a41d00893c80660855f15000050800a08006b9c4cfd480123c382800660801a870a8f0c800e086bdef000170803a1997640048a073ac00382cd65c020a08000c708001c9011d99001e080130d10010c806a02ff28000c027060001208000fb1927a4801a034ad8009a0800ac116c08c8042c8c910002408001fd0eb578804808168bb000138809808064150007e88028202548004e08012af00312c80120811351000348800e081246900365c8036443ab000100800199047490801a07df140004ac7514002605bbb8042c08000d301b2b083d6100001f219054808469b5d4006808186590007648034131d0c0032107f200028080049342153080ae0801d21013d7c809c0800d011b4a7c802c080061f950c74801202c8c000642d14e8002a080d88f0001bc8050081d49100007c8028080215f0015fc800e08010730013e880040833acd0002108026,
  0x8015cd019bf080080800cc702ee4080421eec1400280801b55003f54804237f2480030080a80b00028880b6080582700ad3c807e0802dc70209e082ac080443f009db880060801e1302614c8012081e0290000b88070080055100949882160804d41000bc482d6080b2c7001fe0805457fb88009c088680001453a278007c91aca0002c0801d9907bcb88010084771300046880180801cf904cae8804a080aa810001b4802408003f126f3d480840809581007fe4800a6fb1c0001e1860b400860804a450045988036289cfc004608001670800223030781004808005db0269d081da0af944000e0801727002ba0801e20824c0036080bc230001a8801208000831ec5bc801e08006a300228880484c46c800b4080063d0072e0801e1fd31400340803b45050d24801a088136b0000288036080575f007d448054080100f51de4c8342b87a70037208293270007dc801008007f70b71ec802a08008a500aff8802a0435fc0030,
  0x23235c00141a8334003a081ac150000a88084196da0019e080138700a11c80660800139080019905e129028a0801619001d748016c19cc8001e0800fd908001c807a08006830026f88010427368000c06f39000740848e530003f8807c080023b0a413080e60876a9900004481a4c2c0d400ee03d4a0012c08013691d53f8803c0800a751b16b08026bb73d40048080276b00916480161ce2b8002402f340001a082d9eb000124801871fb64002a0803d1b006388801c03afb0003808128a50000e0800410405801140b65b0004a080dc3f005d9481da1ebd280060743e880790b09838001a080080f0091b4800a09c540000e21e72c0036044ca800165ccfc4002a106188000602fe8c003c082f15b000054802008000df08000e302be950076029f88002a03cdd4003c0459fc000c0800305080048b0178bd000c08059030055bc801e,
  0xf4ab4000408546d300008480480889bdf00003c801e07933800022b58740034023d9c002c09d7e400100817423000324800e0804087008468800438f10000301928a000cc09a99d50000188018080249b0a6ea8803605f22c012208019c7001118806c08000a30e5e7080de04c4fc021008003cb0048bc80360b5a7800d2042dfc0040126a8c003608049730125b8807804b3d801641006c0007c080206303cc488038080047f69d6b880ac0802b9701fe00800e08ac3d50000748090080033d04c21480160815841000528801804d658001e0800727004104807208006a301309880360803b71019c2c801e080085f0289e0804e080004307b44481b60806fcd002748800c080003508000b30f6181007208022a3001e54818219313802a60c64fc0018084e4af000034803c08020ab0498bc804208092d500272080b8080044500a950805a1d994c002609c31000cc0804c55007e98800a,
  0xd0d380005a08095cf0028fc80100800209101b4481da080abdd0036a8803e080033d034db4801e01c34000d00800607009a20810801c770018608007455e6f74800208000c702b880802217e7f4008c55936400a60a7ef800ce01cad400b80803ebd00e094801a080085f1f0a188012082c53100013c801e08187c30005d88006a06e4c00c60819637000ee084cc08003010157988018080522700e6e8805a08013ed00261c801408003e507af0c803a076428007ad7720c00d091dd9c00420801723000b70800e2dde8c0024080044300c58c802a9fb75800400804291000e58807208ce861000054806008019cf047a9c81dc04e28c0040080236b007c4480e01ed63c0016080010f08005b3018331000e08073810013cc8064021a140012137a7800ba0934bc0020081ab8b00008c8030800a64004c08012710e5f5c80080fcdcc024a041a18022a0ac0240174,
  0x800841243bec800a08001510800337013f0900749aea90002e0807ced0010a4804a0800c6d003ec0805e629f4c00360498d8000c0800bcb1180808042083c9cb0000b480120800ae5016d5880181ebcb8003e265e1400c60802eeb004a2080ac5480880102164fdc008a2df690003c08049e1007c388192080188f004bcc8558081cd410000b4809e0801ca30012288018049478002a0721ac001ccc8afc000808190c10000dc800a480558000c080082766baf08030209c700032a3df2c0004081fe5b00081c801a08014cb009fb0801807f28000540800dc700134880a2086c461000064802803f69c004a08007f700275080309c00b0001c0bc4a8003208001bb07ca9c8084082f453000a248024035e0c004c08041e701ead4800802fe2400dc0801c3300117c80b60804ab100207880822dc7140284122fa4007e08006f70059f08028d662c000e0,
  0x24a0c011408031910337b4808808010c1001f14807e07744800f208000d35792448084080648500c68c805e33b55000200801079004e708022b931b400aa0800cf1005e48809a1c476c004a080058fc0d07080c60803c6500044c817a194b1000de08003fd080047f00814d00160802aeb000f488024080031d08007c900504100fc0859591000078805a0800acf483d5c8078653f4c001808002c506830480cc04550400a433ffc4001608008bd009f7880420caf44001407513400d00ff0e401ce080002b1d880080441a7d8800460801dc50010d481402e6d0c01ec0801b5500786480541391bc003c06436400826f60900030080010f017fd080b60811d830005d483d20800aa905d500800a02a6b4002608006790024e08046080029504383c801e0800133080013707a329003e080138714a6bc803c0800f6b003f8c80280803b2d010e8480021f67f0002e579e64003608006fd008c58800e,
  0x4ad60006c0803a270008e8806c0801ff300e9d080722c6ea4006202f69801200830f230007b8801602ae7c01f20800259481518801e081950100123c820488bffc01b69b29f800aa178084000a0897fd5000060806e0800e1704f00c806c080404500a334803c080006708000c10893b500340806f7901de448038080892300da1480220815fe9000e5880263aa87c0090080dc85005a44804232ec18003a08000c508000fb0312850212080188f0124f0812c08000e91812e88016080050b01e6548014dbbf8c000a0800dc72fc1f0802a96840c007a08075890087b8800604d38c005e082bc75000300803678c27c01fa0706a0005a4453e404de175e3000360803ca7005e14802408008690346d48032399928001608016d300abb4800808008bd003c6481c00967bfd00000c81da0963de1000018804408007cd003b60803c884f78008208000e5080012501b8dd003c0800eed29e17c800208006df02f0c8801e,
  0x1b86c001c154e2400a208001a502c8b0813801d7c0013a0853965000074823e0800641004c5081680bc880002a08002e32bb32481ca127ee8007008031ff014268803808aaca500002880b208065ff01f5fc802c0800fef08950480460803941056a00802008010210e1ec08010024720004e26982c006e153ce8002a0800407072254801c25a844003e08009ef07b7a08072a7555c007e167240030a08008f500e364806627cea000620801945031d0c8016054510004a159e5400be08008218d6ba0813a08003fd08004eb0073f50322080682d005b6880120894b40054080828500975c801e1c3ce0004408002bdb575e8813e080061700264480240802b8d00086c801c0808563012d8c8042080d9ff00112880149b699000360800eef00139480127ae720003408001370135188080080143b0908a880c60800ffd014bb48054084f2c00280800d2d0afee480380980540112,
  0x8492e5000384800c08ab895000084802008039cd0009f4801ea866f8009002a9e800a00574f8001e043734001a080078d02b648802e080be7500576c8026080754d0005808024b614e800ba080a99300035c80120806e7500c32080a0084f600074080fa3f003178803006c6b800a608011ef00318c802a080edbb0065b8807203f60c0024027f24005c4733fc01ba11a7e003c82dbb1002bc08011a72187188020080010d3b3b7880880423d8001e0801da7002184803208026ad00c9b88066080c83f009044801e0815bb90001a08058d51830000e441d0c000427921c003e080029305f5f08058d3f92000180800059080025104dbb1005c02b91800100800a393022f880080b2168008208403cf00011480060802ce300f198806215b8940048083a3400780814a4700031c80900804b3b0015ac804607d8f8000202950400d24f4020011a,
  0x19746000742264f8001e50999c001808048cd000a9c808e32721000260f4b7c007808008cb05a92c816c08000b332c244802602fcb006ac2e0c6800b60800df300e7a480462eaf4000480805f65003270802610000293cd214803415c60c0032080029300f218800c05a6800018438430012c06ea98000a0806ee300063c808403c564000c080122b3d4cdc80020801f390313c0800401ae08000607f9d4004e08007135e25d0803e56bdd4001008211af0000b48050038c5c000a080065b014640802a031f14001408233c00602bbd0c00340801ddb0151bc800e0c7400005437fd38010608002930439a4800c0a1ab407280222d4006a75d410001208b794002a7d3688004408472a30001f08064026d78000e446044001c080003d09dcec80540800e21014b14803c098f040024,
  0x800b895badd4801001b2c400301aa81c000e080082702fc68803c08007cf0028708012129cec00460913200048245730010a400c94001817c0bc001c02628c003208000c5043df0800c12fb98000619ec5c00040803a87026c7c807e0804aef0122b88002080011b38a07c801808deec003a080136902982080625fc9540066080040700d5b08142080023308004eb01155d051c1a451c005680ffa8002a0801241000e9c825c117e94000eaae7c0002808000ad8a8af0803c080675100c258801e0802635026e5c801893d2540074093eb4000608000f1567758800408071ef00e0708054081ab9d0000a8802008416350003288022068ae400020805671009a60801c08000290b6568800e5dd564005ace5f2800100a9608003c08000b301f1408006404fc4006208221330000d080640800bb91c58588006085e0a90000e480060258300018,
  0x80062301ede0805037c1000028080017f0783f0800651690c00620800233007ba080520802e0d013e3c8044080d72100127c806008028f7001114801e10a578002e080a3870027e480607b2eec0032097c723000028804008000c70800251058669401e0800e35001f74800801eac402d008051e3005d648280034e9c03fe0802275005e70803a081718b001a34808c0803607001094801c0f3ad4003208653b30000c880220e6814001a0802ab90089308082042a2c0012066b280002091ba3f00001480040acf11700000c80560c6890007c081e977000378806e9ad6ec002805f454000e10663000060800a3d01df8c800a080881f0018f08042d7652c004a0d51a800062228ec0076080d2170029a0861e57e2bc019804af94003c053c04002a18cd6800081d9cd800120a5884003c08003f503460c80180807b4f00254c801e5176700096,
  0x2a7ac005808143e10002c480668623c8004eac175400080800ef90140b480940371dc0014080afd500025480700804445003174803208001c10a98f880040800059080006b02a961007206231c001e069fc0007a03131c006c0804fb7001f8480900996a401020216b001ba0802a4f02514c803808045110006dc804c0802f11000c54801a0833521000460803c0290180502038f940012bb008000364fabec000e0682a8005208167ad000294803202edb000460864bdd00003c80263b02d8007808023f3018e788034080229d026ac080200813f030029808088908190004a080340f03626c826808003c70046a4803e080462500ce908018044e60004c35ab88000c4473f0004808054b301002080305ad1400120080004908002391d448102e83cd8f00038084feaf000140800c01c028003461a34000140837d270000988028019e780054,
  0x804253009c948424897b1c0204028764004a447da800167576bc000608000c108000e90210c1000cae60a800020bbd0d900000480460810da7000858801a08001a53e473480b2078600010808001b79e0b5080b608187f70000ac8006082528000c081667b002920804235a5bc00c40ab352b00000c801e08002e70cbf58800805e04800240a0ac0001808007cd1d59908012080ebed00385480b8080444b00aecc80241ebcac0062184b50001008472d300039080740801d7101a8d88058080658f0072a88032083c6c002aa18880003a0822a0500014480420a330800c219054c07840800463009f3c8044080134900373c800a08700c30001e08008081b0b90002b08006080fd67000124800a0801bd10606f08008081ce7f001960800a081a88500126c805c1bdebc001c0803dc9022b6c807e27b52000840801af310d08880142a3230005e29cfdc000e0804adb002bb880ba,
  0x6b798003a0800f6b13a8bc8036083f28001e080a7ed00711c8012080022d080028d00a81900ba09174c002a084dd3d0002d080120805e9f014db480840941c4003e16d2b80024080be79005a408054080246b0058d8800a0800373006c6c8048100003d2148e4801a08003372173c0806412496800180800e1700dfc8803c080b6ef007890807ebdac2c00b4abb63400440800ed50a06b4800a040cb000020b41f4005808032cf00165c80420a12f8001a081089500436c820808006f1318e7c81700800335004c9481cc0803a5b003a1482120a93f93000008812c08335510008e0815602b73c000a08003353a03e0804e080a6f700617480023980000094871de8002408004c10545d0807808008f504ef6080080800259108190806a080027700a7ac801a19a828006008838800180807f3100b43880303d9d3800a608046a9010104805408009f70fd92c807e4c5d68002a080902500a08c814c,
  0x8130eb0013bc8006080041b167b3880b025cda8001208210b900091c801e08a5dc3000088801636135c00080800ce5001bdc809008061ff0034048010080061f0530c4800e021bc00142cd25dc03f808e04df00001480940dbc8400200333ec000a08098c3000690801e0dc9ec000e5e80e8002e08159110005dc80b40800af30014dc80f035b164010461a0bc0106080013902ff4080069135e4002c080238300809c8024054794000c0801d950776b4803405ccf400b60838e800d2081a2f300009481201ef224011403fd0c04e60c16f000100ab5100018c8ec80000858f250000408053990005e8803c08022ed09f2d0801808002e70525c08006baa05c000608072110019c88030080019103049880141f06a0006408047ed00dd88802c3a4c00001208105d900085c80be06f360005a11484c000c141e4c006e,
  0x2e5bc40222089640d000030800e7a5cfc004608021c1000d388066080e1d100012c800c0313d4007408001cd5ee634800c0808ad7002c7480648c7abc00083c8404002a08000b516235883480801a69021d188144080060d00268081a4853678001008008690115f88398082c2250004d88016080158318686480120800c111d5c6880480802113002c28801408a9979000020800a05ee3c009c041724001a08001393e58e08054081b4750002d880720830aaf000124800a035f400006313e2400180482ac006c1dbcbc000202c1f800160d1f7c00360800c83031a7080180803ea1002220802a08005cf3b3a54806e08055e7005cb0800408308ab000138803208029a700f4f4804608170650000d88038378b48000a08008bd025efc8012039630005a0806c650131f4809603d7d000240801615011478800c080035f2ec2f08036c2fbbc00121edec00060080009503378082ee,
  0x26627400240801867008d0c801a08020e70098988030132418001209bd2d300001480be080230b0072d881a40b757000de081dcb10013a4808c0803599004f34800c0808023000cd4803a080219501ed50800c08e90950000188014080047f0de2308036152a8c00420800757011ec0800601a7ac01420803577015ff0805c080a1ed001ef8805e0842b770001d4805002d77c01bc08417250000bc8240036d8400a011bbcc00180800f17002d0c80320800e71009c50842c0800dbd0342888034080268f00f5108006037cec003c0800aed1b6b048006080154304f20080300802b4b000ea0801408001cd01d698808e083388100077480243b840400540caf8c009e0fffb0004808033a10099e08022080102101119c80020fc8c80016080009704cecc801ebecb3000660800d3f00141c805408002692e295480cc0247bc01ce33b92800aa0832ef300022480464d6da8005601fb440094,
  0x8f57f10000248060080b40b0019d4810e0800017080005345bfe903bc0238f0006cd34d280064472650002008001c1099010813e080303701de3c809431518c01f4080098948f2ec802a0800b8d228910805a06cb1400160801c8b08bf5080320817a3500127c804608001b7080025f03d321007208e010b000024802416367400061d17f8003208156230000dc813e31bf580022080015b2755a4801a08001150f8290806a8594c4013e0801ec70015008060080085f005c4083fe03730c00643749ac000e08055f3005da08010080069d0918c0803c51493800260341a400de0800251b67c40807002ad2000d205ca24006604bab0001e080128f1290fc80384cd95c003020923c001e0420c80010854958010a08db6a7000064806c02980c017818eb2c0050081f8ef00007c81a817f2d400741c3bd4035227093000261092f40028,
  0x15003001fa03f04403220801565061b48804a77278c000432df3c004208003a9008e388024cce61000bc01d9a800d20800313080071f00734d006079e6140030036dac00120810f33000230809a08004bd007d0480749ce80c001c17d6fc005c08008231714ac801c2e194c00323f2e7800dc0d599000187dade000122e809c00180805d67010fbc827e08027e3000790803408059db00af68800e0800ec300934c80280803d4300843c803e080002b1168408022ae039c017c1377740208131acc00601ae8fc017c15b404004e080a4ef0003e080100816789002100801a04a1640040043b9c00680c8a2c000a080077351d69880680801c8d18f338806a7d3e2c005015505c000c080030196b234800a133ff800080394d8000c6f9eb0003a0406bc006e080006b08003d70963810004044388005a,
  0x48bdc0020080637d0015a4802a0815fd700062880280800e7d2d3198804808004cf004c98801a0805975004bdc800a28eab0000c080254f0ab6d8800608011d723b56c800208023ad0476a880180800d8d01860880b2080467f00428482960800745006a8882ac030bf002e60c086400020620e000ac080010d0187f8802c0804c9302761080180e98c0000a08001f30ccd8c808a08043af0073c8804a0800cbb01460c81680fe8c40012c1e110000c080808f000b3880100802c8008a686124000608001cf0514688030080b791001f38802a08002ef019c1480125ae1600012d68bac005029741c007608004fd095310800e256d9c0052080082306c15080060801525205fbc805a0800fa7179670803601d7840366028548018c08000e55ad7a0803e36edbc001e0279b80006b58a3c000c07718c00340809d9700063c8006086064d000030802a080006d035a848066,
  0x805f6300bcc8800630f224005e08019cf0019b0802a02a684008a1f6f98023c08007b500203082f8080083f00366080620803f8b0003ec807e08036370022a080121ddc140028080143301e0fc8038044d44000a08000a70cb658802a14c54400120845c8f0002108194080082302196880240fcd40002e08ee1b7000054801408256e7000814805e5a54000108080dae90040508026080011b080017b00cf1d00040803299022ecc80620eb9b800fa080079d00e67c801251f5400062080136d0039ac809a023aa800a8080017f2f410880260883dc000641c3600018082f6650004d0800408000e308003fd01b7f900d808004d501f63880e64befbc033681d300000408005510ddc8880320815bb1002edc802e080052f59602880540279f000bc467b880276080517100d85c800a080002908000a3212089000c08005e71029008012095a2ef00000c80b60800989018c50808808000590619e080e00800f07009220809a,
  0x800883005a108060b80c30001008019150165908008a18d200084047168001e09670400042038740002119270002a024e0c00160801f1b0081f0801a20fbac002a062678012a24741c0032083ef050000508090235a90003c0805fbd000548809c08013c30440c0800c08a5d330000b8800601e5a4000608006a30054508054085ad51000178810845d08800b20806ae7003804809e08256e1000428800602fac4009008001af49d2f4801e0803fe9009c7080cc0887c7f000068862408016cf03887080100800043080006b2e3dd100660873bb500009c801e0b41c8000c35b530004e08020b900159c801261d9100012086197300009c80327e3878007c01da30004249100400322cf04800460877c930000548018c995c40066080037100498080e4039528002603ec9c003609170000e404671800580804a810035e88008,
  0x90d7d000120800751074244805c080dbaf001f2480100800925014fdc80120d3e900018d5786000201c5820003a0a3cdbf00000c8104080043f15389c810c020ea40194080afa3007ab4801e088209f000038807c316470002c2a45c8012a1e576c01ca316510007c8aaf38006008000471e2298802a080003b71820c8050080037700dffc807008059570011c4809809217c0072373e100040244890002a0890e5d0000548038044aac005eb20a10004e0800b8da08aec84c2080040f072ab0805020000059232d0802a146f14005a080468102c738800a08003f500876c802409183c300002480141d944c00c0a4e37c00700802a2f001b2482f40800977002e8c800e0cf6a0002e0801f9103c6b480a2080323501fe00801408039e501443880b408146a5001c7080121a963c00240806989000844809c045484005208008336ed91880660a85da900000c8026,
  0x8bb27700003480060828bbb0000b880240800251030af0807208003010084a4807002790c00c268c9a800180800095080010d1451a900223aa8d4007a0853a00060082d94100046080463ba2040066034548049801d38802e8080a28900901882a06a8eb800500800259011b8880540800d13006800800a0a37e4100000c801408003f501eb84801813c71400100801f99045c248056376288000654cc5c00181289240012080164500b5d88006275bac0010080078d00561c80241ce1d4003c5b118400cc081424b000114800eaf9838004208f0a400120808ac7004c60802a3393f400425a52580004019bc000683abc10002a2e735400460800515005cd081a6267cf400ca50fb5000da08087170003dc82f408006d90022dc8022080055d00f090809e08002bd1a0234817e033fd8009206b5fc00d20a28b150000108010,
  0x8001a52132d88022080014b00bf94800c15048c00a20802f5700aae8809c0b7690000c2c5f380066080384b000444801e083d447000630836218044c00c011cac404e064a9440028d9332c0024dbeeec00240800427648a5c80321535d8002808032590813a880500801633047b58802208026cb01a3dc801442fae4005a0827f35000db8800a08000430e46548042080098f5fc1c08012083f3970002f4800e0800071080025905ef01006002d440002a047824009a0800af100b1788014793430002208001c11513a48020045b1400040af8b4002408000e512c744802a080640300d998803015196800ae0800e7100444c80864b30e000c0080132d007ee08076080240b00123c814a0800bfb006120820425360804fe081558900048c804e080017f01b3008026aee0ec002ada5ca0003c0800a3900f6b8801c080208900129080183a7e80003808383890001108036,
  0xb3559c002a08001c904ad008084578628001a088cd170000dc80280ce52c003608010b13a58e8801a3669ec012a080280d01bd808036080001d08004c10da58d001202085000a208026d501c92c809c08110c3000d7482c018a8ec000a0801615067860820469cee800f6082a5bd0001ec80060802969001c208126243bac004a020b0000244ee1c800ea21f1b4005e326f28002408021b308f9a080a2083fd4b00003c804808008db037944800807970c001801a92c003a080030523f56880320b422c0102458990007808006fd02a800806608092d70014fc801c0800e7500558c803c3301bc003640267800c20802267004f7c8156080031d7c58088070080052f07b978800805a84800b20804735000d44800c080164500d50c80620800dc921c6288054be65b00016228f9c006e08051350003c8801c08099f10049b0801e0801db314c58c804e080490d003c788068,
  0x2bddac0028049b54000c0803e0f002754803208310090000e8803a01dfdc00a8081e637000dd4801e08013670016f8806603761401b821728c017a080074500a208807008021b511599880240808a85000270801a0804a87000ac4801e0800655002420806a08009ad23661c806604008003fe0876c8b00007480280800841034854806031e264003ebfc9980016099234010261b4980002062c6c005a0816eaf0000b08006134534000a080001f08000b52c52910002080ce65000cac803a1bae18001e080052f013d9480300804c8d01a754805a08005ad0601388006081717700009c802c0cdbac008e0709680192423dec0134080a577000dfc833697e5900210080b8270009b0803606e1ec003010e2a4005208281c30000608018080149f000bd080140f3f68008808652210001088042080013708001a50c7f75009814900c001c080023b0099848020093fb7700001c801c,
  0x395d4004204bb00000419b948000c0800f950429608024059e9800aa0801b25001874801c080006702dbac8006635d0000e6080416502c78c800608008e9005e8880820800e594e5a84800c2b125c001e08067030065d080502bc4f000d2080025fb9e5f4807827e04400121fcef803d608037a901701c803c02d75c0024080030506beec81260805347000fc0834a02203c00100801c4f0029f4801e0c9bd000ae822474001408000a3080015105497d004e0801de10013308010081053d000150800208000fb3d697c803a031638000e0348ec00060800eb100431080062af514006c0801bf70c2dec801e532d90002e7ba1dc002a4a20e0007269dd1c006008016d304176c8230080f0cb00035c81600815a0f000d14818c08004b10ab7bc814c039db4001809c47c003c242164003c0800223984c0480304767ac0024080a5dd00488c8018,
  0x56307c000c080017b0571d4803e45d25000c0080977f000ef0802208001fd0d392c803608027c1082080801e65c94c0056086d9e500005880040885a3b000030801485688800280800337009e28801a54098c006a0803ad502a6f0804208004eb00542480020800061080013d04c55903401573f80260711158001608004d5004a1c807e08009fd0097e08072080325d0037a4800808033a101548480c4080561701fc7480680820bc90000d4802e0419e8004202e674015c594f3c007808083330001ec80240800409080042d00a0a500786da3640014080050b02cbcc802a246f58003c6c57a00090080097180b900804608076550005c4801408003ad0055c480120800685024a58802a04175c0060310984012452dae404ac07163c004829db8c004008865c00380800b2d01bb848076080d0990038e8804a080e4cd000df48012080069d064c30801801eb20001208003b912c59c803c,
  0x80747b00c124800a044df00012080555b004af480200801ca5000b248006080142f002120800a08013f300201c802011cb0c006408037a30040d480c00c26f400560a1c48012a0800eb70ee9d484f8080095504b99c801808016930ee08c80685b3f3c0006080025103b188804c08016e10028508032a170d400300e6144010808007eb00baac80a208002a1006358803008fc3800820402840012046050001808000df019020801a0822e73000c1c808a080eee10007b8800a0800f4d06f09c8072273de0007408005d5354488804c0800b150190e0807408055a90012988028080058100d1888054022140003c0801e4d01ad78805001ac08034802c618002e8f3e8c004ac70478001c080051717d6f0801a0800bfb07a54c80520a4da8003208001b7035d04805a493b80032808002b30b30d0806eb1670c01a4058c1c00060806fa3000d00800a08045bb00036c8054,
  0x26cd980012080189d07744480060800281080033702ae990006210034005a0800949a5fde8801c08001c111ca00800e0803103001bd4803408005270550bc805004642c0090084010b0001dc834e0804d4101a5a082b808008f90063108018210680004e3f9e24001c08006f7023a3c80184819a4006e0802dc50b3360826a03db34002408029650168c4800a084672f00045080200e7a9000040801e95015dc8805a16c4f400120816a89000210801408077710003f8802e080147100d7048060095036d00000c80360e18a0002a08006f10120848036080015b1127a0800608533dd00021c800c080035938568c8084080d49300018c8042051db0005c01cf88003c080032b007600804c095b81500001880480800053080021d3a4b99003210732c0084080253100b90c819ca062cc0144cfbd3c00c056214c033e8be250000c0805a2f02eb988010080428900238880600800043080044f091f39002c5a1be0007e,
  0x1f7fc00b808000f108007db010705032606e7f800160466bc001401da8c003c0be4cc002a080e243002ac8804220d79400483a864c0034089999100009c807e983af000140800bcf02f46881de1f9e54005a020b380018081908b0005b88012314a840048d49c1c01560838d2f00013880060800067080006d03b485002008024f5000914803c9e387c0046caf278001e0e30f4009665529000120877a050000b4803208000e5080044f020e190018021a7800d8082a45d00093880e810567804740800371cc39f080080800aed003700801208061090081648036a0e23000fc02a808002408001a3011ad0807c08006d302ba288018080013735fe98802a080262703bc7c80140d3874012a0280f8004841a8e8005c034270005a080049308004bd004c25000619c6100042080022d5c8004801e080e94b000170800a12ce3400120801d5d13d5988008,
  0xbb6e280042300964000a080003b0d140080780801b7300111080a408028490018f880c0062a280036c1340c000608039af07013080307c207000b2080264b07a9f4805a0800f6b03de78804e080a7c90018b4801e32fb80004208000a30800209019d050006080004f3ab510803c0800b2dbb0e1880440801eef01f550806a1c18140072080240500f4c8801808005b3021618802407eb40005a08005ab474bdc809c01e84c000608000e310c54881f408000491900a0806608012b30014d48394c1eec40084019c44012608190cf000558801a080018d117b14801e08b55a100002880460808c1d00210c804e08044db000600822a0800779070a14801c0800cb382eccc8014095b64000a08001a508003fd038ec900140800abd0712f0803c05ad4800540812b0003608069c1019aec800a080026b08007ed0065d1004a0f92d4001e6ea9a00012084f94005e080ea6d0033c0801208013d9072abc809e080982900032081fe,
  0x37468004808021e50c18e880181f77680054190310001e43988c001c47c8a4000296308800520400140042083c65f0002d0801e05553c00aa08003cb0a5280804808139190003b0810e019f9c00420803ff1000c708108083082d0001c081240800b1114b188822e0a6efc003808025d9002cb48082080043f0e3838800c6f4410003608001cd0120cc803208020a108a2c0805e080303700b6c4833e09e4c57000008804608099c70007ec803e1996000046080260b054114801e0ca4b8000e4f37a400240807f330029cc80400800a9700b0348062080e027000a108076087cae30000b48050080006d080029512d52d00461588f8002a080201b001e0c8074080521b02bab48016080619301d1f080c8032780006491d3b800200a9509900000880820800eb90239f4824e0801d230458d8820808011d7018f48821e34c6fc007c08006530027fc80200801ddb015784803a080017f080024b0107a100a4,
  0x800b15001d88836608039a70020948036ad9be00012080336b000a5c803e01ec4000243fab3800300808ad10012588024080136d000f7080244f7608001208179fb001094807e05190800880801147093378809e08016af025a148018080060d2b675c802a2d1618000409b790001a0292c401ae6721800344080f21b002828800c40ffa000103fb1c0003c08002ef08006790051a9004a080644300437c801e6f1108003c6179000012080033d008b24801608006bb0067508006080099b0e8c2c8078080064707f7ac81800479ac01980d956c003c080210d00dee480180802e390339fc81da5ef2a80072081772b0001d4802a08034010803d0808c0800c6d0035388030080a28300072880060801afb076f5480100800f4310e18c803806179c00220800b6f0b5908805408003fd00cab0801a080019901b35c80361662d000545d8278018428992001b208080cb00640c8012,
  0x43a850000c1f4ec800500804483019f18803023151800340804c57000ab080080f2c60000a06f93c00200801ea101c52c80060800dd30fc980804602514c00360800551113d18806208f6af7000014806c0807cf70072d481c62ac8a0002008054110006a08040080163d154ce0800e318e5c004e06a5680022696864005a034fb000260800a81be0ed4804eb8e3b800181e0878012a080448f01388480b6081d61d000698858c08006a1003900800e0801d99028204804808089fb00215c803c97c55c000a03bad8001e180000d4d9b44806e080760f000f50803a08016e100a4f4802a0800af100214880021f1f14001e0805615000868803c643630000a52c5cc00240801e89013a0480060800db7114fd8800808083d500168880e4080181d0be910813008016db056b50805659bdd400706d038c01f20583e0017a0fae6c012c08079f3000aa480de,
  0x6316800c808003d10442b880060bcfe7b000004800c13013c0022080025913e60080240802dc700c91880120801b25103d048090080ad5d0009fc80140924340046080729b0006c0802408e43cd000048810a08002f503202c804c0806553005eec803281323800160800301126e64801208005ab4ee058806c08024b511d0c0804a080061f01384c80c6130a600690bfcc00006c02112800607a6c3800300284c800280ceb68003c5b53c00006080183701a154807208001d308006b900db31003008000bf04119080362928b400540f414c0002036998000a023d84002c0800b9b00172c805a0a49c8006c0860e990001a0804608e68c0012080050b025cb080962af60c0018081d9450001ec804e01fcc800120812cf70004ec8098080240b00d23480100ab4d400361cb0a80024080022d04a4f0808610d8fc01363a3698006005a4680534,
  0x80630d001dd080721b97ec005c12221c003a0800755188700809223bd0c00c4591ec4006208006853366d0804c08031a900a7b8800608036530122dc803e0818049000350802a08001f300b17480120e7c08001e253ea4004ecd85200094080b43d0002b88072081db070001d4809e08005f3003f9880f40805e2d010650824e08023f30013ac8198036a7c006cad94a4035207cb7800326f7d2c000a0801e01000c30800804ad2000040800a610fed488098080243d001be880280804b8500871880300b03580024103530009602a14400d208ee24300006080500800083144980800c08010e71306788066086a72300002c8010080295d00057c80060c309000ae080051b08008150032c500fe427198012c080163900184082320807a9f0002f480a408407c500005c8406143268001808003970161b880020811cc500058480540800f950010dc8052080035bd55ef8803608ae3190000248012,
  0x820a190009ec805e08007cf0eff588068027878002e067dac0056080060d22d6c08046080004f080015d156e7d005a08000e303de00803c02b458001ebbb7140026045d000072100a440028080049d31cf148008083de290001f4800a08001d3069258801e0800d21009d44808a08001e700ec88800208006172b22e48048c35d2c004e01f838000a0803ff100210c80207406a4019c080f25f0007a482b85beb0404320800943007b7880360800e353bc9c48002080059f003818804808005ab21e0c88030080020b4cdf388004045ae000060800a75002634802008008330147f4806c0bde84004e137ce0016208007cf00827c8046864a5000300285f0002a080b9dd00018c801a0a24245000008804217dfc40030031c0c002408023c90d9d7480340800067080032b04bf3d000e0807e9100144880461a2be4009c03d0a400f008016af002f9486a821cdec0024080019101836c8036,
  0x80bcb70016a0805e6974dc00060f8da8003c081aef1000720807a01f4b401980800115627efc833008029e90019c480640800a39001a1c80240800347656e2c802c0291ec000408042e300081c805c0e05240028080017b3144e4804e7077d800661e4e0c000e6c37a00010082410f000780812c80dd3800843865e0001e0819d9b000a44801e08015650906a880060295ec000c0800e4b006edc8018063bac003076dd84009e1d562800722c534c00041171440078080310900147c8066080065b002df0800c080048101d0e8807e080a9eb00153c801a02c4580012080071f06e41c808a01abd00028021fc00062080ac6100029c80400800fd122ff2c802608001df03089080840aa8bb100000880dec7109c00ea080803f0030588588080011508d17881da080d577005ca4802e08001fd0800377007729005408004e10b8110800c08775d900016880120b244c0020,
  0x803f790071f4808c0806779002164813608001cd0800265070e010080b1a30000160826c3900042c80080a6324000c09b47c00ba086dc9d000068800c099ca0007c1a13a8002c08699fd000110804008017ff0bd7b080240f8bc80006061014008006cfc400b40a711c001c08022850013ec80860f119004b408008db004968801a7f679c01360800035080063d0942d900a8039e28000669543c001e06e010000e0801b9d003b2c8390080f7cf0026bc80643701c4001a080046914fde8803448861000200801223002f50802e30735c0020927e14003a03264000140839b590001b8805a06d54c000408004e10376ec801e080792b000f608012095f67f00000c80120800d4f0442c880260800095080017506360501120805a4d00199880e60813bdf002fd4804e080002f0e038080220800829091e3c803608008c3db61b0802a32a12c006c08006a1040404803e0802519000d4880e4,
  0x1af40005c080c9d9000c38800a06e97c002475b6ac00984eaad40022090d959000018802653f44c007e0f61100070100001388c2f0801209deab700000c800e0801a05061f70801c08084250025f8805a080943f000384807804a6dc001e179c88005401ff50000ed902440024080123101a534802e13623000a292964c00240827fc500009c80787a3a5400020ddf90004803c04000941a065800020800e951acef48084082a3bb000724802808003b345b40c803608007c304f35083c6080448300035484e80a841c00160285a8000c780ab00038afbf40001c0803607001ea8803e080396b01d0748082429ca8002a0b9bd4007a9d174000040caa88002c08cc600010080062b0123c0802c0804e19000338800c0805dd30023b0804c0801b2300115880320800653006ff48096021908002a08001991fccac8028,
  0x23efa800049535e000120801ad700099c8008072b5400100800b1500219c801808038990013a480020843ef50004d88028080205f0018d8802c0c023000940806d25004cf8800c16a370010e131b5c00560803067000b6880463226d4004a080166d00107880ee0809041004ee480da0800a75295ec8824c1227200090080b11f00034080a0164280004e0800053086de48048088573b000024802408002a104a03480180803fd30134dc837a08004552675a8810205ff3c000a0701700020087b4190000d080100804c33001d70800c080006d08000a35f0989019e08007cd76bc3c805007a1c400360b0990002a25a0e4001c080010d08001190fe99500540844ce900006c8014081da3b001a8480de08038e1062258801008003b9068bc880ae0800bcf013464801806906c0068486c94001c08059450088a480aa080160f0f9830807608023ef000e64812216b4c005a003ad8001380807d4500e5108028,
  0x80acf90025448014080031321ad2c803a293988023c0801bd7036b50849e087e73d00010c805208154010001508006035c6400680800b51015b2c80280803cdf02d4bc8024cd0f8c00300807091000b3480900808fb700858c80560800bfb01961080160801a050048e4801e58e558005c0801813001510800a0811a91000114803203c05800160ad88c000e10d7d0008808037070056a0800620664c00080246a40064c5c07c00b60fa2d001b008037df030c1081fc767a78005a0b5554003e080015d36f41881a20802c8100a5b482e407f10c00ae0805345003c20804cba4c08002608010f329348c8046863f700020080215900c67080040805e2700ff4880960752dc00780ab4b1f00000c801e08021b514c43080382b3720000c2c92d8000c0c5ed000580819a3f000180805c08000b3080013327722902d603cb2c007202d21802880b5a61d0000088060,
  0x7a5d40032080bb3d001f28804c8bf290001e080181d0d0df4801e08006ad007b48803c08001cf98d780804e02c514000c08127df000654803c0bf964004802a6240042080095f00ccc080ce019e1c003c36e26c004203af480034019d4000086d3f30003a540a5c0002081df5f0005c8805e0800a31c69174801402afac0058142f1400c608005270057a8803c025260004e080040724bb2c8066080002928d2c8810805e8180014080373f00c68082f466f788031808c788002e03ede4009c0800a9f004194806c081ed8100063c80120802923077808800859a818004c973530001801ce000066a9338c00020e61d0000608000290af7ec803c507694002a1e1f18000a08000ef013a4c80da0825f5100079081620b5d8400160269a00024080001d25c6c8c00c05ebc0002008000b5080015d024501002e,
  0x8032630025e88022080007f0cb1e4803c08004a902496c805c06e87c001c01bb4c000c7f8504009e0387580078383a98010c080006556c8e0815208006850e843c80f008207af00048480100d9bcc02ba0af5880058083bb9d000258803608009ad958f5c803808069d300bb6c8124190bfc000c080023b1eb19c801e080016701f6e08008627ef0002a08043e70003ec801002e554006e080113903c640807008000c50698a080a8071f700002381af400167ba9e000bc080106900645880be0ad0f400320801445003ad882a60261ec001c0800d2104fbfc802a43d730002602dc64000c08002e703005c801e04579000520826eab000ad4841c8dbd5c0090083bb310000a4814a0800e575c8100804c08036610157f88006da7834002a7eefb800d808005034509188024080445903da7080560809a7f00652c80280800827cc4674801496634c0040,
  0x8009890072e480b00801df506b2c4800c082e5670001248084080b8a50008448010080748d00477c801e08c28000d208080f50015cc806e12d90000280819e8b0000f08230689570003a239d8400422e23d8003c08000ad037860804e080083f004284859608001d323a218801072e62800380800503041e78801808ee3800160800281049b248096080044507ad00801808113ab001c50800e233c5c000609e32ad00000880400803e05000408803e08e33c00ae080edbb000dd08004080013d080055d010b19023008016971e8128803c0800ac101c63080480800b89972f2080660803835017af480e20fee500006581e2c005a1785f0006c0336d800600805c0b00031885cc080007108001cf1f15a1002a01d74400760801b91098fa0801e72fc9c00020312a0001008000c7052440802c080009508002c50cbc490028080b7290077b8809c080089b033ea080301d32800032080136900db94800c44c99c004e,
  0x805fa1000fc880a8080074501020882460f8494005a0864a5d00002880160535440012080227f04f308805a08015f708aa5c8012080e323000120805a086297500002480900822c6100006c80d2080007105af48802a17fcac00f60801c190133088012080028114a86480029db34000400834e9b0000c08008080c541000f7080843384c800060800c0b086434808e0800bb7004680805a096ca8100000c8014317d1c00660803e87000e0880d009088800060802b4b0039cc866e2fa91000100577b000200805ced00ad308048021e600006080774100328c801c4e22a40024080013906b574808c0803ae50438948060080089f00f44c813e0819559001a80812c0800445019858800408015b5009de080420360e4005c01bb5c002a6d41700058080006108000710f8161403c01a74800140811bfd0001408052081e60d001434801408037f700d86480be0828f81000228810208107990022ec800e0803b7b00068880be,
  0x80003d27318c802408003292ef02c80660ce448000c080008b6f13808014b248d8000608008ef10ef8c803a2851f8003619c704004209cc9e5000018813208292f90000848044080b0fb000704802a0806193014588857c0826cbd00089080dc18aa280002080224f01e35c806c257edc004c05856c006c0803a4b0005c48032058028001c0d2870001e0801f4b0a995c800208763550000708082047a9c008c10319c001c0806d3f01cfd48032b7f7780028080006703cd98801e03c8ac006e0820c4b00145080462a3c6c019802a8c40002080040f02e9f0802a020ce400300801ecb0ea86c80160800d211903b0812c0809af3000798802405fbb0009601aa9c01641a419401b40800fd3039e7c800c0e0e74001a03a258005a08232090001e48088081599700230480c602266800060801387001a64802079ce4402dc0802f6f09530c804e,
  0x1461e800280e1b88004a080095f00af1c801c102e94001208038c50347b8806e080006b080048107798d000c0831edd00008c8118080059900a26c80aa0b405002620801b2506363c82000806e95000ecc803010b4cc001e0668f00070316e3000320a1ecc006608005932f6320801008003557713c080320807d8d0001cc803616453000880800e95033ae080200777a0011e1cfe3c0278063434001c08015492966f48024135ec40006479898003008000c5012738801a080134934387c800a61b240003c09db42f000018802406630000140800f470129f8801608000c1080085d01964502060800f4f001ae0800ad06d9400120811bf1000228805613af2c01c82d6d2402bc080e0f9005ba480a444bc8400121acd38000c08018070033d08040091cb15000030802402761800084d7a48002a08040df00067480b40803ff100113c814437a0bc01b4,
  0x80013908003b900cb7101a414b9c801440800029080003d58014100a4056908006a998ba4004a0f071000a00803653019a1080380800b030016a0809c0800c410acb9880b408000c508000e533914102d40801537006738804e080298f01cf44808c5a0904000a0250b000080800e8f003ac0803a0800e5708160c80205b2e6c01b008060ad00047c800c0c074f700000480f424cc84000e0b8730003a01fd4c004a0801369001d6881f80800d21005d28804008000e30307f88006080023905de34801817637c000c24855c00ea080e1ef000150801e080097110fd64802c081fb5f0015dc8064080015b04487480124e903000c60807877001df48024080430f01cbfc80b0411c34006c08010a322f964800408009fd00c5dc801e281820000c0804d0f00a9f88092448f5400040800f0720ef1484e008007d3371574802408000bf195f54802a0803fdd039300808408018e51ffe188014080d4e3000250801e0cad21d0000048006,
  0x5989d40036080021da1f7f0800c02eab8004e083a1cf00027c80488f774400500800d5500a244800c0536b401e6081996300045880d208001cf214d5c833008027d109952c81aa03787000280ac080005a65bd64006636e1000012080062b14580c8018c6f5dc001e074f70000e0216d40004067bcc0012498108003e01e7dc00162e4b80001203542400600442d4000618333000060d9fbc006c083693d0000e480ae5d6930003001e690001e020274005a08038e1011d00801e0801a351941b48014080ee0f000adc80160805eaf0011108012864d2c003e080020b080039700b0f1000a0951a8300000c805a2c0b380008080402b00426880ca0821b0f00009c802403c9cc006e169e40002208000a70bdd8c8042035f280054080a379000450806c0701e8008c4015a0001c08000e9080033b017da9000c,
  0x60abd000fc080c55f00198884560be1daf000004828808025b100116c81560a500750000108028673ec000a82e0770001804e3c0004e080010727e8d4800c31c6ec000e0846d710001708022080011b07f86c805a09b987b0000188020086d880030860368004c080dc61003cc08032080e7dd0053a480280207e4000c0801b47041d8480a857a71c000c080078b00920480500f17d400300817beb00061c80a608001afb766c0804407de18003a08005a716c86c800208003adb97dc080640819a270010c8803e080d2f100057480428b0268010607359c05b408023b100642481960800287009af8805a100011b03ebec8060598e24004a084f58500007080de19369c00043313bc003208008db002d38805408039b3004a00803c080391d025e98800403ac8000067c3c5c00200802195000a64802a0800ef925e6e0800607cdec00460801e01001218800608008ef24663c80f0,
  0x3050400120805bb10036d8802a07578c000c0a005c001e080017b08001c903360100121e55a400b00808baf00021480060824b33000e9080040800833317aa8802c2a92b0008e0800959001d34801808075070019a4805c09b5bd300001482e201c49800102364180090080623b000d08800607967400380f871400480800053080016f107dc5002e0801ee30173a08042576294000e080082708ab00800a6dc74c002cce4434003c080914f0020fc80280798cc028a359ae802bc08021dd03bdc080503bcf6000600800fd9224920802a023b7c000408004bd003aec8072043f20006008fcdf300006080420291e4004408002a1073324802a0803847014780800c0804bf1023548801eafba3c00ac080a5770002dc80124c2f300014080046908004eb005069003a080023b37b93c813a08001cf024160800608138430001cc8012080152b056210802808005d57dfd60803c08003ad0176e8805c,
  0x800aed03258483d602c2500014081994500035880063e0c2400280800aa9028a64800c902fc40198083e37100003c80540fdadc003c080098f0944f480120390c0006c08000e900f9d88032c80d3400120a86a00022080046300435c800208006b91454788022022b9c00568e86e8004e08018ad09a78c837c6425dc01280d6fc4002aae1e50003a08002dd03c30c804407b1dc0190081352f001c2c82e406d6cc00061c4780001e5e28a4004008006f701ef0c8020c58eec001e0801a0501a6a88028882318001801c39800246169800026b310c400040801085026e748060080224f03387c802c0800b1b00ef6c80580802b970113dc80b6085c1cb0000e8804c10e42001b804e59001241bc6780026080130d000f1c807e080009dc58d608040214560030801e4d0031e819134004c0800af10813cc8018,
  0x9a628100000c807808002b300e01c80f00611f400e40818013001eb4801208007eb07fe7880740800c61256b80800a3621cc0038080577d0046dc801eacf1c000a808051a102e9d08006080716300fc7c803008005951c7af4802e4b38580020107e580030040eb800703070c80054a6ea80003208020ff053fb4809449e444004808a3c5b000054818c8bc4dc040e080146b035af0800e02fdc400781d015c000a77b47000240803a1f01d4d8805008059bd001148805e0aa68d700000c8008080762d00206c801e080143b077ce0804008019b1013da0802c08006d30a7db880a214e4d4004e0801f6700b9388006057b1400580800251008d6c8038081e38f0009f4805aaf71280004581b8000122dacbc00020375680034037fb000c2049db4010e0448d001da15f074021a080143311398880326a1224001e0804679003c288066,
  0x800923001bd8802a08149b700012c8012260eb000060803c43001314800608004450042188012082cc4100096c801806a59c0038080984100029c80780f2fd4002e01da48004e0800727464e2c805a080014b037c688006080081500f114800c7673ac003c05d96c015c0b8e6c04168eab78030a151af400123f53400026081fc4f0003ec80363c0f68004e082aa150001f4802a0816a95000308801626835c00b4080102500b19c8030080013d08001a31b3fe50048080ae05000324809c0800d4f0032dc8014b017c400347597a4004e061170003c08000ad121c6880183c3c48000e080033d2b35ac802229f8080012080df550007bc806e089d28001e0820dd10005b4800a089f58005c176f200024080429d000f988034080009509de90c012080969d0003248098080139300323c81a4696914011a082714f0003a083b808003290234f0802608664e70000c480a0,
  0x86e0a70001c4804e080059300c928803008029a1000f28807001cd28014a08004a347367c802608320ad0001188030080075100e2e88024080258d003e9080460802fb300116480440801ca500408482502ee45c0140080139d00afc48184c76ac400260805e730004d8804608002511473b4806e08032e90032008040080684b001980803207b4540036081057f000ad0800c08039010052a8800c0800029334880803002d6e00022080494500114c8074080ae5900a94c8028179a6c00a808031f705868c802a0800035080014b096f01013a085337b0001ac800a1ecd98003808784800d20b61d4019e08005cb18357880580800049080010d41bae9001208005ab0751d4807a080010f08009a900e0e10480200fe0000a080d7bd005ae480900805abb0015e48060096112b00000c803808243b300024481da0800025080002f29bbf9405a08214510002fc800a084d897000180800e3e481400100834ca900009c801e0802eeb000b88801204683c003e0800eed01f7d88040,
  0x80292100113880540800287158f30806008020630050b080640458b801040485000190080bdbb001ce0802c0672580372155d8c035204b600003801c3900076080062f00e3348054086b57300011480267a2f10001808023f9005480806a0800ab501d754804808568310000cc8008043d8c001808b154000608002cf08ea30807c07d8c80006080013701b8dc800803b50c000a080059fd4ca788050080612d0014d880040d2c00005a080d1d70015b4804e01bf30000e26969c0058080030508003e5008c1d00742bc8c400ca271ed80210023dd805e2081799f00024c80d80816efd0021fc804a080024b00c34080180a5ada30000108040080008b6846f0803c080078b0022f8801a080072750b37c80160815dfd0029b8807a080719501541c8006080511701e968802a1f591400520ca8c000082460d0000c0a70980060080002517d058800619e64c003c,
  0x946224002a08064a30002d080021267ac00100804b6d00258c803c0d434c003e1e0988005405065000d00edf90000c0801993006408840e0a02fc02dc080894500e4cc80260810e4d0006c8800a08655c0026080096b006d8880120800c5f0e9af480180f28cc000c35925400640801f1b00ad4c8050cc790c001e080060d7c0c88808a080042daa96e4800a0b2da0001e080b98d0021248020080675b0036f4800a0800f67045f9080441903880048080083f053a88820213cc440032031090007e0802047005f5480460802e7f02275881142800003080006771f8e102e4080671901f1f88022b1920400ce0bbc88000c70fa6000520ea48c002c080708d00ae148046080115f3ac698800c080025f016080802a04be9401380e22e40006069e10002008df3c1000010800602596c000a0800dc7009b10803e080045d4ff6b480180365a40036,
  0x801159000fb48020243914019049fa0400ce08015431e55d882f2d968b4001e086ab650000a8802a12b10c0074080411501695480360851aab0001f080460800cbb02bfa480080ca6cc0030031bdc0018024fac006408043ed00078c801a0c45b80036080aced00019c8004088569d0000fc809608004a90037088006080040f0037bc80360801ba70c0090837e06fd8c002a0802d430208208036af7dfc00060800277080042501db09001a03bd9400041364040014481b2c00040cee74002093699400460b13f0002617b51c000607b4180046080183500ce4c812008001a301559482fa05ab580074082a0b90009b08030843dd0000c0815aeb000118804808017ff116d08815c08000ad080030501c931003c0800191018088808a08133bd00336480ea90c490006001fc10014408003e501602881a208038cf06345c800e59d928000a040aac0018,
  0x8021a1017a4c8010abd1dc000208047e10013a8802408002830077e08022033c9c003e0cf9a0008a1ea70c0016080018508002c501c5610006cb9634000e0466780010083f55d00016880020800b9900e8dc806c080156b0126ec8022087c2610000d8803620d78c001a0dbf5800a602ae7c0020062efc002e031e3002b401a06800c601d30c064c0800095080013d0635c5000e0bee68003a028b3c005608034bb01e5988036210d64000c1dc8dc000406cef4002408002b32272a4805a081770d001920801e61c92c00060b7d68001408004e10b94b0802209deb4300000c8006080076d023820800c080065b8717b880060803f67000dec80060a17f000aa084a0b30001348006080157f000cd0803408a5fb300004880780a9ab8004e076854000e08001a502da408078080170900a850803002ad1000d208004a901522480a80803cd10555148064,
  0xc877b0000e0800265020dec800407c494000606b340001815ea9000360800959002a24801208001bb12a980804806ba9000020802c23007bf480780800e9500236c8040080074505cc0480a208001eb0cf5588044080c8a1007390807808013f9006340801612a49402120800b8d1a4cd081ce08005b3085ce483663e6b78003a080008b203244802a239940001208002c50071ac80184106340056173a40000a08000fb3a11b4801802b02c002408c7d8900003c801809afa40006080236b001c9880fc0808e79004f808006080890b003834802a08001af33216080200919a0001208013f30b91a4807c5c2104000e2310880006080632f000254803a6180a801403a8958003c0800185080051700f1110028080016108003010241e1002435dca800b008004fd0d40988324113bd00190080143b1821f08218080052901d020801c080b23f007d888078083175f0004c882460328a40050,
  0x8018c70a1da48072070970001808001750800347017d81003c08032d100bc08800a08057a9000444802603a228004808323530004e8801c27f7e00048080061f09a4d08012075a440050663ab400725f06c8001e03a25c009a082e0ed00031880ae04d6dc0138080002f1a718c8306130860001e0735840104023c5c00ae0800dc74fc6c082640802fab021578816c080089f006d20802c9adb28000c0b9770002808000df384de08038080002b1000059148cf1003004723000220800a630027cc80120c46f8003208008f9003c8c803c0688e400521eb7180020525a4800420800185baac34803a0828ae7000e708138cd3200016a0805cbf000c2c82041163e400220fdda000842512f800900b9748005c9c2c000264025a78020a0801697058a2c8088080060715edfc804e0818e710000a880181545d8005c01da700010,
  0x7277c000a0804165017ac0802c5a0658001e094836700001c800a08012c1004698802414dcf0001408000490ac46880cc0801aff000d1080fa55e4ec001206c348005c08000e5092e408082098bb4300000c80262e0030006c02861800040242d0001401d5e80510072e9801c00a9ae8003e0806c67000bcc8004020acc003c0f9b94011c43142c001608002a500afc8800c084c38b00003080561f7e34005248c600003208059b300256c800a0372a80014032d20000c6f3ab8001008052610078a880c8080b807000c28807008024f5001e7880141452d00058849c6000901a7e4000242c62980050091a3c100003880522fd294000808009a90106cc802a08009350023f080544306a805da0800f5919b51c802a0a94a001fe080114707a4fc806014634c00080c2854004210ebb0001e,
  0x800fb30befec80020809b9f007c48800a102fb400447b595400b2080037707e018800208031a9000a9480640800329080052700969d00060808ce9000720809008005e70a968082d2082650f0000a484f6080007102e050802c4df888001037eaf800500805aa10013e8803a080015100d3ec8012080078d04434080500801387009a6080660804df90029d480061856f80022080149904017c801413c2bc001e08032cb013ee0821a08000950b5fa480020804c2d00e0488006aa629c000608022f70215f080400964c650000308072080020b582b648044080438d005d5c807810fd24005e080146b0eac488018099671d0000188020022768004608006bb030264802a080275501bdf880560800dff00340480b808458ff0000cc820608008ad489f4080be102b4c0354425e5c006201db280036199a3c003c538db4001e08026c3027148802808039ef0019988012224844001e0800599036d9880ce27fe9c000c,
  0x8007f702bce4801eb9730800061da96400721b90e8001c27eca000a808000b3029a3080020809271008da48096080074f195fa0800a15354c005479a154003011c1e4002008006d3002aec803608010af0036088082754fd4024e0800ae700d2b883a20bc65c001608012b92f6b3880c808004273f801880e802da380174168fc0001a0800455d620f4806c378d2400160551b80084080036d00678080081058b000646ea618000c08031c3001650807a082c6b7000074800408027c50017f4802c3ddd5c004e08109030047e080160801b6b056c7c8026080642b0014c8805808010a5001578832a0803263004b0c818808d87400be0800fa10155b8807808013eb000e888080080127102723880420809d9f000e5c80720a00c0001e080115f000cc481cc084081300057c806e01f19000de18e6ec0022190c5000080807cf70065808012084e2c0070,
  0xd70370003608003c708004070062dd004a080033d0798d0802a8941e400780801c2703cdfc801c15063c001e18f048001a4bf68c0090080032b0048048318080007f0e0e34c58e01ab180096080035f08004270128fd001015b3f4000c0803055009eac804a4aab8000600800773011bc0803601e184000a08001b703a740807e0804ccd0078b4803c0a9c2c00660810b55000600806608065e3000aa4800808012df05e51c802808001071516bc801208002e701a310800c059958005a2280540006080016f255ac88024081028f001cb0805a0805ea500b73c803208cbce300005880ee080043f030ce48228927954001e08138b3000db08008019c000060080041b627ec0802409d3dc1000008804e081b90d00010c80be06672001141d851802ee779fc4007408018d900223c80ea08013f30039e080480893f4d000050801255a59c00040407ac003c2c1a5c000814602c000c,
  0x80217d03c72c8024061f74000208017c9000cd0800408612050000488012080941300600c804e62c4d8000c080016100e4f08020093cf150000108042057f9400125caef80022080060d01500c809c894924009601cbc0005c153a88008e4f34c400320812e050038a88034080001f080006b0c9de10018085d923000270800c4b1e7800800810b5f000518802a0800a8500c814800a080041b008f70804a083fbc30000748054080024100997c807008016a9001fa4808410c554004402f314024c0c563c04b608143210007c0800608001c908004a301d45d000a0801445005be0801408900800ac080e2430013e0809c0a3fc801264f9fa40030080582d00c864802c080046304c744801c544ac4004211d6480060080da150001f8803608f5b69000024803c080cc430012e4801a3446b0002209ea29700000c803c08048cd04821c800606c0180038021638001c0800cfb03fc608048,
  0x800755003978801404433000580814ef7000d20800c0802831008178803008024dd000f78801808000bf08000e50146290012209ea4001a05c06000640831b31000768803638f2a4033c30474c03000805c330002ac818c0812f8f001bb4801810000b30836dc819208001a34215a8808c0847a37000050801e21979c00300819a6f0000f48034080c04700012c8002082a5f9000088805208009eb36ab54801a08001cd0145f0806608004e1012adc805a08024cb003d3080120b406400540adfec0004019c14002a080070907dd48801e0380f4000808053f5000754800c080026b024cac802a0839f1f00013080c4080008b08000d302a94900320820b5b001564803c080392f00b0bc80180800ad902018c8030aebf3c0102040978000c6ad7e00082080d71500021c800c8ecbfc003e144428002e0800a97001554806808040eb0013b481fe08021b30214a084fe081952b001844803a080007f080044906b671000c08148010024a8810e,
  0x801c4f092f8080040733c8000e0806f83000374801e0b2760002801c8f0006c0805e850227b880084e46b80016413bec00020800a6106da788034080025900fb70833861136000040800355244698800c08082c700084082f40837e7d0000788008080037108004270184d900340802da100e6a080720b3ae4022a0f0368007240dd34003a08030590793b0801e08011630013ec80267182f800ba02c11c001808c70a900001c807208040f900094080120224fc0028080050302e20c804e080220f0ccb70802a080009d04cbe4800c0806073000c3c807a2b9a90005a080297500068c803608049970003b080224531ec00600800a85b1c4a480c80801aa709277c831c08000953f066c82120b114001fe29eef4019e08aa5800c4080042d834a8080140a983e10000088006080582b02efcc800c08014450044a4803008003a100e90c8064080074f00e2a4801408044230038a4800a08002410800397012cf1000c,
  0xc847a1000004817208005d1080eb0800608017b3000e9480540807f15006ef4800c080015d01638c800e8a6c380036027ab400900800e5901c66c800c0801ab9001d8c802e080006708001eb19660900184f54c8001e1746cc001e52a220002404030800203caec80076087ab9f00003c8014303b6c0018080de7700045483f6082b7e70005188018208958027408010870690f0806608028bd00ac14807e089b56100001882220965eff00000c801808080a5003ce480140800eef002e24807c0800f5b001dac802a08001df0163e080b00801f97014000805a097f7c001808044bf0080b4800608005ad164ef0806408045ef027b28804a0800b2d0029248046080008b05ebd880120802d430685d48042553c80008c01b9f80118075a38016e173b8c00740800827009c0480480808ac1001984813e020be8018024f5d801fe31a14c004608001c900c5a082220800dfd24363c800c080006108000652c84dd0002,
  0x115640002848ecd0000c0803acd04e52880800201f80010080022d01a958803208091bd00047c805408a1a8500001c8010080027700960c8042042738005a080e7df002a24803813edf4010c080371b0012cc818208002c50d15488064080024b6ff300801201f524001408089db0005fc8094082e15100021c800802f924011e08002ef005040807e6212f400e6085c41f000028809a053acc007e080158303de78804408000d31a6540800a216c9c00500205f4007208099bf007e2880b25d3d740122080064da025808064080397d0340f8800808499af00008880cc081199b000770803c0806857001e088028080006d080008b1a2c09001237cb0c002a0800d3d7b4830802a08006d30022d4804e1d1720000602024400320800b7b2c2a5080100882ef700003080f00801d5301cdd080bc1112f801500b68e2b00000880822c133c032008009ad79a684804004047c007e08324b90008588122,
  0x837714002604cac000360800e1701696480d20803eff00b330801614874c00440c74c8900000480280824e330003cc807a02bac801f00801ba7007c3881a4082d3010000f08264022008005608046090164248004081e4f3000c9c80260800c8301ef2880ac08004b1175050814a080016700cc6c81e6080be9f0002108066080041b2c301c800e0a33a80012080f0c500082c80240828ed90004e480600801459173f5c801c243edc00560800a21097228800c08003fb020300c0cc0801d8704eba8808a0f7c64003a025620006e08002c50062d480127759a0001608001072b3d4c805039c5ec01ce0800d2b0c9e08818c1afde000101da540001819c830000c0b5248005008031d5019d9881fe0801069011c9c812ac698880024029640005a081745500051c803608276b30002a08014080b963003928805a058904002e080015b028d58804a110efc02bc08022e5099a44800e,
  0x800a6101aa84807a713f98033c080486b0006a081180801fe71768b0802608000350997b4808a82ac50006a0802149000c3c80b4dc2114001e0804109000b58801aca509400120809c2b000580802aa99ffc0058080006106696c80180800c610619d4805a080036d005e68801e1b6ce4006203ab88000a14d08400c80800ae700c22480fa09600001b8080789501513081c0092b3450000308054231d68001a06f304002e1281d8000e081ddd1001a74804608012470ce9d08024103428006e0801475003524804607398000ae06491400380846c2d0003c4800a0801d3f002220800604dcc40014bfe2bc001208001eb06f3288024023900002270ca7c0188289934016c080cf55000204821c0800be90015b4805402064c000e08002230391a88006083ab5900004c80480341d400364a8330001814c36000367baa9c0094,
  0x8379c002cab4bdc01ce7aa4b800720277ac000a08001b7020bb080120801c8d011214804809c474007e0c80a0004a0800065080017b02732d00a00b70cc002c080fd6d00319480280d1dcc01d60d656800f608023dd00145c802208005cf0938b880540803b2d00eb2080240d33c8000c51d740006608002e30092dc80960800337026bf88204080e0e3000540814602285c00426f7390000c5c65d8001c080033500636080480c76b0002a08004d501934480120804549016548800c080b5ab00234080120801613010104803c0803a67007e3c8002081604f000fe08028080a153003690804e1c3a1c005a10d400000608d30c008c089f7bb00002c80420814ea5000478805a096ebc0072792a40003c570098002a0802b550049348094084cb9b000354804208000c1084c4882f61bd994010043c0a4004a08018a70c81f8801e0b2ea400a0,
  0x800259007fd0809408037f1034de88066cef69400023a3f48004675dc5c000805cef402e808003d702938c804e082306b0012b0800a0800b030053dc80500803b5900555480160333f00030080083f397cb0802a0800e21000ffc800e080e8a500116080180820135000250804810000139beae0809a080138b0c39548036080030504e9c08030080e02d001fe0800e0480d4000a080043f01e450824c080095fc20ec881b89c009801000c0b88001408011f501d900818a082da4f0007a4801a0802cb300fa588010042168001e0d697400cc08009a302a6e4839208006110095e0801004fc800020083846b000140800a082bf1f00012c805008107db002b0c801810132c001e0800407034720803a08008f5014de4808c135db4003c3f37640034080247d0038dc801203585000200803a63011ef080220804a390027cc8060080002f198fcc80e6c20c8002040800d2101fc4880286f92580036,
  0x8003fb01cc9880a204994400da5294b00016090b02300003c80203ea6c4004608003f1004368809c08018350033c0801a082808b000074801c0800fbb0185ac8008080018501eadc8046089d7800a40babb0009a4af07c00562d04d000900c1870029e080204d0179dc80aa082b1bd0001608024573808000a080899500813c80080810c19001a7481c02218d400f808017ff01b67c8066090ab630000288052020bec0050080064929e9b481a20815bed000870809e0dd53c00229020d000b4462b5800320801e95000aac803a03345000a4023d68005e806ae4036214da18005e0823b4900024c800e08198cb0008508052030294003208010690f3ce88004c77640008c0bb53803580802851018a98802c0807faf0023e0800608228ef0002748054020c2c0034081f94300012c800c080033b04e51c80421f4aa8007a081d7ad0001f480d2,
  0x3efa8005a64ba7c0016b027b8003e080ca8d000ac480645eb684005008015c1060dfc80402e9f5c0074075fec00540800f4d01a76480040808ba9000204804208024790bafd880060801aa709f3cc801a085ab75000208800a08000fb08001eb00fe4d000c031df400780828d350005c4808a075738001e0822765000ce48086080008b080033b07bc2100220800c0b02b11c806ec776c000d2080137b0053ec84de080476f001aa08044176eb801c00811ae5002c88817608a42d9000094801e080011503d7f08030116d50002821ea000006024ccc001e853d580002121f24000a0803f3d00cc60800e0794cc003a0800be1004b90803008596110002d0809608006415b200c802a08000c705cf1081863cf72c0038081a9030000ac803c08005ab009df4807008003a99e23d48356081b03b000470806c0800095080026901d6d900240d86b000f608f1fc300001c8022019f2000180466500024,
  0x2d4680066081e2090002f4806c080ab73003b7c804e0845395000258804e080064700507c802a080035900c0a8800228a98c001c4bc86400180850a950001d4804a1188880072028a2c001c292584001208000ad0586f88024084cff10003f08050089a100054080125f000c8880040803f91001ce080660800d5500197480180d3c8c001a0835e25000710806a6ae99c02c6d2db1000e40afc7bf00000880ac08000bf080030505a4b100ea0800d1f08466c80060801343000ff0803e89db5c0016029b98001403620000220802309056304801e1a6280000c080013301e078803e08022a30188a4800c11186c009a0800551002ca08018a77090005c0ef1f80030080094f0195e8843008076df00e9b880960801b7301100480622043c8003a08166990000b48078080208900182480501929f402560801d71048618808c0800f4f01ffc0805e08bddc0024080468d005f4c81e2,
  0x536f0000240800cb90bb89880101abdb8002c080394103be408006036424000a08003a903d6208014026a580010081159d0009d8800e197b04005e08021970063008006193f7400381d7c5c001c080010f410dcc802a0800af301303880180800a6300169880060896f2f0000b480440c70fff000004800408022e10e92a480060805eb7000ba080720858ca3000054802625d230004608003d1012354809608044510082c8809608032c9071a0c842610434001920858fa3000234818c080060d21a3a4802a08017d507b4b080140800d13046eb8806607c4cc00ba080834d00287880a014d5e800320813e910003d480ca28c2f0000802f0800012080a18d00884c807c0800b99079a948002087ef7f000020802294d64c001e0223e0001a56b024002e080003b03c4b0803e494d04002a02438005040a0e58032a22da7c002e1d9748002c12cbf00004,
  0x8016af2056bc804403f6f4010e1a7c1001d408001fd190258803a4a9bd400064702f800069a761c0012080032b00f048807e025b3c0024027eac0008be2b3c0018080079d006db4813608005c9003468811401f92000e0667ca001c0080079f015ea0803007ce0000860a1864002e080317300163880023d47bc001e7a753800180aaef6f00000880d00809d2d00184884e232b1b400425b444000045c455800140800101b6c4b0803408003730097088038d175680016af96d400260800a1f0184c0808e080005305e2e48002368c20000a080246b001ecc80960893d6f000060806208020c5094f04804c01a8d4001a834650000401b858000608002690800581007e6d005003250400d6080067964b6f080a26f50040186080080f001c208174029f8800c80821adb00045882c40812f01002c60815c07fd380234,
  0x81006f002d3c802a02347800f8339938009a080951700878480f8761a1400642dceac00c804b6c4002e85a490003e08f2d95000014803c01a284000a080006106b148801e080135d1693ec80360649800080124e800186272254035a080175d001040803a027354003801d71c0010071afc00360243f0001808008f50710a0802a08005d5c285e480d208009e3ace4c8805a0f87b4009ea1994800f60800fa146468480460803d03002340804e15a9d40012080006d08000b30f1e01005c08639d300017880ee0806fcd0016bc80080814c3900358c80160800301009510800e080413301a1dc830602e5980018086ef35000058803a0842fad0001a4807206dc8000380800fa3002f308052082c8f7000054802a080acd9000738801e081a4c10001ec803802da3c0004082ab5100042c80903b10cc00d81b237c00ba0800295010860801803c330001e,
  0x4a142c065c130ae401b40829f9300006c805a0402480002080006b03b59c802a36b630004617a30c0014080164f001afc802a02d818002208bde0300009c80200804f81019ab480646e3d54003c09243c000e08135890000f8805a0800f59019864807208018d10399d0808856f340001208002c598073c808081905c003616895000580801dc5000d808024080055702c478800609d6d5f00000c803602f4c000b408084f1000c7880c808e5bdf00005881300813f2b001c388002080562300058480100811cb9000744800c080049d00624c805021579400760801655008ca08078367d10002c0806c8f010b8880a0084d3e700004881046419b000b422761800d24def4c01a208006fb13944081a6020a34018c080201d00224c808a080009508002a504e3e900ae15832c001604f14000360f0f6c00020243b0002201c3740030080035b008574c030,
  0x800dab00151c804608007e10039c0800e0832b1b00016c80061ec4a8004c028680005a4b8a6c001a0871a190000288036080074b003694818608061cd000a6080280800265009f3080060f04ec001e080d20d000168818e4304d4014a059af8016c08002cf141f0080600800359018540800208012bf1344bc800a2421d800d2074ff401f40805aa300152c81380bbed4004cd131b4002a080044301cd40808616690c0010080006b049d7c803c433104006e0b1940001604d48400ec080029508002e301213d009a0b2e78009e0801a8700894480720a629eb0000088090080155f09dfe880540824c3d0001a08012035a5c0054080059904c2ec8004d81e24001e08015cd04e5d08002236dc4004608001f79240008018019ad00012b7894c00da0ea7b800580802a6d0067688054046ce000420813a5700015c802a3f9558004430d94000e2,
  0x6682800cc0800ae71cf4a080800207a0034809869000a808003df080078b005001002841e0b0000ea7cbfc001c0cf27c005aac4238002403c2a000540801b55000c48807808000593bf8988044070e400058022e30002a08a4bc002abb5a38000c0335d000180802b970167a0802075742000340808c890005e8808a080049d02969480441f5ddc015a080010f01945881a0081c4930004d8801e08022750012ac804808483c1000034802e080711500f0c081040801ac9003038802803feb80048080033b08003f1010519004e0800bdd0bb8cc803808002d7007aa48078641d2c0004084032d0001d480ea478680025808025d9003ff081f20807a0500021c810e293b5000260802abb000b2480480800af30427ac800434b7d40008080006b080025f065a450060080063d010844802a3138c8001e352dd4027a4a7f780230324b38001008025970040388026,
  0x80563f00bf7c800e378710003c0802afb0063b880280800b114a5fc880c808024cb0048b880be08018d9001f74847c080629f003f748012080ae6b000dc0802a237bcc000a0ac3080020081fb910005a880a8216bd8001c080015b1ffb30803c080220f0026e88012081459d002004801408267530002fc8052080007f03e2388062199dcc008e71338800621a81fc01620800517015ec080d80802719001bb08024649aa80004080001f0ba240802a080055d006b94802c0493fc00280805ae5024bc480064b1ba8008a08145f9000f6c8066080027718eb388144094e5d7000030806208185ef00016480c0085d47900005c806a0801d53025ff8802c2564e0004608102fd00117c80e41bbb1400f20800a850038c88298080082700952880c20ffe2c01381594dc018c0801ad705a94c801e080cb8700055080160bc7cc000c8f4dbc003008097a5005a6c806c05abf400180319740006,
  0x97edc005808012fd1e1434802c0aad740034030a2c00d2045a0800f80800b578ecb688120028d480040080549100073880120432b4003008008e10092f48002080e545002e70825808003ad006be080242bd03800346dd85000121ce144007e17f91000260b2e04012408270430004bc81021f06380236080366b033f74802a08009eb014258806408001df606b708008080044f135f2080820800a6f0ce40c803e2a9c20001e7283b400280800df30245f481860800089027fd8841c080296f001390803c020fc8001cb548200018080119b004230800e080b17300694c800c08000a70800455056b6d00362d1ff0001e0873e5500016c80460802d4d09ec58805a08000fb1deca480680802807001ab4803c0809343001dcc800c08028df00664480ae048388004008154ab000b2880ea1fbc6c006608057b500088880540800209007a1080e005e09000d801f7e000ca,
  0x2cd30c007a0800065080009512e261003a0d1ea40018086b3d5000024800c5e7bd4004a4fbf10002a09b6a40046080d199003b10806808036bb00d5a080285875b00038d791a0002a0c066c10000048052080048b008ce880320ba5b40006713c980028080003526c5c8806c080af990012f0800618e5bc00c238ec400046080800300dadc80c24d969001b60b642c06724641a000120c499c0036080011910a0b0803a0a92cc0072080346300c0d8805a080115f03945c8006032898005a04dea4001e0800b150046c8800c08005fb16f650800808004c101fea08046057e7c0014080074502f47c80160800c5f010740806c08005930993188036080001f1165bc8080080020b00798480dc080d6af001f74801e08018eb006e8880c804bbc8003c08014590c8180807008e06b700006080440413d8003408002230163b0806c025f98005008027a70374c8804e,
  0x800679007904808a1fb880002e081c1170000cc801808000f1028704803c615dd4003c08059f501a5ec801408015370019cc80101f6344004289e06800e4029df001a0054cb0000a0719f4001e027120000e185404005207c920001408021af0c24e8800408005db200d30804e12d134003008001df00c42c807a0809f7d002500815c08009a9009c68846208003d70800599006e2d01f6080a8fd000c78801212f57c00260421a8001e08007c30140b4800c48d934003a081354d0005a080b401baf800bc3e0480003408003fb00d368803c0800125080044900d7a1003608001fd00a52480620a545870000108084019bc800040b106000145f4068001604671c000c080b92f0002dc8038af07ec007c081b4d300009c80da080be21000488828c0808e750018c080d408015250215f884c80a107800522c0a24002a08003d1008370804e2239a40030,
  0x801da70056e080a208372d10006c4805a051f9800be0df0bc007808006f72304fc8002080fff1000698800a02fbec005608073e70006b8813e27ea9400ac080031305229c80c0495654015c0800251042b1c85a2051aa8000608007eb0137bc800c06386c00580800c830159fc80140800161257a348084080122b021e6c80280801607122fdc80a8019e3c003608005170055f88098055cb8005a029f14005e0b6ce8003808012b90f31288004080253d002c40802a8c6e14002608000a70800287083f61000a10203c007e08718b5000030805402338800560801fd30b477c80764e2fd00002085664000a0800e8f0058c8809c0811291002d00803e080139f02a73480a87bdc8401200bc0013000004807008319c90007bc800808028130006c487142b7384002a08018e500801880422b27dc005201a220000e08004a90917b4803c0812f4f00050c80460804f0900eac08056,
  0x25273400fc08000e30136b4800a60d6c8006285ac54000408050e30008c48006a94b80005aabc8ac00240800cb9134814801a01ccf00046103d1c002a0801d63004b3080ba0800aab011694803c10e0e4000608004a9398c8880680800419040c8880167fe57c00a41e7174015a023280015264ee24000a020478001a063b44001e0822b1300026880600a73c8011827904801b608001071ab5b4809cabfe94036c10692c00f20802429015ed8800a05790c000208002dd0075b08030032cf00058080018d16eea0802604cdcc0006080031d010b3880cc08001d366077080dc1a6b68001e07feb4007a080011b0284388012169864001801d51c005a08089c30124008024080065300f6f8808808000e50527e8809653aedc001256adf80008024ba8001608004a3080062f003475001e9828600080,
  0x801949003a24803402b58406980808f9f001dd4809008001af0c0dcc802a0800a57006fc88010044ef8001e0337d4005ab029f8004e0802d43004a04801a01d0c800280427c800c6265044004208003f1529038803c603540000285b8e40018029ecc0012589b28004608039af061c44800209cc10b0000088118080d04b008ad88030080045d00388880c8019e98033608215630013b48004080baf100a0bc80d42c0a4c01c6b0a1b002304df45000a0080032b0654908078a88d0000060ef8bc0078135b6400200c7384002808007dbd47384801408006d904715c804c08009ef5889cc8050080c767005e8480c008054c50195dc8028111ad400500800dd304de04801e0800e5d0f737880780675980036038f24005a026158006a0ee7dc006c0806df7002664803c084da070000e480021b233001b00802a9d09f4d084b6,
  0x5a10ac00160ee3b0008a52d784001e08003770541208080080009d0380e0800c8bcf5800f008021d70292a881320800593015b3c8064080017503b73c80069e9f10000e03a394003c08375670000a4804208001bb2e7588800a0629ac000808089b9010994804c0908c4000e085ae11000100800a0800e8f004d7c8002a235f8001e082bd0f00052c807808068090003dc8262150bb802cc0806aa301bee083520802807010c5c8036358fb0000e033afc005a15f28000409021000048080007f080010121d471004a01e97c00526c6d0800ae08002b301b2ac80620801127000e48803c08007450072a0800a08003d1014afc8032080207d024ad88010080006707e0d8805008022db000d18800a0b5df4001e08007d36f95e8808c1d5000000c080102b0020a880842117600042088708b000134802a08004a90039f8801c08000b50bbc50805a041fac003e0800b0305eba0804e,
  0x1eb7c001e08010030502f88044080378d024970800464eb8800380ab95800360ad224000c0626140108080469d00043c8006080013312b408801808009e323817880600fa918001208000f1264074800608166a5000368802e0801c190efd3c801e083e2190000608006080cfb500102c80e60de96801120f176400bc13065405280804bdf0037ac804c080022302541c80b008127bd0006ac80760884547000138800c080024b05fd6080180804a5d0018f0803e176f7400a00800b518d7764803208004b10037f080b20a1dcc000c080061f1003ec805403894c0042080010d08001fd0aa2f900661a6ba4001a52c468005a08004250c1c0c805a0b9ec00016080163d00ef4c800c0800b2d1bbd3c802008008e91a0224800a0801471000df8801202091c00081959c4001e08043e70003e8804e082349b0000948160080017f0fac44814a0816d7b00016885a0db88c8000e14d8b400a8,
  0x592178007e08092d7000ab4805808184c700009c80360801c4b0063c080380acbb0002e08149db0001d4808a08004b110ef608032080546b023464801008097eb00fb1c807803c444004a043fb803f40803cc700093083da08028d500088480a80fbdbc0052b309e800260839c1d0000c480660825fbd0005f0805e284b440018038f4c000608107cb000108803c01dac00006080003d2739cc804a08001510ef4a080401b7f20001835271000080800133051c20806c62643800060809b95000734801008000470b9ab48008080560b0003f48004081c283001cbc80120800a63015ea08044029cd8009c08004a9784d20809a0803b5900287485400800c0700566480202d770c00240888217000104806c471154008e08000a71c33b082580800115c20100803e0801ebb0014a48012080003d08001cd0530210016080183500447c80080804193017cb48082ae4b6000320800f6707fae4805808004ff00414c800c,
  0x801567170930823208002090190a4812c080172300a0ec803e0aab480024162290001808021b50041e080880800199050af082300808d290005f0804e3340cc0024080e5070016dc816e040e7000fa022f74000e08052ab0216a0800a0801d9904bedc804282ffc8000e0fce44000482377c004a514630002808008ef00af80825a0afafc0166095400000c0808b9100a2d8802608032c9094f64806c01b7c4023e08001bb04129881ca03688c00d00804dfb000384806c08003f508903480140913cc00062aef4800a087b6e80030a0f12800020c9b5c0012080588d01934080100800d0300b760805c08f3e5f000028807608000890362c482f4081d63f0001bc80500800df307ce6480c414beb4003c08001370cd53c808008ae9b9000044806608054800f0080004f080006d0ab56900720800e8f0071a480b408009a30031f4801008014e31d273480a802bddc001a,
  0x2832800160802795001d6480aa0800b2900a448805a0381c4009a080016f50d1e080c80e3930008e0807e29000384800206349000466c4ee4009224bec001860229f400460807e2b000408800c9628500072699bac01e80813ceb0005e480ac0803d330188f4801408011d100193480280800089080014b352b6d0072080055d07f3f8800c080756b0004b0802008070c70005b0800603c48400340800cb9005154802a08010690112c881202cf088010408010870026c08396085510f00002c809ca5ebe4001e080030502fba080780800419097af0806a0800b03014eec801e03c1e00026080bea900089c8066080c739001f188004100008310c0808072080011902ee9c800214be2800ca08018b9053244801a1c9e5002860a26540030345a2c00560801ddb0a02388154081b4970003308006081ac0b000e64802c092c4490000348082080029301b588801e0827b9900069c80360803029019e0080f8,
  0x28e024000e083d52b00029881d403e65004240800745005a48804e08002a5151a94800c16da6c002008009f5aa5bec801207e91000160819fc90002f4801a08024dd011ad0809a0800ec300d11c80e0080457f002adc801628ff50002a08003a9008064805a04b498008a02180401ca0aada0017208026c3013f2c80020800287009e9880120801afb09ee048016082a683000ca8800c3c5d3000083f5fc0001e024f7c000c0800dd3000ff480100943d400320841605000508802a2d2ddc00de085f4d10000888178a39c6802b46eb18000340898d130000d8800637337400e00801b2f000f5c802a032e5800240805f0900e470805a100006b09e9e4801c08041e70172bc80061d7eb800d84a3d78003c4abf5000b4080023b9a396880b438d9c00002080326b0022548078438af400060802a6503db4080d80812515000290815008003c708f1108174,
  0x80010f080040f04459500a6080094f24f55880120a680c001e09834a3000018801e08020b9001344801408098e300e3148084081309f000a94803cd0d984030008000df016ba48264045d7c000408240400427f80900006080102b0218f48054080f8cb0000e480243dcc8c00480800a610c2784806c0992dc001e07ebd000180800679086580800e0800f29064e64801674fdd8001e0250bc002a080085d01393880066fdee4001e08005e76ae06080600803119004320800665a05400320811f7d0045b0805a080069d00ddcc80940800f47001104802a080007f7cec00828a08003b314ffb4800a0800449afd77880f208014e30b756c804209b650000601f5bc002e0800aab00d45880142897e00004080388f0046f880600800f4d0045d880180811e930005e8801208013eb011d0c801e0b2fc800260a2041d000014801801ae04002e04a97000120801d3900ed2480060472800006,
  0x1f54800014080c4a50012b8804c095dc001a0a539800030243b200018a8c0d0009c0809e95001088800a080a72d0002f4807e080046905aee88042084581d00003c80020af6a000fa3fb43c04ac8b9c5401d80800647231b94801e08009fd0044e8800c09b310003e08a604001e08001f71bf488804008492010000a8801a32bce40082080003508002ef13aca10012a2ea24026c080036d00653c8010461a3c000c02be6c008c080043f0163dc8012080068504b710800a09e4f0700000c80020654c8003a08058c100338480aa080062f074570806025f0f0009a0800293037ecc806e2be2c000040811ba5000138803c0ac2c0044008009770017c0808a080082928034c823a096f580024082aaaf0001708078080f8000220683ac00841d9cdc003002256c001a190ea00022080103d540f8480060f1050000601b33c0008,
  0x6be1400320802197058060804c291648000e080068501663c803c05c6a40054087d8df0000c480362198e0002e1df8a4010a3a1050033c0805d1302a1b881060804e7900039c80123e086800060800a8b001e0c8054b441c400020deb500010505050007a1dd77c002a5d0bc8021c037c7000100832c810004b080200801f1b00a3d0806a0835ce70001d4801a083bf39000068805817b15800440800c2f24d510804008004270120308008614b0000589669f000e4080092f00829880188969e8005a0a731c003208019a919f1c080940802a010befc88030080033d32ee18802408b2d2100003080a80803cb5039060803e0620bc01b47171a402a0053a9c0008205f1c008a08189ef0000e880480803ebf00534880580f67f800a2080c1db00378c8156083b52d0000d880201d50a8002e40f4ac003e1158100088,
  0x85da550000a8807e1eeff40006080136d01a040803c080c77f006b588012060534005a08006fb0570f080ae08002e30111cc80c808728f9000044804e0800b3f01ea788070071f2800c60803037002364826c0537640004080206300a83c8086024e30000601ba54002401c214002a08000f100f7d8806c6025700156022294032a0806f8500adb0804608000df0853d4801e16c6080012082a6400180800b8900e58c8024080233301e7bc80200875b8300016c80060803f3b04e220800616307c016c28ec240048080008b080009d04536d00262d4760002e080077338dc9c828e0818f6b001ea88020049138006c7a0630016c08016e5000af8812e0800d0f006fd480600805e8b004ccc805e0801e4d03d9e083800800779006c20803a0800b3f0eb5e4800c080006d08000fb46bcfd0036080160f01927880080959f8007608003290176c480140800a9f0051a48012237fe000240806d0d000ab8800a,
  0x80099b02ba48807608006f7002dcc80f0082325100011480d40800a6713e55c8036053308003a04e72c00d80809bcb0001bc80de08003f101042881ce08082df0082d4823008042d300193480240ba6b1d000004806a0802dc500a53080240a89a8012008061b501fb48800e0800e8708fd94801208199930004d88030080562300522880ca08004b1008cdc80501ad13c004005433c0042080023b0202b0809808006792e7ce081d4080052902a3c88018475d48007c080095508cd90808c080028301d06880062a244c00d6080003b08000b326280100540817e390006d880a208003b301a55c80140d331c009a08007e1012af88218080b053002798803c0802b99032bd082982890e000aa01a69c00100802fed00429c800e080085106a4908022080078d010b9c8026081da8f0015408040080172700234080267987dc000609fa881000008809a02abc400d80823c110003b48014080170f000e2c806409a6bc00743e5cdc02f2,
  0x84215700024080080800bcf006010809c080233304b9f8800a08251e900009c80c008010af1082f481020801297002820802c01af08039608021b50ca9548046080002562f9d0808008001674073f080280800fe9009300801e081c97500018c80240b9e5c005450df6c002008013d90024a480c00622940016489e88001e081855f0004a4801408003df00e6a4813208533a70000a0807206457c01fe184b4001ea33f08400320b01e8000402ac0000180657300060080302302f1f080540800755003f7880fcadc4f00158d670c001ae08084cd00cb1c81a07d345c0042084a2210000a08070104f40001208011050143ac801208018d7032298803e0801ddb00bd74800c5eacb400f0080a0df00df24809401a25c008c0800f47005c6c8108072fdc00a80800af1268b7480fc16190c009c080014b080033d00ba7d0058080067900c054801808357d300005480120800223186a508014,
  0x800cbb02a5a080ae06bf4c005c0801bef0d352c801808008bd97ff4c807c032394003808006c504231481d20800bcb0130b080a40800d553a1cf88012645d7c003a0804a4100393080120a55f4003e04a6f0003c13bd4800040805a7f002af0808616022c0048cf277c009a08005cf0c3840809608008411a7bf4807401fe6400780822ef500094c859a0800925001fd88022808074003e08004b100c1e8808405ef4000460a84f0500000c8030ade0bc00180205d4001e1b17e8006c08001afa67550800808007ed02ad0080a2206e3c00242e4f74005e08a8059000018800c080062300516080a408097cd002a98803408001cf0237308012080087102103c8018080022d00939c803c0f23c400420814f950007208024b49eb800122f51c400a8081c3c9001cd4800c26ea7c005008004a9861c64802a0afd6bb00000881722b85dc00240804e53000bf48036,
  0x80decd005f648062cc8450002217dc9c004251037800480800a9702e6f88008080413f004fe880460941e4d00002480661a7b1000680818f2f000e20803608064ab0155fc800a1ca3a00002080c8e700170c805808003f106a3bc8098084775500026c802a0810b89001708806c080d469000f508124081374700100880386ee6d800a6082f3a1000a5c818c08001d300ede4816a0800aa900d0a0822605efbc025e72fe580050560618000a08022ed00c02480060801159001908806802042800240806b95000b0080d80802d3b016990804e0611b4007e080276d000998800608010c90646cc8016079f80005019e7a0001c08011a50151f8803008016a9005e08806005ae280092056b1c0048080e0b90002a480060800de7005d288054269020004e0836c2300017c801208004c1003d608066073ec40012080067f0030508024b1ba8800180800059160958802208007ed03a1f4802a,
  0x80187720b8f0809008008f5006b10800cd596a8006e1f060401b408011e72f475c81ac03420400701a160c01104cfd54006a5e37e8004a074bb400101cd0dc003e0801b6b15f9c88154080041b81399083200800d8100b810801e08029a1000a3c802208049730017d0805008091bd009a3080280801ce1001020800672af74001819179c003208006df015c40800a0931bc0054085f65f00018c8018080e15900042c804494f0fc00a00bfd24004e1b0ff0005405aa680014884ea000700800115080032b07b24100e00819800006082678b0005ec800405927400320811173000f888072080041b281c4480c62633d80390139628035a1ed19c002a13055000640800f170263e880060802fcf00114c801e087420006008002bd306a20801e13541400240800101328854800c0800e7d0591fc8066080051b8dac08803608125cb003c0c800c,
  0x15d68400640802eb700171c801a083cbb1000448802e04ebac001a08080e7001018801c080036d0578d0802c4f80b8004c0800071080011b0a0d41008603274c004608005272d8b988122080463300b6ec80b2080011904fb0081f202133c00720801a6911701880240808861006750802008000fb080016f010451001805cc80003c0800dbd04c858803a080180712947480560817a350028d8833a083eba300026480144cd4f4001208002e708002f900711900280807af50002e8801403a2b0001e08009c707631c80ca080006b07ff20818c0800d3f00e62880fe034dec005abf6e2800420800fb339f1848034080045d185a548038080021d00cc2c806608003290479f080280800a670929a0800c080236303ac98804e0803e1d025ecc803e0800c0b04f27080a608018a71a829c80b6080425b0446d8826e2401a4004e15a2c000141de0e800660dba34001c080036d08006d3005ab5005a080127921dc2080207f1da0003c085f1050000b8804c,
  0x30ccc004201ebb800020800641014044802a01a4d0005e081181f000ccc803e08014b11ff10880ae1403cc021c080bc3b005284806a1cd6d000960809df100b7fc803c0800a99888ccc801208000ef08001bb018e290024080715100f480801a08046f900805c80580800dff003234803c2f4dbc006e08002f5088d488048174e1802440fe970000e296e0c0046b8da18006c4ad9f0009808dbb3300008080b8ad5ef0002008315f700005080465f82b4005c0b08b4009c0801b55000ae4806a080064102028080fe4a1b740046080030117ed88802a080038b01b9cc80fe080f88d000538800a0800c25085284805083f9a4001801c7840040278514005a080432500e9d08200084bd6300007080f40800a130a6e1880e008003a903d26880281be448008c080009d08000e5037481007006fd200290080010108001f7013881022008001bb0579c0801a080692f001b948004ab6ad40008,
  0x35b3000c0700f10001e03ded40058082e04300033c802a08016ed0184508062082326d0004dc8156080044900dae0821606f85401420805dc7008250802a08000c102748c802a08388ed000048805a08003b9009f5480360800fa1009d3880660e6604006e08db80008a08000d3099c04800a080e37700079883bc080095f00382081b40802af1000e8880080d18780048108358003a027b340054080083300276c80320801d7d00e0c8801008012fd0dc2d880660800829027f2480124b05b8001ad157bc00060807dbd0005c880223f432c006e01c348003001ed8803ae06922c009a080e98f0003d880180219d8000608020b109f9e480140801d3502de2c8040080c9df000cfc8014c6edac003a1bd84800d204b834007a0264a000125013c4006c03b2fc00a6080022d00c978803608053ff0343a484a678c560002a083226900076c8040,
  0x80049d008ab8809a3c22140068d8d23400280800c2f0cd0ec8006080faed00037885ba0e419400109c408c011649a038000c11e04000de041554001c0800c9500803480c208011810022b880580800425007ab8801a03721400100809041001d34804a01e4d00060019df000640800ae700f2e881ca0800f4f3489bc800a0800b1b004080800608074ab00069c80020dba10001c691b48002c08972ef000020801208017ff011864801e080bab5000280809448c9a8007e252da4006004f59c01080800a1302313c830608000df08001d301ea81004a01cb8c00d80802e9d0618d48190110fc4001e08006172e42e08048b991f00044081eae5000218800c20000058397d0c10e0800685526afc823e0800e71001ae8809c0800191008ca08020080f20f0045e0800c080103f283a38801008000ad0254b8805c0800511a7e2b080b21ea974000e08019ab0008f08004080050b009e28802c,
  0x56b53c00081bc04c0144080046908c59482c20800dff05a6908248149500001e0815540042080009703a84080220d200c000808dce4900001c802aab25a80004080236b07f7708006080155f056b2c80060805d95001ab880540800f4f01b6f0809c0806cb3000258804e3b94fc001404017400721576f0000a080215b001134806e080018561cf00801e08381790003c4803c08ce57f00002c808a080beb70066f88028080008903cca880500802da9016b98807c08006cd005bb080320801073020804816608101ab0011a08422200fe401a2080006d02593882d6080312700330c802c08038b700b18c8016b86fc800080801a3f00afe8803c08016190015a0800402e0f8003e0344fc002e0804177015900803c650388001e0800059457e3c8020181afc006003f9dc002201a6880084073e00000e080a939003dc4805208001a30c6840800e08080a50051ec800616edd80090,
  0x800293028d0080280808957000390801e9a0764000808000e5080010d02650d005e08051b901a4488026080a2a900d694800a0f6af80012abde84002608001fd012ff8800a080c8d500072c802a0800a13a7bc50813a02bf7c00a00800e7d194124817007bff400ee0800013c33c00802a08004eb1b606c80380802b9900055c80100800151016a7c80084590dc001008024c5000894806866dcdc01200805e2b0021ac80d00802e570013bc8066043ad000180240c0000e1dc474001e0805fbd003b98803c0c6830009008006a17798108346080048b04ff74800c080059500372c8132080ef4d0022c88122080722f00059c808407905400f00df9940016080e75300021080326ed79c001604ba2000b408071ad0088988062080031300594480060a687ab000008800a0801147104784800c031a4c006608002e308faf0805008001150920f080480e000000ba64047400302aa25c0040,
  0x8001c1c4ce38823408014a1005f308010080ff1d00207080240802fed028a288036094ac6500000c80060805cbf0002d0801203081c000e172630005202d114005a0a03680072082f59700054c809c080001f08001396771fd00ea387c48000e4c1914001e0c295000100f21300018080016f0800611015ba100060963cd300000c800230f2f0005e08b93cb00005480380820ac700071c8046080018500c828801408001070226f0802202dc9c003608ad25b0000c080145c69c8002e08001d30186fc810aa52008007c0842e17000090808008026150049d08070080547100141080269128e400341503cc0024080011b08001610ef66502a82f1d5400dc3e0bd400320687b804c2b24d7c0072,
]

theorem S0 : RSFrame.seg 52065187000000 52065187997360 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014510451044510551154511515551455455551455451555555551555551555551555555455555554555555551455554455451555555551555455511555555451455555551555555551455455555551555550555555555455555555551555555455555555551451155455555451555555555551555555451555551555555555555551555555555555555555555555555555555555555555555555555555555551455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065186991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52065187000000 52065188000000 52065187997360 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014510451044510551154511515551455455551455451555555551555551555551555555455555554555555551455554455451555555551555455511555555451455555551555555551455455555551555550555555555455555555551555555455555555551451155455555451555555555551555555451555551555555555555551555555555555555555555555555555555555555555555555555555555551455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065187 * 1000000 ≤ n → n < 52065188 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065187000000 52065186991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065187 <= b) (hhi : b < 52065188) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065187 52065188 RSData.cov b hb hlo hhi
