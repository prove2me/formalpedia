-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999972
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:24.712104+00:00
-- url     : https://prove2.me/submissions/518c5d9e-1009-4c79-8337-802ad28ef76d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999972. Every even n in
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
  0x80fc9700024481120281d002c0069a7001080800ed100a2e0800c080102b001e688004080132d058a40801808000c11490708048286980001808008695a8b508056035504005e08005650482288084084cf910001e080188a8250003c9cd24800420fdf5c00bc0806971000b74803608010e7002d70800c3f64d8005a04075c005e0801db3029508802008030a9001ce880040801fbb051300801808000e508001c11969b100360807a27017e8c821208010b10ecbc086700800bc30088e0808602e53400220800fb503ee50800e96746c00640613a4002a14c448001e0800fad003dec801e11fa6000500821ecf0001c080100e6be0000208021f1001a0c800648be7000420263fc005a01a5a8007601f7dc00060a3da00018095ba5f0000308012319e6c001208004fd26bde8803e08005ad09d97c807607488000360deaa4006608016b5012fd89628,
  0x1fd968001c08009eb003fc08020083ad99000080801e0813e1f000be480a208016ed006a00801228306c00460800f5b000f308012080095f66eacc809e0b2df0004c29c568001208003fb00d1ac80c6081e7430001688008082fd7f0002c880900800a7b003988804c08004c74cdbe081b0470b80068a05b044001e0800f4f3d97108044080015d00c368803ad22f94002a3115e00038214d90000c25f328000c4532c0001231f27c003c03109c001608009f5072888806e08006a105093c80060803c3501c0108024080082300e1b8800405cdc0002c5e6778003a08016550319d48048080006b2379b4805a0aa9d00080080025708004430243b10070088410004424a1a800640800de700d2008044369448007c025c80003204e4b4012c1ccb5c003a080033503705080ae08173210003b48042080458f002df080d408432df0000888048080b8cd001eb88312,
  0x8099fb00b1d4801608000970de6c08012abd2e4001e080067f1459e0803608053410018548050080296f001484800c58c61c00882afef40066080073700e820803e41f73400300821b390006c48348083ffc008e0698580320046a3802f2080577d0207b4804808008dd0a19dc801408006a3023294801c080015100caec80240800119080098500e70d00180941bb900000c80420805db9003eb8801a080128f00ccec80480802a5f00444480160fb2f8001409bec23000010801208047dd00998c806c1b164c001e1ee2b8000a0a74cc002acd2690004e0803d2102ced4802a08003050139e0802a0803095001b848018252174006e33bfc0008447eac801600a2a38001a05db2c01181e1854007a0800d0f005320819805e8b003120802b990cd36480dc0ff624001e08007bb00c9488018080413f00526880d8088e4210000488006080016701f02c8014042b440066,
  0x298d8001e0809d9f0006f4801c0800b4701b2ac802c0806857006d7c801c080074b00989480121a18d0005444968800080c9658005201e63c00e4031bb4024e080494500131080ea0804f8102dbfc822e0ae7a0018403cac800303ca998003c08040f700be80802a4523c40020080b11f0001ac80760801039001e0080360825339000234804208001250800167025711007808002dd02b7a081c4132808001665a5ac004a116d9800400c57a80020022b68007c08001b72af360802c0804801004868801007baf800209557180078037d9800042ffd30001e74cfc4009008001b1ac0914804a08000fb8e3a80808e03962400740801d7d0030d482ee56bb20018604c7840154083fce300003c819a080011909acb8801608004c106308480c0050034017c078f7c0036029b7800049d1460000605358c0014,
  0x885e4100010c80040808d010013bc80964c6fe000180807bef0088b0806c0800161080038f03f049000c0375c000125d2334007a080d9790009c88288080006b08002ef1752c901f80342f8004c97b990002a08039250047948012080040f05a9d8806c080048b0069c080c8080075705d91080d2080b3cb00474480ae02c9b0007e01c2c400646ade74001e08009ad0097b0800c3256680018048108000608096a9011454816208008e908a678803c080028d0c852080428a053400a40800c777b4bf48186065d980094066f600006080adc300158481a40829a3700075c802404b324000608003b3126d08806e08246b5000ba48004080119b0037d481b843b314001cdcd094001e0800c2f040110806008015170049b0807e08086c5004d348056036e4800d0052d58000e08004eb6594bc800608001c9091d8080180800a6f6f7fd0801c08030290a2a0880180706f8002c0a0210000c,
  0x83073f00018880ac1d43f0003808053470157c0801e620ffc0034472bfc003c20868c0008080088300e2f482fa080010f28a1a08058080033d007530800e133ebc00f4391d3400900917f6700002482604234fc02880801ab900dc3480462873d00042080040746e99c80085dae64001ccce0ac004e2f641800562b786c0024080146b0048948208045ccc004808045e30058ec80e6080c6cd0002c8800608650a700004c80520807beb0160f8805c094e40016e296bf400522b32c00030080011918a0e0802408000f1025068801e080132d00ce1c806c03318c00023f3c8000785d18100022080041b010efc801a08092ab007c18813e0689240468084a3ff0001548018047114000409cf9c002a021fc0004e85abd4019408248f500124c809c080549100032c8028080079d0d69bc80660a8d68000e0810729000764803c,
  0x39984002401b69c00780824c5300051c8032085b7003ea080300100166c800a219288002c0804c5503bf30803c02846804000800c110065e88006106dc400060803c6b00d5c0804818ddd0007819044000020819f27001da4801c080077385812c801e191ad80050044788002e11b1f4000e08002cf00ead0800c0800161012788800a08000bf0800167019ddd004e080060d036f4880bc0800be100389080046ee758000e0804e3501937c810e0ebdf000220476f4003e0800a390030b080547f4878006402160003ce18f4940030d5652400760ad9b8007887901800ae08002d704c044813e050370002a03cbdc00f802740c0090037ffc005e080152b001830803809179df00004080125b7f3c00240801e4f01f88c801008010af000dec80127c14f0005a11e0ec001a0acb66f000008807048fdc80020,
  0x80062b01ab5c82760802d6507a34081c80804a7d000c30806e0801337002bfc80b20800e352d88508408a68420019208000ad03dc74802608395a5000050801895d040001e10efbc00040801b41000b348086082f04500029080060800c0b01b4b480520d7640004a55dcbc00220865f8008c45a310002e08990f100002480384157e400480808e1f00d25c8046080019900e148803e4e9b8c00ea5c2d98003c200720000464b8b8002008025ab027f288060080004f08003a9115af900c60654f4006a08119ed000a6882660801981231aac803c08278b10007fc8006050c480102075be400d00800593011a6c81520576e001b4080222b07a9888068080179f0c3c88806a0593ac007e180002b2c83c8800e08001fd01715c8010080017b018204802a0801ead0314b880240828bb90000c0800201b54401b00800083037084806c7018f4005a080045d0932b0803a0833040018,
  0x804879001ad4803c0863d5100005c801609b7300012059dfc0048080024b18a9d480080ab54400067d1ce000a6080090501dc7c803e0800125080028d025e09005808000e900fca8805008047bf0005c8801808003d11b22e880300825e5f00044880069de95c005a0802a73077728804208016330021bc805a08056ff000a4081e060df0000940807fc9001fc8805a139884007e080059308e158807a15e974029408005f30047a483f61f042000360366ec00224d8ad000320801ef700712480520800dc760f9188008059378003a08017e90d7f64802005377c001c035214000cb30c1c003e23e558005eddf3dc00181627ec0008080704f006acc804608001eb173c70800c080010703b478801e32af6c00500801aab123f8c80940801da700567c801804569c000608005b3167538809e08030cb000c64800a08000fb080017b01b049000629ee3c0026022f900052,
  0x8023ad000644801026f8a400022447c0004e080d9f70005b480820803fad000d208018026b50009c656aa8005c44050002100800029080006b0d3d6102aa08035ef00c78c800208095e9006e0880062d1acc000a080493d035b388008268a38009c08055b10008608076086974b000234800c029574014608000974cd8d080de080008931426c800c080205f0032e4805e0800161080024b0d080101106cd7200028080188f000e10803c445ea8008601f384001c080019108001fd02e1f5006605d1c8000608009590ba234800e0800815002020804c0800a67a12638803608534bb000054801e0800c77106320807e027dbc01620800d2b0415e0839c08004a901f0f8801808cd52b000018801a798b540034080038f376eb4805c080c00500109c808e29c6b800da11bb64008e08003291d9d48806008160f7003138804a0813e770002fc8088080cc0d0001a4800208011ef034730804e08000c1419fec802a0889ea30000208006,
  0x800f470019408024101e88000602630c0012034fb80016080004908001df041d9d0072080d7090001c8803209dd4400c008008ef3043dc81b00800ceb04e7fc817871a2ac01d032773403360b4ba800600800151080015d0f93090022085b71d0000cc806e887798003a8fcb44003e147a4800101a57e8003c6ee0b0000808000e90800517040a0101540800a97007818800c3c1a400080080013d080055d01394100040845bcb00031880480804d9b029da88012080a457009264804e0804c07001338805c08e83330000108076080023908002d7016315004422cc6c000408202bb000534803808c8da900002c86a608001191eeda880620800aab3b01ac80280800c2512e3c4801a0802dc5003c7080040800f310015a8800208002654fff4c80900804369004f3480060800989007148805a04e41c014208019ed132840800c3f23b8001a0801b9d0d053480125b1b10002a1287d400300802b6d0086d4807893e7f40024,
  0x800ae50341348002082fd85000328802a080259f085c1c816e0800a570085e883880c3c48000608065b90006cc805c21494c001c03537c0066b4147000388f89600036118ea4000c0684f40018080089f00bda480160f5640003005e86000e00805c7500052080dc080186700fd38805c0439f00004064818001a0514fc0018d302dc003c05e684001008007512a91148006080010d08001f3037e61004e0694a4003857ecbc001e08039dd0282c88046213b6400360800337009360809855bd1003a608014bd00d4ac83e47428540026080201d004a30801e080257300bbfc80289e04840054080377f00267c80740819f430006ac803c90e5b4001003549c000e080067901d80080a608012cd00141c8036059fb8003604df340060430dc400360275d00062398dd400ae17dd7000961858fc0012,
  0x8003f5006a3882ee1340640168068f940126080059f2b88a08014081f7ad0001d881fe080774b001aec82c8080366d0005dc80440732dc00667f35280018080094f0e2aa88058578448009808afb800100800305019578804e080036d080037300bae5007e08001330e3c7080120ceebc00800808ce90014b4801608028db00570080020801aad014954807e08000bf08001af0992010048171bb0013605d72c01100800989007c64814837920c001e0825c4b000378800c080421f00420080240235c800180803a67000a38807808002ab0390d8803c5bb720001808000610b55f080020834dbd0003ac801208000e3022c288036080473500630480340800d2100a85480b4080619100fa7480ae080116f00a1108108083810700006082462efa34002608005a701a9388084080b22d00a2408006080038f08003a900689d00b4080af130005b4801202c0a80042080060d003c04806a0802c0904c1d0803217b9fc001808157c1002eb48010,
  0x84a75500007c801208034c9002ec0821409d9929000018847c1cfd60002e278664002c0800c9d025214800a0806ca10008b88032080995300560c8016649d28002c0801f9d14f6f0807e05e10c005e081cf2b00154880380805e3100033880f60e8f94001c3c9564006608521b300007880180864dd7000048804a50a2cc01120a3bf0001e117144004e08b3f8011a08f0da500006c80b63c2308015a18ef340390080030500e16c80020847d67000160807e08001b717a82c800c0801e8900847480420801a3f16a4c8805a7cf9b4005429b304004602c820000205b864001001f98c003203f1880022086d8b9000084800808069e5000de4803a3bfb50000208db2400d2b1ed280118092078500001880800586d8001c080016714ebc08020080018d3ae800801c080411504a3e8805c08016f70013108034080156501ac888002558bfc0046,
  0x8067030011a080806334a0007e1e865400420833535000560813c056dd8030231bc9400820804be30041a080140801f390e93688016049c4400060836aaf0003008054085402f0000d8806006340802be4235c4027645cf90004a0805093006c4c803c0805a1f00112c800608260630000c8800a0805c8700030c80020808041008e008052899b1400ec08010790152848048595174001e036ce8006c097360002a1416ec005a0cada8006009d8b31000008801008004436c3ca880260801159123eec802a08006791950f8800408011830068d08038080068315cee08036080030504faa4802a080ebfd002120801e080031300d034804e0801afb0013e88004080148d0114c0805002cae000582555d0002c022328006c0802fed0172408012080085107e2fc800c6a8454003477d564000e198a0000462a120c00e60800653016b6880a6083490100033c817c,
  0x1f770c00800370940214080006b08001f3350d6d004475ce8c0084080022d07a08484d808001af04b78c80140800f59005eac80060e59700004283fc80030081b10100019880303aea08005a1106ac0030080087105772c8066080059f102318802a0223a4003818b8c4000c0c394c00d6080067f57c180801a81a204000c020ccc003a2e3ec00020084d4f50000808010080010f0634e08018080016f02bcb08044035a98006c3fdf300004082e180080080008301c0e8804e0859e450000348226080319100126081880800035071e30807c0c9a08003cb5bde00042082382b000294803008011d7001974832c083aadb0004c4806c51950c00603519dc0064099fe40074080214101b79c8096080037748a85080a804f5a0003410600800080803a6d00473880220800af300213c800204f520001c08001c13ad9b880300e24280054,
  0x39bdec00067e4390004608048b9048054800665335800fc0803ca7000900801e13cb3c008a080460300d4d0800e0800277b793a48094d8ca8c00241afa0c000c08001d328c1ac804a08013450010e8806408028c10070b0803608001010acb9c805009d72c00245809fc019669087001d416be8800020802f0b015e8c800a083d93f0004b08018bfa6c00026579dcc000c0800db7012884817839f9cc02f60801c990ef50080603f1e40002808000950226b0804a08a93e700001c807001bc9c003007170c008c08007610627ec802e0824a1900064880540800f4f015600802008053ab003d40801e03b1dc00b8024984008608004fd007298803cad5690000c0800481016e68c0c00a8fb8300000881480803ba70066a8819a0990ac000a0edc60000e033e5c001808293c50001ac806a0800251008a0080060800713129ef4800e08000a7104c688046,
  0x4d7bf0001808001c902470080100808215012de0802a080094f98a0cc80260800aab0760c0801e0803c170010cc801c2d429c002c86bc6400100437ac000e3b0f68000a0bd84c003008002650180248050080483d0003d4800c4b4dd40094080038f031e0c802a082a3df00045080240806a9100a4b8819a088e60100011c800c080132d001a2c809a0800095082158806e08a7bd500001c8036080431f00178081da164924010c08002b31db62c81ac11f654015a08035b7004938829a17a71400860937180010080046906ac988008080047f00db688090083730f000058806c080036d5a44c0802203b8a40012080a795000c48811a028af4001a08006530183d0803c0801cb7000c088030080071f005b5880160800bdd0160bc802a0800371043cc88042d9107c0092054f700072443684013008009a90278f48050351dfc00d2bc10f8017a080a8e500175c840e0ad6587000008801e,
  0x6296a0014a0800ce501e2048030202c2c00620805aa1000c388028080028317fbf880b00800b2d003178803010b2a800de141b0c006c01a3a400760809ff5000618802a250e3c01d6158158042c0226000034081cbfd00148880da08006a3006d4c80a2021da00010080013d020e8080180800c5b0050d08012080e71f00111c800808121f70014bc80220801b6501f6c88048081c4fb00013880ce2b0afc00300ac19c001605136000840853dc1000108802408001cf00eaf080069b23a40008039784024c0803d7b00d28c800a0801ad5006b5880500801381331e68801c08016bd003e10800601e5ac0036048768000e0802737003e848016039c90001e0802683066384806833a9fc0022080202d0019e0806c0800dab0b092880540263a00150080002f1e5a0082ca08093d70016a482b80804a6b000b0480140800fbb26fbc4801e08000bf071db8807205ba840042,
  0x800b3f00421080602ced50004e080015101388c805a080916700022080480942d000a00800107035790803c09c1941000018800e219dfc002a08047dd0008488016080006508000670320ad00240816e4300144c8020080108713264480125cdcb00054080116306d2088078080dd8700065881c0080144d00106880fc080017f080023b00b28100020801a3f01595c813c0870e2500003c803c08000b308000ef04fe0d00180802e1f01ed7480626867e8003c08036cd00bde0805a08001a302ca5c8012043fa800ca080006b02183480a208012b3059f7080680800ec300fca0807c22a7d80002080ab0b00295c80426203e0004008039e5000c608008068cf0001e0c70b370000048066027a5800940803c290133208050116bc0026e0803341003c54830c08025cd07cf5c818c36324c0012080535d0007b08042080385f019fd4801a0297e800300801237145f18800c0801d89000e6080ae02b684004605bde8004e13332c001e,
  0x8045ef002de48036ab8bf8003e5129e4002a080fe2f004318801c08034630379b0806e08001b1217d5c800a08003cb01d100812012c9c0000e0801c3311390c80309b3714008454f47c008208000c10af90882fa09fb64f00000c83c0166f8c00320814e2d0000e0801206e9d4004e08000fb24676080460800199037f14800808024170008bc80400a95fc0074a9082c00060a2f7000067f94140036080006108001cf025e990010044fe80098543f38010c22a5b0000208104bf0001c480340801499000c2480720359a0001a080005303fb0c8012991298008808001077b32b8802a07f0bc00020803533010ee080ba447a9c00ca080166f0064c8803050a4c801285b36580442081c645001794806e611488006a08001eb024fcc800844a9d4002a08036f700721080a20c4c04008e3b6a90000e2cc77c006408011fb0018b4806e,
  0x8021b300fbac801e02f7a8002a425bbc000808006d91667fc805e080130d0c74888014047c3000580800e35154aa080440d9c7802be0801387001c84800402622c0074ce25ac001e080018501adb08040b66e500012081900700023480bc0800989003e6c843633b59802221528d40018080654b0012e4806e361048000608030bf01bcdc80040803c6b00c8048086053fc8000a01b474007e0638e8000208005570115948046082123300115880021ae2a4004c075a14000c0802975002724801808ca7270000548012082b72f000450802a1aefd400080831aa5000274801045ea3c00022eab58001236960400063b10580054c4b9d0009068491000420800da31a48cc823e65a4b000440803dbb003fe8815403a3e001f408004fd8645988012080013d08004190221e500ca080007f02b5c0804408010c903776880540398900016,
  0x800515060718804c08016f90876908098080044908004bd003be1001e287c5c004604cb4800260800685a086ec801e08001b1011d5080de0800dc72641c48010080102b00321c81380364d4007808005810787bc822e0800827003f78839e0806c650043b480040804c33026a9c800e08b28e3000088801008019ed00fa688020032258005a082dd0d0000dc807c0393240038b6cdbc00720801a2d03e13880360800c77375a848048080f02f001f0480b208024d7000a98805c03142000180801271002390802808001d301abe0807e0d9b0c006808040a90007b4801c02958c013408003fb53fcb48106ac3818001208010af01a78486ea0800c5f012390800e4bd964001c42d1340008080a41d001d74800c080050b01271c809609bae8001c08002bd05c4908012080295d03a28480780a0df4300000c8074cc44fc0010165abc00440bb2b25000004816e0ca5b00018056920002202e47c0024,
  0xc6d2c006c1c2a740002081ab8b0000c880280800d010a91288078080a7c9004f3880c00800e570068588020085734d00008880300818017000568806c080154300bb30807c0a9b480006080403f00ec0480688eaca40226080051b027d5082e409f2e05000008807213b9ac002a0800de7021890800c060e68007601e8ac000e0800083080018d34fb51004005649000c0314bb0009e080857b002dec8318023a8c00d20809a9100e60080040800293091218802c080649f004160800a080079d137e74801e08144410005708054080443b014ef8800813f3a80016080026b0d4c9480300804f19026d54800e08001610bd7d08010080017b366a50800208239870005cc803aa184e8008608009a9002284804008456c50000e480cc0800125dcfecc80a807955403f2036b00000a081c5e9000dd4807a0864a21000128800c0801b2f002ce080460803dc10484ec819e0810e770000d8801a059cbc000a08b7700014,
  0x8038e30008ac800e1840a800303f3b98001c0804859000780801808005bf0329d0806c0c3558001e093125100000c802406440400b01d88c4008a08001c106cf80813826d790038a1ab3dc000c0b57e400102ef16400361707d80008080238f000938800a01ac340072679230008c0802975005e588010080025908003a1006109003008036b90006d8801e081e8ad00015c8078080224b01db2c80920e18c8001c0804a0302ee3080f20b3c84001e33f530004c08001c9264dc8808076b2a800102bdbc800a808012fd1e2cb8805608086f5007354803408004b14ac3c48230396b24004e080035f35a068804008013d501ab3880308b6488000e127dcc01a8080099b0030cc803c080348b005ed48110b13f640036085322700006880100808189000ac8803e100b6401cc0809241000fcc82225ace10001408009f767b838802465ef40002e,
  0x8009a30160e080660879d7b0000b480da1bdde0002a0558d400840800685006ddc822e0800fa705dbd880fc1d3b30008a2d1b94001c0800d8b011d9c80240447e40078023d240092047d3800b2080413b0020ac80c2200660001e08007cf10722480289f309c002a0800bdd0a0f80804e080f6400120800be106a2c080a4038458016e080069d0031c4804608082090048308014081b37f0003e880128f5774005eae42d8002a3021fc01ac84c854015a0dd89802f00259b8007c0801ae303e7f08014080135700aa98803a08004cf005a248006080a74d001a888018082bc51000888801407df3000a80801837000c80811808000e30800115053071006c0801feb001de881ce3a0ee4000e59ecc0001e05e1cc007208029a709d5208022020fc40056082505b00077080280801b4702f52080e008149e10005e0822801ac3001da0805e0d003b5c8034,
  0x8ea1c900005c80360873cc70001888064022aa0000c08004c101ef78800c080123128a79080086423a000de08005b30b62ac8034080002f0800047b8ed8d01b804b4f4011e3e9e50000c6c6bb800021c95040004064ca400022f65e8003008118ed0018c880182d006800ca6752ac016e08000e57a15e881ec58ec9001220805f47017fe48024080183b001744819208019ed00c3a0813808075d9003050808207d9dc002082082c016e02ae9000040827cb5000228804403d6c0001008010510069608098080042d00ccb08078080487904ad808148728e50000e081f1dd00037480300800a6303f37c80580806b7500b8148060c8799c0024080045d149d6c803e375940008e41fe2c00ec080021d042fa4804008005db04f65c80ae063bd000de080b65900657c80c80440d400ee080159b0355c8802a080043f1af964800e3491480102080139d002aec815a,
  0x8069290018a8802408003df09c930800e1499a400580803e7700a26c80720801d63003780801a31354400220818125000198800808005c90050488010080f11500031880240807063001050804e08008dd06fa4480b605562800220925740002037640002808000bf269a308176054cec05b808007eb1799fc811a08001b708005510109a1003a080392f0004bc801808017410341c4803c0737c4003839fa64000a0816655000fc0801821e9d0009c0ca8d800140802737043450801608c497900003c801208012af0011a0800e08000e5080018d010ab5017808030b9006b4c8074080197900e9a4801e0681d0000a059e8c0056020d50000a08001bb04ac04802a080bed9002e9880f8080010701af68800a08006f7002724807a080a603005a10805807a7600084078b8800de082607d00006c80bc080026918f5148052100003d46e000803c044e9800300800aed0042a882780800067080013902709902b0080187d000c788002,
  0x6b9e4000c0803871024af4805203e718000608032750048b4806e080207d0009a08048387f7000044485780060080023916a238800e1361440078080094dab3d548036259a300084080029303b49880401d04a8007e08000a708000c508f91d00860800115011ec08010080c1450001e0808451e1a800124f04ac02fcd10f14036a08002cf054168803c0800a49a0c4708032091e64002203c04800081338c80004136590000e0801a2d000e2c817268e290005c1183e8006408004430e3c10806627b16c01fa0803f5903f35080240803599022fe880125400dc002a08018ad00d2d080a0080018d080021d0342f100360800cb3002d9c80181f2f5400124d8b90006608603370000e480321e52c000d8081a49700013084bc2694b801561797bc000aa099680006030fcc000e080085100fcb0808217cbec004e082ba03000c30800c,
  0x100002f12cb4c80188ef98c003c35a114002a08000592a9e28804a2be0a400540801b55003b6c80463afd7000682d7f6000581533300096080013d0f9a7480bc08003b901867c82ca149d38004208072250002fc801008007bb11f754804208001a5168ff080320802903001f04801ebc3090007808000fb0166c0801c0340c80066080007f08003550b79e501a408733790000b4803212df9000a8080a18d0046c08022553d34005a080007f39ae78804208000e30157ec80b441c03400060805507000ab0800e60bdd4002a029ae0001803e090005a059cd402f20800a3d001b78801e08016db06e274806610c2f0003607977c001a081437d000190800408004550053b8800e342a1c002a53504802f2067d4c017606b9f800060803ec300e0b481362a1bf0006e0212a4003608004070132e8808208001cf018714801a01fed00036,
  0x271cc001e080164500d91080280800043913320800235f50c00b4ce974400ac76f83c03b6022990010c0ac0f8036008032ad004c0880684beb58009c286fd000104337d000963513e4000c080064104e7bc804408127250021ac801c08001330194048002088d0dd0001188012040c6c0040025bcc001a659830002e080036d007bb4803837e1b4001202b5a000284ae950001a0801d230f6ebc800a0800269008118800e0824d690000bc80820807c93002568801832eae8001e0800101080079d00f8c5001408011ef02a664808a080109300f640803a0e31e4003e17a2f00084080432500150883ea025da4021c080023301249c825202f3a8000a0803cc705a18c805016f99c003c08119ed004bd4802802e584008c080b82b0002a4800a28c110000c5c857800020800d8b01b28c804c08096e500c024801801a664000c,
  0x10d0b80006080059961bb4c802a09d4523000018802a08036ad00e2ec801808052bb007914803c0f6d44005c0809995001cac800c16b31c00120800047080006716ebf9003610351c0076b88420004803c8d000060807baf015c0c801e080109d2f6fe88050080103f02f2888040aa3cb80062200cbc01ae0804c0f0005e8849408154d30001a080100800d875940c082fc077018000601bb0c00160266d00008080ee490023008046545b8c0072080006b05409080241b38e8011008021fb005fa88010080d34b003738800c42f45000120802209001d7c8014080471700a4b480b408028810085b48004081280b003d5c80300803ca70017ac803206ee100012455f0c00160802aeb003a2080720879b9700005480366facb000068eaeec0062039a0000a6b7837c0090080548f00cb048006707fb8003c01c1d0000221131c001c0801367037bb48014,
  0x803cf700114480b20801837002eb08018080a24d000e4080560a08740022a9fb9000e40800c9d03aea8804a6cbc0c006408c69400540804be300359485ea08018df00277080961aa7cc0042708080005ea8459c00a214f5800126080010d4afafc800c08515b1000294800e028c0000300803ebd0162e0804e65660c004e7bd618005a106d44009a08000970800347078a81006008008bf064740803e08060110260fc80520800d3d01d5e080140a6d7800160800241080044501f1c50096081a64b000a20800608001fd0c0bac8002c97fd0001e0b1d6c0058080111533e58c8032535fc0008a05c464004001aebc007a0813b1f00029885e208060df00cbfc825203d750002e142ddc003c08000a305b9148026082aaed0001308034075378005c080004904ccf0807603fda4000e0800f17002ea8800608002f900da5c8058080a4e10027cc800e080043f0194308034,
  0x800b2d51075c80aa532708003a082ec2b00078c80060801a2302581880063751a400800638d4004c08120df00117c800808000e90ea854803a080040f005190801808006c518a200804e1000065251b4481a0080cdf700118c818a0d0230002a26337c022a0db98800ae2fdddc001c32aa8c01ac08001c1042b24801008003b33068f4802c06067c002a080004f107c5080120801279064fac8016080015b0196e080300df800000c080006b3d46b8801e080017f4a552480ae0800e2100ced080900886b0900003080ea05fc4c013208003a900b898800243b034002a08007eb002aa080120800115080011900dcb5000a39cee8006e0800cc70bb9048066898f4000ee8c2a1c0338080084100425c81c808016a90177148078080035f056b6c801c082e73f000054807e08e140001e3e5c8c0036037548012211612c00780da36c002a0800b5d0a2cb0801688b5640008,
  0x80101f430160805a0a8c1c001e08285bf0002b0805a08012df001184806a08001f329a97880300800133491238802c15449001bac1cd7c028e08006650048608014787a480016080085903ff848020080095502014c80a6080004908000651e6c01008401c09800ae080045d61c0bc8030080033d0609fc8114080c3b500050482f4080032b1e0da4800608005cf1f4fa0801808005c9acb8d0802608013ed0a9e2c805808131a100083480260801253000ef8801e0800a7b001b4c80160802881096b40803c08059bd01876880080800925008918803408004d5059d30800e0291ac004208357cb000050803008090c50042d08072080bf3900045480a2d63778027c08286b7000190811a172cdc001c9f020400f2081dd230011e0813e091fc4d000014800a08076df0011d0803c0800d8d072858800808007bb0f0c68802e0800fb503ef4c808c0800a61021634800a02afc00218d2c49000a88863c0000a080155f0f4104807408094b500022c804c,
  0x4b314004c028cec0030082fc9500015c80a203a9980008080189d03983880240afac000d60805b4b001d1c85e21d6970002a6a5b1c000807d4d40034072f240080091da4004213e2800024059308004e0841c470001dc800c08000530659148016080013dcc47b88030080095f043c388014080149f0cf850807208003fb313e64809673f940002807fb90002c0a9c7800520831c850004ec819208024a100315080120942b400200534ac000608003c7848c60800412f64800800802e7f07e568801e080368f0058ac8018080042d022094802203b868012cbe0650034a080016f4a12e4826a080049d00387881ec1ca9300016080028302325c801208013af03bc40801e080025f049a3480680802bcd00875c804e08021af001a38807610b06c00120820d59000498801a0804997003c4c802878ee7400060af66800020800d4f3326cc802a,
  0x8053ef01f510808408114610008a8807806a7a800408962680092080af6d0036ac8004080024101233c8038aac834001208001b70f0878805a3c527c005202b8c000b00800067080047f0bbb2100fa050c94000e41a4f0003a08013c300186c801a080081553abf8815628f4ec002a080202700ea68806c100004f7c6af0849205396c002a0800ed10045b880280806c83000a9880020800a6303275c80281819a4006074c19c00f2101e70013808007ed318a60803a0810e65003ccc801e08001bb0307b08030080737f00267080188096a000860800db7285f0480160f9c18002a080834d01076480023ad7d0001c196cc800840803e2300ecd080686cb8c000c00800d812d49c080220800a93006f6c805a080035f060768806015ea78000268210c002855fb0c001208000a708000b51b747100140805ced00584880287bc7f8003016453800241856d0000e,
  0x2946780018025fc8004e24a824003e080016100a4008024b2f58800880803605018d98800e080086900c9c480180804ac3007e44808208166370005888134c69a30008208000350e883c803e09e3b002b022e930023c0afc3db0000088010026748001e08020ff003e4c804216324800182e7ad8006e083e6f50000ec80040802f7d000a2c8012080013d018d8080080810061002a508078080370700518081000803ffd00a080800e11a674002a0807e050057d080661b9674009c085790d00023c804608000bf01368080c212d754005208090950002288060311b68013804b2e8002005d448002408071d1007120801e080044515c41c803a0800683002e5080200dd3b0004e33670400a603238800ec09a3d001e41708f802e80302b800ea0800df301431c801a08009eb02005080823f5a24000c274b2400e4086a0c000e,
  0x858d390001608072032eac00280c05c400180818efb00117c800808011d10026d4803a33a84800021dae5c000a080001d08000898f3221006e0800f5314b2d4801e08016752544c880180800ceb0036b882b608002e7080032902a80503a8080443f00db6c801a5e01c800480f6598005808000ad04990880080b1028002aa5d78c00360802fcf095818806a11f27400440870447000094801e08002dd2c1d00806a080009d09921c8258db0a2c0006189cf0001408064490002a8803c08006b90e35d080768516f40054080b7d100444c8008d7b6e400300800053041ccc80187f7e04001ca5ce040044080b80f00021480ba9a18d8000a0a5edc0464080107901748c80240800f3100446c80300c00199000004801c1b60840014238d2c023214f5200212b337d4001e0800551010c40800c2335a8002e3a2bf4003e080422305377080760801813026afc804e,
  0x80243d0d58c4802c08048b901e9dc802a45ac400012080891100023c803608052e50002f080061e7e5c003472a3bc004420d034004008000b501bcb480920801bd914e4b0814a9425bc015457caa400de246a0804c403c370012411ae28009225737400065d116801980800db70024f8800a18f0e40012040650001808001513ba4808012065154003c080259302ac54802608011d702d988809023a328006a080179f03d3ec805c078b9c00b202aeb8006c0b3a30006e035f3c0004537684006018b3c400202602dc003619d0e0008208000950800269079e9d005a01b8b8029a0279840176080c3d10003b8803a097e2400560800fad0043d8804c055d10006ca1fc5800600801bd7009f188018086abe30000a881380819ba300067882a61ddce4005c080097735eeec8036036a480024,
  0x80055d00e2ec805608008330465408034080274d00aa288066080186700dadc8038c6466c00420800ef9001cd8804008763a30000488006517bfc00060800e8f001e0080020836bd1000374807e0800be1391300802222a96402be080135708db408032080860f001a8c80060803bb900a4b0800c01e0e8001c0805615007080800e0800c5f002f0c807e08001cd09c6f8801c0801e4d004cb081a00801fd3008a50838e0801acf0194dc80f64bc378000e08025f9016a2480100faf14001e080005304c77080182c85c000140800823063cc880180801565005db8809008025d904a288800c0800b1501e97080420ece64000c101024009c0804429013454801e08020c50ea6e080a2068b6400300225f400be13cc80007209da0401a6080036d0e7070806c08041ab001b3880160a46a4b00000c82b812f00c001e08005c9090060806608003fb42414c8078ada36c00140ba597700000480780b8afc0070,
  0x880659000160803a08465170000e480bc080f0f1005adc8064084700500003c807808046c900191480180806c550006fc804a1d74a800600800e59039a488136180001392bd7c82d844056c001c08029ed004a4c800808005e7003d948006288de80082080327b0223148054082550b000774800e28418000101a436000b408043e1000768830c08000a708000d30593a1000c948018000208d406500007c801208000f10272e0801808000a3029710802801e420000e080e629001904802408059bd00e23c80300801a871f234480e2440e680182138734025824218c005808034bb0028a480420807925000390802c3a4ae8003a08002dd00650480c601edc800cc08005bf504fc080b0db3ca000e808004815e00b0802a01cefc00029c417800e20a134c0026080d06f000508800c07d7d000f008092a100023080465a0fb400200805e570030948118b2ea740014080e1bf0005d48550,
  0x76e9f4000a57b95800321f05a4001808031c70008148012080069d83d430802a59782c001e0800b0322cd00801e344d5c005803bfac005074a57400520317d00030080016f08001850b6eb103263e73ec00a203d7200036091fac0028032a6c003c0800b2350642480180800dc9007bcc80a24b9ee803fe30011c001c080a00d0095c4802601f85800400800d1f09d0c880063e958c005c080353b01c78c80e4042cdc00160800dd321a98080020801b2f012734805249c6f800120801607007c148038082201b000c7c800a070b30000208002a10629bc80960803ad5060e008072030a3c00220813dcf000798801a01ccfc003a080887b0002708098080011b4d7d00802408002330908f8803a4acf340078080095f00600c803235b2b0005e08022a3001224807e0c4b780072300384012855f2dc01ec35f05c0126,
  0x1f080003008025310068a081040810e4900062881aa33e444003648f638008813fd88003e08011a70114a481b6041ba0019e0291140174080993b002b3c809417697c0006a613e8002a03645c0036029ad800249ccc00003020b4a000182f6910005a09e8740038088482900007c8070059cf400080286fc004608039a1029fd0800c08010934f22e880a4081ff990008b080286d032001f4080143b028748817201bec4024208020510007f080160800c730018fc80260865f8700003880480808233008d2880281e8748001808227990003188050135958001808007f7002c1882a4080f751005d9080ae0802ecd02d45c800608001750e5488803605d8c40060cea894011004621c001c05994c00180800a2116dd5480980516c400460dc6080014094cd0700001080d80809a9d008980847e080028d0d5cb48014,
  0x8016e50b3d90843a08032d10011ec80040800bb739d944807208013670938d0800202e72c008818b1540012080179f005478814c08013871f838082be0813b9500010c804e08a123d0000288012a97894001e0800d3f001448804008002cf020f88800604599c00aa08461cb0000f8801072cf48002402904000300802fed02892080420a3794003808000b504685c801e05ab9000160800dc7034d34803c4de8fc0060080052902b74c803808008e1018e3c8226591d50044c08015cd006f08801c08001bb08005db00fcc1005a125064002ad9e9a8003630e40c001e0800d8716bf308018082e8eb0007e080ba080431f01aab4807e13ad9000181fc440000eb220bc00a6023bf8002c080003d4a8a00806602a41c004ca6b2c4001e0808f1d0001e080c601f854003e045bc800a2081f2a10009bc801eb700680048080700f0051f8806008009496ec4b88004,
  0x1cb6000542425c800aa08013af00e0a4806a08017230264308018080006103bd60801a08071830040c4801e08040250028f08030087ac0300011080640c5d180020220da8001c0800c4100135080c00804fff000690802c17dae8001c19464000740805617002a6880ba080b5010041e48078028934029a5b23400522d7f9140064096e38b00000c8024080003505d1748008030254009608034970011b08040c5f3d000c00c1050001411066800180809085000778801e0bdbce9000004802208000bf022188801e02364c000c5d3864001230b7600030183a800018080139f011eb08054080491f0003d8801e08002c503b55c80aa081ca8d000248805a242644005a0802f4d003eb080c0080046300acd08054080030504ccb8802e080a4b9003534801e080c347008430803c11947800860451c4013608000ad141c008006080059903762c803e65be280064,
  0x8084cd001784803408163810006848146081079900026882280800cb5015748801c01fa700018bb0a40004806123000320348a4001c044dfc000208befbb0000708006080109101857480660805d5b004988804e12d93c03be01a3a0006808004d5021cd080a20800e7502c83c8010841c8c00360ee500008c02f548006a080062b02f724815c080975d000354801e0800101080021d01d221001a01b3ec000a090cdc5000018801a0805aef00adfc80460800c89009588804808001af68b608802008254cf000128801e02938c0064134e5c0032081400b000620803c0803577003b98803ab1f4740084ddcb4400b00b78cc00660800dab00d240818c08e73af000038800c080b53f000190802a113edc0436081c0910000f082b45bf6d8002808009f706cb28804e080003b080031307029d00120800e9b025728805a080089f01d76c804a0800ed55bbef0800a706974002a080017508002c500da290024,
  0x80010700e828801008040a900f73880bc08000e909559081e608001cd01f49c867edc2968000408003590cdbc08012080109324ef34800841396c004e095bb31000010804608111d300483c800c0800805166674801e08002a118aa10806e08088ed000244802208002e700fed080060800d87002b5c801e08a4080018191aa8003c0806899000c0080060801ba702cc7c800e100000d968308801c08023f908d060801208019c7027e34808008229cd0000748024080064102f914809a08004c70a8300815608389270000b4805008043cf000ab480280801145003da4808008016e10496fc80520804f870003c0800e08005e702540c829a02ef90021a103e24002c0816579002f3c8024a1be440006085608f0000d080400801795021e70800e080033b00467c801208005a70b38d0801206bdd40010080e65700141c8024080071f05724c80180800fe900b2a480240800b7b422b7481100613cc004c06ba24002401c6d400a8d80ccc0008,
  0x87291f000060817a08004190047f480d40807b0100d7ec806c0805897030aac804608001f3080022d00b5e1019a083066b0000dc81300804955000f0c803246149800060801c4b007cc480121b15f8000408001eb0c88b08074080f47500042880641b1500000c08000b394c578802008002a5017c38816008d2fdf000018801a0aace4001c092124005c0800fa338e294801e03612800a81b2188025c08001010100808062a44cdc001608062d5009b1080060800a97002394803c0e6934003208031ff00aad8802808017e900bf28804a080b58d00566c84a408000df080010702829502563df410008c6331b8000604c31c001012deb4006e0805563002e90801608005bf189f3c809c080b4dd0067bc800608037610474c080060f5ab400023b90f00046080083f0074648006080585502c3b880c008029e907ef1880260804f0901055c80484cc8040022020f28000e01c6fc0046080151f0e86b08014,
  0x898cc500004080220803fe9056db4802a08070c7000e8880120803e1d003054800608fb20900004880c808028210033e883a6095d64f000024805608cb28d0000708010080102b050eb08032356e340022d81428007e0923c4000c311d6c003e08001b70800269037739000a0807cf700057c804a0801583035b308034080559700070880180a9368006005eb78002c0800dcd00844081c8056db00040080022306e010800e02626c003603c7b8009c08002d7016ff081fe08199a50002248306164c18004608014e7018e94802608003010851b0807c080099b00196880680506c8002e080191b0008dc801808187b70018b4807a0801ad7007fa880400b0bc8001808b1407000048802408329110001b080321299d40148565d34001e080026b1210208026080041b0036ec800a0800aa903e1c0817a0802bf300071480d81267bc01da08014b102b3c8811408005a70045c08008979570000c385628001c,
  0x804dcf00606c809e0808bfd002840805808003c7020fd0805a03e10c001807767c006810c2d400660800c1100ec9080645800980030081eafd00019880ce0bfeeff000004803008025f700514c809c9d4b9c03a808008f901a0bc82260d429800080467d8000a03671400600610a4006e076bc8000a08001330fee2c8054360834001408003e500ea4480a00a50d6b00000c805608029050758f8802e080071f01b27c802c08163430007dc81b00800eb914b6e481861089e800466e63c40030081c5ad000ef4805c02d26c001808019b5003334802e1215d800840802c81039cf080080800509050aa0817a080149f044b1c81960800259080045d01e30100f808001c90111b0812a082ad330004ec8020080245f0009ac80a008003c701251c80143deea4006c0802ccb0030d4814a080152b00db38800439a7a0005a100007120922c806008018ad015a2c8048080254f09d77c80aa66cab80084,
  0x85cab50002a0801a080017b00e3bc80b808007d3017904801203b778001a0808ba300022480280803df30017f4809865b97c02ee080144d0bb6488102080093532c85484140801b23002644800a05308800080fb8880004080357d00093080a8080009d080042d04d9a1001246e7a400ae08000ad08004cf02d061003008009a9067800806c08021f1007d28806e5141cc00643d0374004808001cf080023304c4f5000c123bdc000e087213d0000408022082860f00006c805a31fc0800120824fcb000ec4802cce76ac000ad045680014690ad000420802b6d000dac8004080010d0492248006bc9148003c080001108002e3283201000e080023901a92480d2080038b05f0c0807cbeeb58005a08031f70013d4823c080010d02a3dc8274086d24d00005480ce0801ce1001528801808031db0030388078080de0b004ef8800407c410004eb1b6c4007208002417ae89080aa0801597235f8481545c2dac000e0800649007ee8802e,
  0x80173312d530802408000a3045e8880ec0ded10003006e7b0001c0829c7b00025880540800d4f006030800e01d1bc00400a6d64007e7bee98027c081aad30008a080387edf10000c0800905a8abb88066af5a1c007602bfe000aa08071fb00263c801e154130003a08005fb00486c800802db0c0078080457d015bd48070022e0c003e0983c00222086a71d00002c807e0892b8d00008081c6080e1ad000c9c809c0801549002dfc80a40802b3d01a95c802e135708001a080a1ed000244802830260400120800f7f00c930800208004c70672648004041d3c00300813205000a5c80c0080019905214c822e0e2e18027e080b9030007e48084272bfc001e1012b80058a1d768006c0800bf500a1a0802c081467b000f88802e08001a5013f8c80a215862800324fe64c006c02a61c0040098c92900000c80021189e800300a3c880034,
  0x80002914fdac80580800cb510aeec81bc03ee44022235ef68046208017ff11079c800e2b18d800300801e25054fb8802408018c100cb3080460803f590066548006080556f012ca8801208005d5010cbc80260938df3000028801e0800cbb038a7c8004084fb6700018c801ad371b000181b91000010065d60002c1c7888004c08009d90066308008082ae210000e08036080250700a2d4807e1f7878001e158fd4001e69e200001808019db0024d0801c0800115188f58804a0c92a400780800c89008e04801e987868001e080189d01364c801e4185a000880874de90000f0802009fbb4500001080de081967b0009bc80d2acc6d0030655da1c0358080327500b88c813408008e1097b8c806a03b058001808000f1080016f0e8669001408020ed0021a0805808016ed008f70800ecd0b44001c0812ddf00081c805a029d780030080086900859880440806d2b000ac080a60821bc3000ad48012,
  0x8006bb0bfb50803808001675ba720800c1c8aa8001e080a86d00016c806657c8c0030c60839800d0501ac80380080319100f0b8809c080234500df90802208517d300008480062f3400001e0800bcf0820a4801e08008db00538880f0043548008608075d900598c806a0800e4b03b11880242fc880004a067c04003a0800b1b050868805008282050007888028080687100b5c8809c50e9b000024212ec001e1f06300004151cf8003808044ab02f008801ca6c6e000500800eef0022c0807ebdd6cc012a42b19001ca08016090711c4843c02e86c00fe08011f5001a788004080008b08000b5b944e1001408250870009b88010081ed8d0013f8801405269000ae08012d1000d4c80e408007eb001e14801c080032b01770c80682f03e4002808016450f009c803e1ca668000a08001a30117b4802608001df03fbf880d0080022d047928801e659154004a08cc980042,
  0x8287f500017c80a208010fd00bb0080280459f00006080bab50012cc803e6c522800160800cf10015b4803002c57400660801b25005b508014440788007802a1b8007e080f79100013c8006877af000280804c010003608062080e73d0026cc80701661ac00aa609bd800040b4ae0000204ef3400ae882e0000d2080e455006b5c81b68ad1b000280868a8b000060807830f630000605538c001e080005908000a72aa8a9004a08053870003a4813c0800c890236c4848e08046d3003040811808721ab0001b0803c08007510021a880060800259396e1c80b418054c000208003e511ebe0803008004cd00eec0803a669f8400180812ff50003cc807401ebe400281249bc000c05c01c0026080179b07b8808046080123700252c802a081aef30001e08200099fa0001208006f700850c8012080045d00e57880040bdff00002084c0f30003448018082a63100007480a6,
  0x2dc228000c080020b024360800208102130000f4800c32809c0072020ce00036080068506fdfc8034080be210004a4808a080298f00f1c8805a08040b702e3a4812c0815bfb0005ac81f409a33c001e0802beb006628803a080031d01e474803208020fb011d50800a25a8140032370f28001e191d4c003c4098a400dc080b61b0058d4804a96f21803960248d401980800223705b8480dc08015cd001af4802a080025738b7708012080141b00111c804e080092f0293d0802408005f30049f8802c9a057000be08087dd00207c803c0801505001044800608005abb14d708018080006d693900803e080062b52450480541464a400360236300078080009703c080801808007d30133908058080080f11d1e0802c080266f001e58809401abe0003c16e19800b62328c401900210cc02f47eb88c0008081faab00007c84ce0f36b80016028f8c0078c07e840014,
  0x80427302b104816eccfac803980836fc500081880f4080aa3b0008408006080094f408fcc802062983c0036080ec4d000d58805a765ca4000a0a3ec0004a07abcc006a631c9800060801c1906093c8018088aa37000024805008014590020548012080232700146880480725c8001e01ff64007e0568100022724dac000808006d9bc2f0480302fa6340090375e1400e408134ff002ccc801608011ef000dc8801e02675400f815bb54003a45d78800020802c090612dc80886e3c940048080045d00a8fc80e63fc5c800de080281308579c82866d0ad0005a4e41f4003203020800222d3f6c001e0829e8b0000a8829608050d500205c823e0214500014a7958800042b9980003c02c2380038080049d0c8918803408001010cb0708014673888003407d3a0006020b860001e080025700960c8096,
  0x8003350153e8804209149d900001c801008005ad00df5c80180800265033aec801a37f870023e08051470091d4810408b1e3f00002c8006080038f041aa0803c1fd12800480801f6701b5188012035174002a03d460001c080018d00d18880300802737019c3880d2039a74000604b3a8001402965000a83468a0000608004cd015ca4806008056d502c044801062a714000e781f7800180658180060588ad8005401cd00017408007f756d12884061138d4002c0811cf90001dc801c0895740030088985700003c8008080060701e58480360803419039ca0803a08283df0004ec801e08001a308005090112b100a20802f27075744815e44a3b0003a08018df0137f4800e18b060004e184bac0078080406700277c81780803b1106a5248024080017b009d5c8024080034742320480de0800581004368803214728c00de0800f0d003328807808002ef054668806408000ad0fa5c080c6,
  0x800581020198805e080028100a05c809e55793000460adff401ce080076d002f288014080009708004270320e1000a0800ffd00cd5c804439c74c004608001d324d2a88008139a98000c68e150001208000650a85d480d20800455082ca880c00804fb7019a18818c0800e9519ae9080280803bb90004e0806e901f5400885875bc0008047d44006a3395100014080232900666880422ae0b4002e08012370025f8800c0809b510029d08062080169f006dc480521b8b08051216f9f4000c03a114006c08d073500006480340804e91001674802415582c002a9e2d70000e34ae3c000a03dbc0002408000c532557880260801475000f7480c4080024100764480f604e6d8017a0f315c01b00800b8901bb3480260800cb52a6d88801e08282f700040c803c080238300084480521b15c000320811ba5002ef4801c14142c003807510400d80e86ac00c6,
  0x8000a3229ed88080208b68066c080067962c48080120800f5320b0248058080110b00378c80181e46ec001e080057708964080440aff4800101b745800140373d00022077ab401ac066544005401a9740006082fa9d0000a0801c0890787000048800208032e906d27c80180800853005d14800a08005cb1f99e08042080321d0207248044081e91100019c800c08001cf080037701106d00280804d1b002f9480300808491003f6c8020081b22d0008fc80ca08006530029e8800c08002ef28c7a0807e080015100da34809804f48c00c401a91c025809c65400720807a15002538843821d728006c080003508004930a8571006808008ef049880803608114f50007c48010046b2400120800709010170803c08044f9035388800690daf400740810bf5003cd48054415084000640f9d00072080011b0f604c8060080334103abbc805408008590319cc80040801b4100840c809e2ffda00034b77f980008,
  0x46548002662069c0004310a1c00140801acf0008cc808a1958c800280803a0300040880123a9a1c00020921a0003a0203dc000808002e7028dbc800408009850fdbcc800808002230136b48070080f1070001d4803c0806e89007cd4801e081aa9100009080480ded2000500846ce7000040808a080009511263480300801fff02748480580b9d6c01580831ee900007c803a09a12800ea085a73300006c801a0802923000af0818a0801c5501efe48144080680900b94c843283acf00122072f340078080ed550013b4802408054eb00296c805a080134300304080100839bbf000720800e080268f022abc800c080015d10705c801e09425000160276fc006e0520e80012080871d0001f4803a05c430002494c24800060800fa3016c74801e0801835063600808408006fb00a3c880140800cf10013f08006028e04003c08c63c00189c481400ee29cac00174,
  0x1e180003208079d500029c800608299cf00017081080800aa9006800800a063d8c0030bb8e4c001408001af080020b012b9d40344a2cbc01f4054a94015c08064f1003ee4810e08004450134c08064236dd800260cd8440040038ebc00a20316f8001e23b62c00425e8468009601b33c002a08001eb083cb8801a0807a05000e2c83420800511002c508016317d84004e087d08000608049e5002cdc802a0801843002238803615249c004e0811be10015c0805c0b8a9800225431ec0050128e0c000c08005fb00763480040700d4001a080a700022080bc3b00090c803c08010c90c906c807809a88400960804eb5000498800e080111500182c80700808803000834802c0804e3701a7ec804608004fd0bf208802608005031e145c8078080c8f9000fec801c26f12404680800ce50e46fc855a080055d004ae0802408000b508002cf014519004cc50940000c,
  0x8001910cac248004080004f06eb5c80069af470003c08071590028c880360444cc0126080010db6b560818008001f30096608014080040717ed98800c5b0ee000040802ed3001d5880027972b4002a0800449080049d005e41001c0800dff06574880445468000130089a6000ce080175d00b8ac833a0801bd100ea3080720800e9b0027cc81744d0274003095fdb4013831e6240020058b04000c0868fc00100481d4000808000f1098ca4803408bc4a100003c8002080064704820080120800a750037dc80fa01dbc8002001ce880016099f20100000c802c19b45400ea0808d0d000c10810608005abb32efc800e08004ff65315881bc08022f70e49b0804e64e1b4003a080075701ef60801e08000c5080010707ead500201afaa4009a0ed15001a40802ccf027fa884a0caa2180072382bdc0034d114a4000608000d30a2f308012065c4c0020080856d0003348016,
  0x80094901fb18808c0414e0007c084c1830000a880200802d0700158880880f57a8002c35af4000425ed0e4000c0846f400a2080014b023120806a0802cff00558c8104116e6c00300801b2300113c8064080095f3063b481ce0800bb7004ec0814c08a6e800c008002d708003290263a90108080024108546880f008012c1008b2882640800833013f108004080085d0c859880cc02ed7000729a4ed40008080da8d00017c800a080009d0800161038b0900327a49dc003c08006d9002404804e813cd00010081e1af000150803608001f309d17c8002a297c00004080496300826880240803a630004b0800c08db08b00001880200e9648007c0815ec50029a08002080037300ba7c802801ab4400120286f8004a0800b2d006014833008432cb000074820a0802c87007ee08076080040901008c8018045d7400d20fbfa0000c01da78001208108d900122480440a8d54001e08004cf080078d0056e1001e,
  0x8019db003c38804e0804bd90393948034083b02f00045c814408000e508000ef02496d033e08038ff03761083a6080049d00c6b480020808245000700803a041b5c006644e5c000240800e09054498800c3dfaa0008c0aaa0db00000880e20a1fdc003e080201107848880120800edb019bbc80660800305008ae8803a08001511bef4c804a0801df50070f080300803e57001310801e08001070178cc80300804eb301099c80160800137015f1880204fc3280102113dac003408010910304ec8026075350005e0800685998ebc802408000a303da7c82580b3a2402280abfe404e060d7f4004a1e4e8800240800b5730f250800408000673c6b288030063018001426dac0006008001c1022c00801ebe618400480800455036844802a098860002a02833c0006080cdfd000280803c08000470cd0788022679a64000e0ccf0800880802c3901444880241806f000120809463000264805a,
  0x804eaf0009b880b40b06c006a0053400018202777c00226cf8280042080064913d6ac805c0e0534000a1c3b7800485758f8000ec6f01c00541feb5c000651590800163045e4002c068854000431fcec001e0ca5c0000c080204d0008e880660800565002d9c80120440e8002616fdcc000609a8dd10000208078caec50003c18c6c802560800aed008cc485660801c45020b0080189025700078080099b0023e0802225734c00200382240076081013b0001b080b60de1dc000a08e04fb0000308008b74ea000608a22a000d8088c9db0000b0809c693b38003a2c0cac001e081a7a9000288800c19d07000120803c110054b48048080a033000fb4803605b7d000800868b630000b080240862e63000038803c1a1c50002808008711d70c0802008000df1abd0080280200d0002c,
  0x80136901117480540869bc009c2719cc000415ab54000835e094001608f55b50000308024080043f040818802a0803d1b03933c8012a97430001e09cb4c0054245244006016f0d40024c0516c00060802fed0008e88050080218500584880ee0a53cdb00000c81a4080092f005274804a0800727010240807096d9e0002c3a4f38001608059990003fc809e08119530003a081180801ba70011708158081ecbf000440802a032fec006c080a9bb0008248028adb80c03de081a0cb000498800c0800125080020902e891001e241a4c001e03e898001a080008b08001fd04789d000c2b67fc002a0aaec4100000880240230500028080107b04c2c0808604cde400100d7d840002284db0001c070788001831f60800145800002d59f46c04202a7c400dc0f6b1c00a40821b7b0001fc8040080b91b0015fc808c09187c000c02c72c0012,
  0x802b27016754813866059c016e19b83801840807859008880803c08048b9018af880500f2b7800100800bcf4cfed880240f780000f0b4a6e001c405ff380064080007f080045507ce9100020800683080091d00235d00060811de5002e40801e08000c70800199012d55003403d40401920b14c800a418f7100286bf2b3c01bc08000350ef24481eeca7cb0004c01d02800d808006650289c8806008001070d090880300b0b98001a084a53700034c80302cc104002408f811900003480700800cf103564c812208015c52d953880760800fd1051c54807a0800d3d1b1e58800a0800be10373d4802c080038f0c910c801e08906ef0000208018080071f97f3308004080962f001c088012028adc000e0a4cd8001c086b76b0001b0804208001e7c3086482960802c9300a00081561453b402bc08091f30039fc8048080025f008d6c80e608007570117808054d79108000a04245c0038081bf8b0003148270,
  0x800d4f0919108004080006502572880961d5dc4007208003ad891468827008048070079f883d208ac6cd0000b480029a171000061a86e4006608005110857788046080002f0cf60c800216fb2800060800443039b6c80966d3c30002a08045f7034364803c598bac006c02d394000409d6a400080804d9500053c800a08012cd2b52a0800c7818180062080af43000bcc801e70749800300814137000158801802d958000c2e1920000a081d65d00009c804a76800800d2080154300625481cc5d6a440182080457d01bad88058bb33c8003008000f105d9a8800c0802e9d003090802a08043eb0014ac80ce040f6000a889b87003520800b7b006dd4801818189c00260805411001270802808003c703d0e0802c080146b000d1880120800281030eec800c08062210022e4802e032af00014043c88004602088c00720803a4b0006a8802c7c33c00036,
  0x820b4b000f80801e52dfa400ba9feb90023ab5613c0210080100319ee5481f60800f0b01fbf08018080114701f9e080020848ca90000dc803605c5900040061a1000560453c4006c3de1ac0024bf573c000a0802a2f0014708066080224f001b6c80480884b9500002480241b55a400840cbe440014080500301e26c8052080169712f738802a080371b00042c80ec08003c714817480522a7608002018f0b800c60808cc500045482400b1304054a0800821001bd8801208a18250000b480320803413000460801c0803373000c78805408002a100ccc0800606d74c005008462070001248048510e8c001c0806e930142a4800e0824415000110801e0800ce50221bc800c1aa26c009c08001bb3088c4805a08046c900d7f08040041790004201d5ec001e08417cd0002d0806808001a500e660816c080002b08001670698590038080d2f1001fe8810c080002f118f8081b02429a00038,
  0x807f43000eb4804608a40ff000048809c080003d656940c062bb4e1c01924a0128006c08169b100010081380f0550001604f17c005a080153734a0708002b14954014802379c000608015c502b5308006080050b00462c8012081538b002be08006082637b0008c4806008004090331d48074b056e401180800a6785938c804a08268ab000068800a082cea500024c801808006851693148038081ca15000094803a0a02c0003c08005d10176288198080006744bc6882780801b311df2588024029ba0002808037f30010b080d801e12001f25812d400de5ea34000680800bf50e1c5080283848a0006e05395c005422d2e40058080164f068b8c80360a170001020800301667e9c80420800649028cc8805c080063d3f8cc080124fa7c400060804b1f00049080360810a03000a6c800a0800b991d2d7080509a5130001e08000ef080011501c8d5000608130eb001058801e757f040036,
  0x7c0ee4001e0e94d8003c08004e1031410804408000ad02a4b8803acebd3400200804429005b7c80160800b93026cb8800810001af013178801e080051b011abc80340800a7b5ec59c801e0a3c98000c10cc800014a87bf8002e0800059083b44800cae972c005c0854b0b00002c804608018b9003ae08054080011b084b58812615f6b404b8031ed4003a0665280014075d60008801d850008a080064d29979c823a08109db0001f8806204de54001c080279501302c80560801369000fe080a6080108704b5dc801208005e7015330801408002f952394880726d21f4001e0816333002a38804808424670004e8801c0804bbb001b60802408c0191000018802005ca08003008073e7006ed88006089206f000034807c0804efb00051c809008367f3000054804808001fd07782c82ba08021dd14b6f08132104fe400c4164364006e03d868006c0d7650008808035bf060de080ce,
  0x1f946400185f1cb4000c08001df08f49c8036080e71f001560802a08002230574a480320803a31062b888012081263b004294800a0800ab50081908024036ac8003c0574b0000817bee0001e048ba4010e1f0498002816ca580024d796100002080016705bff4800407a37c002408012410f84e480300800a9f05b68c8048100000d53802c800c4436ac007e0800833062a1880183238080048386b680006031a4c002a0802813003888803c079b00005a080521f021e4c8012080006b04b70880080803059005198802a080043f01eeec810e08076690006b88022080011908003df01a335008601b448028c0c8dc0058408092e700105880700800517025f68800602d834001209768ff00001880742fe84000060486ac001c080795701a5bc8054080132700ab0c807a3c03e0002408b1bdb000028812408000c501d67080620c8dd4001808007bb0035ec801c,
  0x8b68c002a0b5d400002080041b0ab314803a04bc48000c3714300042093280300003c802a19ac880062dc17d4005a1947e003dc443598006608000a308001f3064975000204b4580048576f08004e0839c0500043480760b7840014a09370ff00003c8162083baef0004c88300080007108002f90455b9004408005e7038860803607ba24004008006238ebc6c800e1c8d58001055aa48001a0c8fcc0018c58f54000a0ed84000141c0a080010081e5bf0008b8806e080a4270024ec804e068e0000580800649992af08066020004002a372ed0000808000c101ace080c6080808d00652c826a089d8d1000040803402dca80620080689f0005d880062d676c000a0803f3b00703880064f3a1c00260eaee000040801583003df8806e080127301c7cc80940800b6f0512ac803c021d2c00981090cc0046081826f0022208006,
  0x80016f5fb3b080440803b2d000628800a080738d0002dc805a0617a0007e082177f0000cc801e0601980276120bac00180710c40068bea9a400580809da90003848008093b440304091446100003c804408001c122332480043e67cc006e0803f5f001138800c084a7c5000070806408004435ce548801a0809e3b001324800c0859ce100002c800606b15000d8034ba00096080011b09376c81aa05b22001480801c45032a3080026bc86c000c849904005a0800bcb717b8080100817015002be080060bd8ac00300800e570024b4802408050770058bc800c0801f7b001a7c804e08045f700c7688066084fae10001a482300803c0d03b4d4800c081f69100097c80a0083cc9500009c8114081768100024c81948a593c02283840bc006008043270006a48138031ab40034080435701fbb480080800259029e7c803c087f5b900001c800605e148007e394c7c000a02b9c80042,
  0x12bf880090080004f080025102e1b9006c4bf3f000200818629000df082b8080015b08002dd060fe10540080043f0063a0812c493cb800300de08800520802f0b001bb4801208002872515e0800c098755b000018800601a9640012080064702119880420804f4900195c8006132a680044080c9110001c0805e0e901c00420a338000a4081d8730005f88042080503500c7cc806a025fe00026d227bc00dc0af77c00a805e59c001e08007eb002df0800c08002dd17458880020800b3f1f4854809c37ffb4005e08007733ab5408056080144d00eefc81566ec9a804cc080003508000e50674d10002080b309000c0480e20805705008c5880241df640005a02016c000604f3800002544d8c00ba0813621002188805a26437c00ba0800ec3007460802e080186708b3bc804e080065b01e0188074082e6cf000100801002efe0003e081a9a700016480120803127027ec0802208006d30327fc8006,
  0x7622ec00520807aa1014b68800e080130d09fdf48018076654000a1067e80074095070d000010801e01a59c0076080079f126f4880240800a4900462080920342ac033a0380b8020cca1c9001d20800355017e448018028b840014080051541537c8040bd8ff4003e091f3d1000028803608010e70095bc810e08e4a150000108102083d4570002248010080468b00186c800e08036bb03ca908006180000b8b2ea4801e080141b000e7880220262740084040b0c002c08031b10041e48028774b1c002a25cce0006e080563f02335c803a39be500510080032907f230813408009ad0435688198080121d04b20880220801bc5004914801a08010c9001220811208070c7000f548014080512300416c80422136d0000a0ea36c00a41384c4002e0263b8004a052994007208017c901322080364d0ccc002a083c8050000e0801c0801bd100dfc8801ebcb5e40012,
  0x2a2740028068d6c00020803c9701a788800c0800ddb02bd80801001f0e0004813b5d000244b0fa80018080008b03f6a88032081e79300118482da080019108001a308ba41051e3e4afc01960606d800569018dc0012080c979000e6880120807859000b54802a26f9f00010080189b03cd50803866e600009a086fa5b00006c800c080045d05ce2c8032233cf0005e158e140056080071f054cb8800a11394c0012063090000264beb400344fdc7c003808008bd5fcdec8010041fac00360800a3da7d408801408000d311a7a0805208005bf03d3ec81587c62dc008208201350000d88594077fa000de080042700a3148080080fa4300095c806c7d945c00c615818000040800b110191e880440800859005c30800c08052bb0053c8801c0389a0001e081d11100137480200808c5300253480420800377005660801e0806367001354807e0800fb503de588036,
  0x800d2b0036c4800c1411ac00060893abd0000408028080008b0b2cb08048080011b7364a08012ddbe6c00244da3e4002608019a90f77988034076ec0001e0a1f1bb00000c8080080007f080015b0ad2cd0034295df400120809b35000888801208068710119048018117b4c006c08003ad0512dc8078080823100522c808444c79c006c0807a9b005d24800c080026901590c80060800191071868805c080020900d360806aab2364003e08056d500037080c00800c83012050801c080006b16b31880c6080094d005d54805c228364027608086e90011f88126081bdc10017a4806c0800a990015ac84260c74680028080394d00457880320c38a4900000480062937b800042087700030069db000068bffa40084558f84004808c814000c04506c001208006f716f41080027eb0cc00d6084fba10000c08006d9abbc009c1390d4000c0edd2c0056080018502f9788066,
  0x509bfc021c049144055e084f5bb0002d880ea08ccfbb000034801c0800e7d14616c801281d908003c0856fa700003080480805b19019140803e03c1fc00280812f1300087c8012080009d0ca350816a0e18cc001206894800160829ff50000e48012080095f8707f8801e08004b100a88480720b86f8001a0800d0f002e54808a0bc9e0001008002a12c32808054091a6d3000018807a2e453c001608247670001c880b0020638000a08009eb004d64802432298c00420806a75000348802608021dd0008e4803c08061b5000efc817e0800139080015d0688090026080247f00190c807c01a1cc02d20801d410008b080603d1d500052080059908dd44802a08001bb08003a100c2b9006e08004456e42bc804c08000c108001010b700d00360801d0900961880060800d877b2334808c0dd0cc00a21b3a10021010f6300264098018004e0805f350003348028080179b01098c801e0849b2b0003c0802a01b8c40044,
  0x8399cb000078800c0fa4700020085aa990001f0800a08030fb0019ec806808016bd00f28480666331c00022d1f2d40096a999b0001a080028db1cca4810c7676dc002c63cfdc003a08001f3080035500aa29000e04920404060800d69457ad0802c215d0800361c3fdc006c080042d33a50480280800ab50043bc80020804b6d0031a080580f357001220805e3100100483240844d6700019480e2080074f0027608020a4152000280802627000630801e227484000c0f9ad4001a06911800ae1c9a0c005408003d7080055d00c58d005e08068ef00bd78802408000d308000fb082b0100140800551006868807e060884003a080f47f00118880969a461c003e97b14000fa080032900750c800608003fb00c6c080140800277011a0880545666f000361b0c34004608167390000a88018c54048000203504400a00802a2f015f9c80080803a79000844806a08001bb0cd860801a,
  0x24d780018086160f000238809c7c64c000ba0bc54c01c808de4b70000148058083cbcf00009c802c08fe4d300005c80e2974f1002b43c1298002a084395b0004e480465fb3f80060036c480018080749b000228804e04f0ec003608010c956c01080e608113e3004ae4805e080025746d628802c7baf90007020e7d0000e01accc001e51a208000608d3a4013608003ad0e59e0803c0bd828002c096e503000010808e0c04a400e008156bb0004648028315d8c006c080017f08003b900b22d00bc080f2bd00053c819208000475d065083ca3831e4001a0397e8004c08032a700a3508006081ead3000294810e10132800300802fdb0011e8801a0cb5d0d0000048004080022303147c80020801bbf03ecd88034080440900036080380a551510000108004080037706a6988066089286900006c8026606c500010038370014a08033f1000f2480f608007db0b13908114,
  0x80067f0879f085fc08065c501ff5880600321b8003a144e4c0024568e54004208ac78004408007cf0238908036287054000a644430000808000590fa5a08004054018004e40bdbc003013511400e608070bb000d708162080022d024134803c24ec2c000408217810000fc807ea534b0003c09c588000e0800f0d053f5480102aabe4014608095890027b08130080008908001a53d5cf1012c25a4a8044a0800fbb0010ec80240806d7b001cbc8002080468b01614880700801d75114bb88084088d7ab00003080547aa0d800b008099f1001688805408003a900ed20807e0933d4001e0800ac1007fb8801c0ae93000a808000fb037e6080020eddcc004808295b70000bc803c080059503b2c480242389940028080288100288c800e08004cd14d4a0802e067c140018080074f1bbe74813408299270002a48078080884301270c8166080059f010590802a02ee24001a,
  0x806295000a80800608037f3000bf4805005012c00822a2970000e6d9e640024290b1c005e9e7cf000685fc720000a0d28f4009811dc4400820800bc3003e58804402d1f00066080343700051482700800115080041b01e8ed034c0800cb5004f14800c0800de70044ac8030043af40054c0daf400260800b23299d20802809dad0000c08003d108003d7013cc900380906880042080f7430043f48094080303b00f5c4803e080931100026083fc05d038001021d158009661ef540134346edc002808005cb00ce64806008004d5003834805608003fb060ba8800a1f046400aa081447f000910809a08a186700002480540800c5f004fa480149e81d40036080219500346082040335d8008e0800821002b5c804808012c117cf7c8038086b02900002c805e0800dff09dd40800c19b7f80030080371b014b08804404a9c0000c47b0e8006408007eb0091208078,
  0x3885e8006464e8a0005a851bec00320894e8002a0800d4f00b1bc80045312dc004e095a3000f608087c7004e5481040b1584010894ec7c000c08714790000ac8004080254f02c3c4803c08004e10ac704813a080219701b880822808011d106229082089d3ce00378080319f000c90802608075f500026c800a4d5cb0000c0808465003918800608125f50020dc80067b1c20001a0801d7504543480160800c615475c0803804ef50000c1740080048080a7450002c8806a0c2a6c005a080819d000360801a13f5d400580801763007a4c81b60800da30011d0811c08dc54d000038822c08012470012c080bc08010f30094d8800a1107b4001a08005a7004c00809608086870033ac802408005571cf714802a080023946e658803021be4802500cbec8003e08030e509ea2c8054b47994014403c11c0016080bb4f00b3a0804e02af5400440800551052904805e,
  0x848f19000194801e0804bad00f830801006ba9000060800239080030102c91d001e080d757000498805608044db00c2ec800a0fc8280072080259d020f4c803c0805a3b01e4d4806208008e902c428815a0753e400384996dc001c022644005008d3b4f000044813810455401ae035e20005a08059e900392484c20805071032088802008003730405b88006080127905a2bc803a0805bfd00d008800614cba4007e0800fad005fa080620801aa7005404803408002c53a2ec4800e0227480012d367cc001c73c04400080800709c86b0c803608000c5031f0080660803d0d00083c801802f714004c0800f5b09c2948006080118d2daaa080e008c1637000020800a0800455b56c44802608253450002c0810e03f154024c080462503bac485c208017b9086a4880a8080eb610001c880260800d3f0924dc802820000054ed1dc802a67ada800140b7a60001c080064100e538800e080309100617c803c0800a631241ec8036,
  0x8001f702bba88036081209b002754807808220c002402becc000e0542380034080580d009ab08002083648b00010c801c0ffbf4001406dbdc02e608000ad13de20821e080803f00ef4480460800b9923a2e8831a080b747004a5c80600804cf1002fcc802e08068ed002058800e095b1e900002c801808002b307f8d480340800d21002ae480aa0332c0000c9690b8001609ce71300000c80080804ad500da3c80482348840028080112d009804809e08147bf00233080fa080311902e494800608001cf5f0f70803c0801003007638817483abd0000808009a30cfb608016080059300981c80b4080ed590016bc8032087f9b10000288012080033b0a8404805208034f101b120804a08086d7000ac4803a08024fb0ad92880500207e800120800ef900ca1c808208031f7002490819a08016a9021764823404837402bc089ffa30000248008064c7c00e413496c000a04047000bc01df080018057448001e,
  0x23d68000c0802d71001a8081440800df30028888054081a7d3001c30810e06196c0030051eb4036008004e1005a448006080040fa1c548801608020630ec1fc8060123bc4002a7461480026088c0cf00002c80520a0c08004e08165e5000234801ea4250000060800a9f31c44c807e080027797dcb881e879e62801b4073ec0002601ac2c000c091dc4f00001c800a0801d23001fc88050c60ec8000401b060006608059570056f4804808048ef0013a48002188b40003a0801c550022d48012052ff8004808c821b00001880aad3754c020a08055a902173080220800557cc510c800206bbe80004080883d01026080b00803263001400808e1b6564034a08048a100085083460802da100249c805608e647f000038800c0800d8d39170080780241300036080010708004cf02e725004c0802b3f0124bc80660801c4f03b640802008001e747f60080460800599003c9c80180800a813234548006,
  0x8017d51f73b8801208036b90009e4803833590c001856564c00cc08011a5004bc480060800e5d0080f080180805003007420804e04cf7c000402b074005608106af00235080480820c00064083b98d0006a88060080e94b0011b88020080062f003fe8805e0800907058a7c8012075b880008080074515c0e880d60206940054264414004208003cb635eb0814a156f0c021c09cd2c00ea080de7d0005108318bf45a000080673d0005a080005309c314800a080b2ff0054a880023d2ebc0012a8c0e000240c7988001e10de2401a8080121f024f6c812cdbe1cc001a080002f35ba00800a08110830025d4800808001bb01671480b408002576a7234801c5fa4ec00324dc1c80012082f03b00007c8022251a300008050320003a09e40c000e080a493000b50802808300a100018080c80800d2b0a5ad080ba08007b531b91480060d4650006c,
  0x8029230021dc808e02c64003564af7c400c4044dfc01da08000ad284fe880a40804219002ff080b4080c34f00a318808208001070ae80480d48d3314001c08001df06c66c80320803f3704f820803a48d6a4006801fe7c0028093f0c00243b031c007833ccb4006841b924006a54303000260802a6b002c848060080091d16a104801e08b4001000038801c080e2fd006510802a0800ce300381c8006c93e70006c18b538002408004cd00669080e001ea90002a5f882c02520614a8001c08006230196808182080766f00713c81300801f7b000f9c821e15baa0022c0cb77800025e855c003c0805aef0058c480520839631000288803207582c00460800b2d3208c880240800f31192d508018080043f007e00803c08004bd003e888054c2f220005008032290151c08054080079f062738812c08003a914264080e808003d73f9c308092086a5c1000104800a,
  0x964cc0022080061f0059b880d40800e8f030b50801808145e70000e080b802b410001aafe01c013218ab5800040800239080038f014b51000202ab5c007c040c4400420808f150004b081580802359054320800a080468100144c8012080112d003cd8806c086a8550000f080788970600008080175d07889080169a3c74000c0803565002874802a0801b4f00b5388054c4edb004fa080715f0003ec81e608016090c8890804608001f706ffb4800c42318c0002892c880028080637d01726880060800fb3615fb4802a080020b265548802a0800059299acc8078080ca55002b8c805a0289800012080006702952c81220472e8001205e0ac00040c294c002608000b50150e0805208018c110929c812808040b100182c800c8c1c34004e666d88006015fb38003a0801a2100420c8062080064d5e9700805e0801625040cec801e194d78005a06708c004e1e8bf8006e,
  0x559a20006a0807d3f00e5ec8078aeae8400020802afb0006888010081d02f000138800613071c0068080f44500029c80103a641c004e080032b975a20803214a98c001602c8b0003640812c0048080001d08000e9242a0d006c277344005a030888001e2b0f4400c003b2a404a6081d5670008c0801202ecdc004c08009230dbdec828e043b1800a408c21f700002080101ee700002408007c900220880140420500010080085d0051908008ddb6a0005408004eb01113880c408000f10203d0804a0c360550000048042370c8800820800337005b44801808012311063bc801208005a703ad4080de08088a500b3f48032136b200024080812f005408805a042e9c0024370544003a8f011801ca0ab19402dc0808587000f44804e32500000a00800ffb02814080f208a1cd70000ac81180f8ea4000208013eb01c5688028080017b051df8800e,
  0x53dbc0030082f0a50000dc844ace1950040808003fb0168a0804808001330a0f908028080003508003d70474c1006e0800bb73a1914808e080137b00190880061546a4003e08002ab005ec0801c02d3480026180d4c000602f09000a60ed9cc0012080144501e840800e08187750018d4800c0c5674006408003f543089c805a080083f18c1b08006080015b07acc4800c0800685013cd4801e08022e50033f08080240d10000a08004bdcfaa1c80200833a0d000364804c0804577000c0c80188533a40012b7999000180800377024fc0801a080f7e7004f4c8012080007152b218809a08002dd20be3c807a08057ef011d4080a608025f70b2d04802c0801c81003d948012a927580088080017b019788803c588ab0011a4bf4ec01700800f1700133484dab37f6801c6a82d3c002c0816025000de4806608009d90f2288801e08f674003008001f72aaa5c80400211140032046a48000c,
  0x8502970000b8804208011ab025694806a10176000f21862b40246080026b0378b0804c57a0f800681407380058080306701d7a880a808005770134e88008084e59b00003880900801f1b001778810208e1b4d00001480040807a7d000f6c803c0ffc84006e088304b000058838240fe6c00bc088731300015480481b1ec4001210cef8008add0c54000a08041bf000660800602379c00120246f000848b276800380800aab092e28800404a6100026080061f03bd64809408a2dc002a08047fb006738807e080615b0009b4802a080004f08000ef09ee09006608016f90a4cdc82fa01ee5800380805bb1000b18800408001e70fefa0802608446b30004e4803a08000250718e080c2570b9c002e08021af0012c080de079404000c08004930f2eec803c05bcbc001844277c0032113f2000041400b800b609bf6e900001c803019246c002408004551503d48090,
  0x8004ff0061e0800c04e9480042080ab050003fc80a40969f40312080061f015338819ea6543400460800cfb05a6308014987c38002267a85c000e7e4658004208d0dc006a4f6bf002a60802135015a5c80740800c8922c97c802e0811f390017a080266ada7c002a08002a50800577006101004606b9c400907cf7dc00480f1b6c00440800f4f0020ec803c028c24000c6ee0c400340294cc00da393d70018419672800320802b310007cc804220006002b60809589000594800e1b25e800dcd29c6000200800c9d2997e0800a08007cd00de9c84b81b5464001008008ef17667c802c080b6ef001ea4804e18f358000c2a79d0000a4ed38c004e859bc000720a06bc00241258a4003e07043800880999c57000018803c3f27f00032080013d21931c80041fbc0c001e0806be10028688038,
  0x8005cf0276b48036037518004208000893d07ac80c88933fc010c12fbf4002001a4dc00820817eaf0016f8803e096f3400240800e4b0023fc807e0800b890028e8803008026c300bde8807e0819f5b00019480040c06b40038080068300505c801006f1ec00c60800761003918806c080fc790002d081f20800af122848c82ca01f2d800f0080e6810010f88026080a2af0039948034080360700156c8014192584003040fc540022080008301c2a88008a75538004e095bf2f000014801c080035b18023480d40805a1300049c81260db6e001d22f018400200236e40034080016101edec80c60b995800b00801525043888800a02f52c0002080006702c3308018586d20010c02a58800080ac148005408053ab036e3082e814cc00002e033d8c00720801807051840807808000c108001cd02f6d101b04d60700008160ba0000c0813e310018388034,
  0x801da50007e8803006477800822da19400c80b986c300000480b208000c508001c1039d51021e223e340088502254003808052eb01838c805451e54c003c0800e1d02c0a480160800107079e78802a54b73c00140b792c024c0800b23180934828808026ad0181fc8046080089f002568802a080027701881c80c0098d9c001e0936ec5000018807405dd00003c0807e05012bf8807808041770013e8803408000670ab630800208010a516bd4c8028083724000805fa1400460843bad0003c080b60a0afc00060406d800cc0801f4900eef08046087916f00015c805a12a9b0006c08018491d4138801201d904003208174fb0006b080061d600c0040082cfe300006c80c0080007f0bb8b480721315e0007225394400d8080074589958c81bc0703ec04880812505003b3c80a002262c002c080035b080037700b23d002a14b408003008006cd05f158800c081306d0030e0802e,
  0x7762a8001e2e5af40034dad6b4007e01ef18000e08057a100162480660800551679a0080040800107080089b00e1a90020024658001808006530174388004288a80006810e290003c2c9828000c0807f31000f20804008042dd02f0a0804a080d2e30012a4801002882400140815d49000634800a080267b0382b080740800257bfe648834c0aa8b00006080017f022b6c801802c5d4003808002330fe444800408006bb007be4803e08005090082008012065d1c002408044f9000394804e08145f3000ba880640462f000265d401c003602b3780186d0e62c022e0809c650010d0808e06a56c002431077c008c18ce14009608000c1053ae8c00408001eb0075608012080065300a05c80925d6d88001008001df2223a880a808168ad000b5882948e6080006c08000a3108b288134028fc0000a0801e3d00795c802418bb5c001a7d37500054,
  0x80057742b388804406b7d0000a104934003e080069d023180804208001373b0d94805208048a10137e8816808001a508004c100f4f9000c0ba2d00044080a6bb0001588052080850900695480e4080142103d47c806e2dd12000a80fb6300012080164f00310480181f1654006c0bc69c001e2e78b8000c2230f00012080008b48487480180cd04c0046063cf0008c0804ded0026f880101800007ce4528c51208003d70e5fac802a0800397046640806c084094f00012880183dbec800880850c80024081428700012080602b3c20000c10138800380ea5c800463fbf640002997528003608010af074a34800408211250000e480180800e8701e5c48078082757d00027c800808002ab01fa2c800a7d88900014022f880096aaccec00540312ac017808001010800139031bb50228080163907ccbc83000806265003444828e080018d080028101fde9001e03b52c001a,
  0x4b256c003404a09400560801e7107f8588004703a1000380438200016080406d01782c803208009ef002710805e08005511869cc80060800335092ec88014068920001e0807e47014adc80306d56ac00700803d7305d08481264faef800a489725004d40804111000c38838a0806d7b01426c800436c3840006080006d1836c08002b0cec4001e080028d005e00803a07955400260801f8500b44080180802eb70125508012080762d01165c803a97b49800240525900018080001f08002a1094801003206bfcc003406ca5c00ea156de00012194c1c00080804c8d001c0c803ac8d5b8007e350fc4003001f08c002a01edc80126080010d0223d480564ad310013008022a3001ad0811c0800ad940a2e880de0808f4b0017e4805401f984000c1a7fac02440803cdd000bf48158080021d805a2480108c508c01ec1165a4011a,
  0x3bae4000c29f1e40062080dcd5005a58814408001b1048640808e2b00a40026080615b001ca880c4080b10700015080660801e01041d84800808318b300022c802a08005ad08009230028a10040145da0020608308c044208041e7003d50809808007e137f8a0800408002c5035418800c819fc0000c0800a97014958806e0efbac003c08009553a6e2c80340215dc006879b614008808024d701e6e481be347dd000460800da3003cb480140800d8771f1ec800a065b0800260242e400540801693000be48076132e28003235483c002208006a3016ec080600816009000f00805c080312d06e0d8800a3ac704001208000ad0554108068931b40025c0d58280446a2757c006a4f00f80014065b00000c080006103bee8800c1345f00096080824f0059b4817e043d5801207bf76800080808fab000b6880760800095097a3480140627a4000c,
  0x80229f000e1c80aa080078b2d931080040802275012918802444ae4000180800c0700273080780656a0004811c0100062080062f051afc806a08000fb08001a301b85900600838767000168808046e2d8026408c4b003ca08000590800295212a3d00c204b5a8007e0804bf70003ac80042d138c010e3404e80026081e1af0014bc80280801a8900a7ac803c0a54d400061e7908001808003d10229f88006080029300e88c80060874f330000908062084ef3700020c801e07d71000be444a2c005a097e6000080800139026b1080dc0824019000078805c080b4170013a08024024808011a0800679dcb11c807c08016ed00c0cc80b0081af1700116c80caa15d2801c44e2ab0019008041bd00381080120bca6c007408009e301ced480225cc7c0006202966c00e80800097080023b01cb6d003208152d70009988024081892900088080f4080fd7b0017b8805c080240500ffe0800608040f70465648058,
  0x183abc00fe0294f8002218864c000c35a0840072080064d0576d880184f0f6800600a17d80006080930b00b9dc807a0808461005d68805808003730077888072080a8d7000aec82902694a40366080d2c7005b188076096ff6300000c8048081fbfb0001a4803e08fbc7100002080426ae8b40024085b09100007c806c0800175014b348070080055706894c8026083c0b50004f08034082a0fb0008b8812808012d1016e6880fab66ebc0048054ec4000c028d7c00300828ad10000848032560e48004c083abcb000060801a080025102c644804009cac5100000c8014053fbc002a080340104db70805410f0d8006a08003d100477c812e08004cd5f5f88824a082342b00006c82f0080146b00229c8016086d1270000488020071d280004078570001a05d224029aa937d8001201b4e40016080009708000ef08a319006ea4d4f40066080f20900035080120803119072d6c8004,
  0x8029f3011314801ccff54c0126d3d5e00048080510b00189080c20808ad70007548006080223101bf4080a66070d400360800985005778801ad0062400180800c9594156c8046031a28008c15a280000a03287400d808009ef02295c803e0802eeb0074c0806a59307c007205ec98018683216400b60804f090132d080c44fc7e800540deae0000ec87a4c0048100001169238c808e08acd1d00001880200802bf9002d68802408004b10036b08012080a89700167c8018080472f000a9c807e72afc00216b5a924009c1711fc001e9c8aa0000a09673b100000c80900800ad99a88ac80a8080077900dd048176bcfc9001c808004fd1fe0a0803a081267f000d14802c08899cf0000c480061ebb1800700800751080078b002e6900365bc34400360800bb9031410803208015b5001f94802207d32800241a59e00024080624b017448801e024114018c,
  0x8311a10003dc80d0070ecc015c08021e9004bcc8018021ec400260800a3d0037f0800c0d8718001e0da2ac00e4080127100ed948012041290007278dd8c026a020a08001c080199700228080540800c73585eb880080800059179918822864742801840800257017610800e08070a500086c802806eff400240a13c4006e1311e000283039f0008c08021f1000ed880580889c810000d8803c080e0e3007b9081e208001c108002ab05ca1d01a2039ca8001488e0e000240801aa71f5c58800a08083e7001584801e080044f380d78808c08014b700809080fa080bb5b00027c8018153f0c000c080070907524c80320803b5f0009b08004102e28003c0931a4700003080140800e35008e788118080539f000e2880803984b8015c32564001ec081ac15001378813606960c00260800ef900aa50803c08006d91c27a8800a08006b99fce6481d6080072700557880ac07e120009e,
  0x8000e500f9b08040085b4d1000030802608ac0a9000044800a080bc3b0010508024029268009008000431059d8c002080040f02d28c80461a73a8002c080078d003b8080220800d85069234800808014bd152584805808001a50a01dc809208016e500171880dc0800709008ee0811c08533ad000278808808243890001c880e609853c031047b3bc007803a9a40038080113912c5748018211414002e08007b50316808006080013d054bdc8062080206304b6b0807008013f311af30834a08010a3008b3c800a275958000201c6340028080cb710019bc800e080207d000bc880e8b556a8015812c638001e112084005ea4a6c00024033678001808001b1019f688038088fb9f00003880ae08361a300028c80c008000d309c9148276d92f100034088b14700010881aa080ce150002ac802a08009ad03a98080020801cb70d7f7480120803df300039880a07f9e78009e08249fb00121c809a01c2180212,
  0x1e09c007827491400f6021480008a0274a4000e08064c900c41080160e72c400260800647009638800a3c09e40062b1490000520800175273b94801e0800bcf002d60806603888c001a100001f3aeee0809a0800de5004a94801408008e100eb04805e0833dc70001088036080051702910c80f8088aa8d00008c80a0025ddc0176080016f052d8082806886800024c0e928005c08002832c3380808a18edf40160081262b0000fc830802716c00040f1e0c00320974a43000010800a0800b9b05bb0c806e08555e300004080280b54d00030998a90004a2ad3240022589bd800c8267ff8004808000b365bc888018128258002208000651ba194802408023510f87e4801894584c004a08083d5011528805808021410efe988422080366b003b0c818008246a700007482d00fb72c0010080303b000dbc80fc041d0c0158080338300854c8006,
  0x80a3a500273c8032256918002a0dcb2c007608ff0ad000018800c08009850780008002027f8c00120801763060d88800a08025cf007f4480120fba6000560800755032edc8054041fec001e0801d1b018a30804c0800ab508911881222293b40042505e10001e083853f0002bc802894bc5400e4081b13d0002dc8270037b3c00d40800e8f01439c80fa08005b30662a080f80802c2f000790803408086cf007368824208c83c00240809787001a24808408011690014b4804eb92fb8000aaec5640002080517100050080580800101013170801e037404014c10a05400ca080026903a128802606b13400361af2f0000a08024b502580c8030019e54002a0e5728002608003ad00a394807830b7d4008205d378005a08003b900717c82720807a5f0001f0812c2e971800cc7b862001fe02b03c00880817d290005948084086ba6b0000b48018,
  0x80103f006024801e080661d0003a8801e08026cb00e3048030490aac01760390b001500808e150014f080760ceab400480863fad0001a4803e03c818001608000b505bbb4805a2da5a8001213169401f20804a230064508366081f3eb0000b48086044588001208004d5080072700590d000c033b2c00180c7ef3d000004808202d198006e080025f02ee348004096c241000024806038e314000c08dcfc0026040be0004298e06c00400800a1f002d9c80d40800b6f2ee9c480940200f4033006588c0038081d41700008c818a08013670e3ce880a809b958003c08598f90000608008080038f0078508030102c70002a85a1ec000c080340f04e0ec800625d30800ae0856eed000164818426406c01da08003b900c1e080141917c800120f1c9c002e2998680050026578003c08122d10002e0808401da380078080a9d90002f88256,
  0x57be140294b803ec023a2166d800141358c0002eaef23400140210dc002e083afc10001e0800e08013d905cce4801036db84001e243858003223977c00580804c93009b4c80860801f51007d088070088633b0000d8806208026350007848006080011b0203f880780800e27014f38819c484b3001b8080425b000500804e7476640024080152502945c801201e478006c2c632000660802acd00094481600ec13c0176080c77f00018881aa08000ad08000df02c4f5006a4fc6800018080fe63001290803234030c00300819c370008248076080004708000ad3add61008a0802eb10b08d480720802b3d0584b88134020e40002804209000141324280052080365302da448006268e1801dc07c72001c04f19a000920801c0911a854807808588a100004480f6683b6002040842aab0002f8803c080082900fbe0800a08061550005dc80083a6c3c0004,
  0x344a0003c080285d015fd8804e081bfe300056480080800445069904802a0803fdd0005c8800a08001c100da34802007ea8400d208000891c5530800a080927d0015fc800c0b3c9400b0057f94005e09c9349000018801e6ae5c4000e080298700061080c00805e45000af080121881ec000c096bd3900001480700ba6b40066080653f0004c881da08ae22d0000848002a2229000cc08069f70003b881d4080022309fd90835e08012b9009dd4801a08000958d0b8080041667e800740f59b0001608001cfa6806c807a0853c2f0000b080d80b5f40008208b7d0f0000b48020081f4d500027480c010a71400180f709c002e089aee500003080180804ded001740800e3ee54c000ad853d00020080022d0071908004080edf10003a88096082c8f700051c802c08252cb00012480de2d6b48005e0631bc000c08008db00783c8012080009708000b32867d10092093d0c0088080370703dfa4806c,
  0x80142f0e586c80121100a0003208001fd143cfc805e40adc0005a080098f00edcc801a080050301ba1880b4136070014e08010b10020c480123e85f0000e080032904ec1c803a32d060000201f6fc00a0180294005a080042d006e888072aebd5401b20800d8176a8a083000809e870006e080120801ab10be31c83888e9c2c002a19a86800300809bdd0026288012081861f00030c803208008bf02f3f0808a085305f000124801e022d200060027be00054081f58f000368801e08306230000f4804c02814c00680806ee9004a5480541da2e4000c3b927c000a18c6c000300802e0d000720804eb72d840026480308001608003470807b4802a0801e2f0acb78800c0a8360008007eee000702000007596100803c47341800720800eb735364c80146f349c007808017950013b482e008000a342692480e008032ed02ed8c844e080806500b8b08048,
  0x81bfef00018c80840801849000ef4800834b42400102490840038080061f02b33c8144083c48100040c80f40801a4d00e37c8348080136700d08c810412e01400e2306cf0000c9069d80026080027700c0ac8006080529300bc80809c08003cb042e788052083f545000624807a082296d0001108006081070b002954800a080018d083a90801e080085f1ee0c4807208000430dbd5080bc0800c0b0012b880e2be52c400a2080013d2ef770806c08000e9030258802a68ec8c00261f69d8008408008230061d08192080d9f7000214829408726d90000a48012028a00000408b968003088972800c05064180054085504f0001b0804811b020011c080e9150001d8800a0800d0142465c801809534f300000c802408001751323fc800608001c95aef10803007b6900038403fc00010080017f173d608168080070901b7b0811c7702e8007295f464000408004ff00d8b481ca048058000a,
  0x80074b65c3dc800808003472243a4800a080136900eb50801202930400b01482c4001e0825ce1000890800426305800320800a130021948042649220012c0a912c500000884c00df548015e02092c021a107fb800185a7068001a300d840046080dccf00685880ba16251c005608017e1006ab8802a0801ee302515480060800fd902688880100805e9f0033d88006ddf43c005408d384000e0801fff0028a8801805e5e80064087de990001808096057384002008837d300010c801c0800a610f6d2c80960800815177210804808002870107a0801202322c00300800425086b14803e080027704e0e0804e0b3f740022080273700084080aa080038b4ad2e480882607b400c6273bd0006e152d44008854dca400140801127006a6480c60848b530000b0805208012731241f4800e411cd00028080063d107760805c08029e900093880cc3d5dd00076,
  0x804c0f012ad080600802149004f10805208001cf39573c8014083e551000274801019c3ec000284d82000040ab70800728a6474001a08003fb2c2100801c080085f0065e880ce0af2ec00c008109f70008fc803a08038b7001ff880240abff000060800e57009024804e0700980020153088004608015f7001464806e083d8af0004608244123798016a0800ffb00a09c84300802be70bd57c801e08000c55a8b68801a0e34f40054094232b00002c80401a90ac00140b8dba1000004809a038a3000060270e4000c0800e0979f644815c040ddc001e1c4c2800b610e3ac001e080a5a300b1d0801c08007572b9bd8800c1658a000260804dd7003a9c8036080bcff000158803008019cf003098801c081cc0d0012f080560803e4100359c8046080c96b001bd88032080358d03e62c803608025ab000638802212c9b40008834b54009031bf4c006c080097700ad748064,
  0x8000e3016fe080720802d4900ca74802a08007d3043a28801a0803275007094808a0803e330259a0803c08003df0619a880060849d5d000314802e08002b398cc40805a0800ce50e4d2c805c01f7bc00ee080026b080074b008a490014d5d270003ac772bc001e08002a5007e60801408727800240804f6700329080604cbe9000c60800c110018f48264265da401e008004d501c19c82a672c55000040804603030bb880021bde5c001062e1ac00682b856c007808000830824d4802e5c6e0800a20801f9d0173dc801e594a08001a0806db1000c7c80164be718002c080319f04081080049d72080024022d4000ba0802f45010734800c0644dc004849be94001e080a87d000af8807e0800f0d08c7e4804e635e50012802b880006c030b480058080c0910024188068024d48005e080136d038afc80c20804b590023a88192d8d39c059e0801387005058805c,
  0x86c0fb0000a880540846f670003f0808a080103d008124805408018770028d4803c080103f00c17480440822c85000134802e0800107125028803241fc7400160801319346bd8803c08000e3080018501f591004a08005d1023e1c808236ebc800080a3e62100000880460800b8d5a7494800c0d422c0062080074fadd560805a27a4b4000a080065b0072a880788d2058003e3410cc004e902d50004e0829a83000c94810c18a3a40048080033d0062ac80ae08001af5a9e1080260584b4004c08032a708088c82840802e39001ad483ae081cf69000218802408055970289608004080052f198798804a024604000a080e29d000150802c080a7ed004fe880341aff1000ba080079d0146f480f80803f0b00e8fc800407a4840044a8ddec00a04c2804000c04614c0026080332f00e49881f656073c00b6080028303064081b408205390010688054080741b01afd0804a0d79440024080323500dcac809a,
  0x801e0b004e2480ba10000651b46b0802c0802abb003fb8800c0802773022180801c06d1880078240c1800242c34f000b00802c35000bb080b41ddb78011e1fe5dc0224080c12b0011fc832e0819c5b0000a8806c080136719d25080d4a76498004e08004e1006464802a027ea800127c0894005e08021a1097818801808051110052988020969a880016080092b00d10480b608001f302b030802e4cfeb400500801f51007d3c801e118f28000408000c1031c5080180824dcd000720809008003f102088080b6084d67700019c8042029d10004833ac0000c008008e101e68081980800ac102d59080a804f600000a12ab9c05cc08054f7014b1c802e08000a70ebde88012080d427000aa480060801b41016338800608009a9001d4c803208011c5096ed8804008003b905f568805408018d721b190807a08007b509115480520800347230ce88062080352d000dac803cbb72f4000a080003b14575880a8,
  0x8001d321499085da2f81dc0060d6dde4000e0800bcb0075408064103ba8003202f81c00840823f09000064801608041ef0004e080382c527000546626d800780266a8001008059bd00ac688036029d3c00064703400042035c7c002401b60c0030080728f00249c80360929b47000018807a0800bb900388c8046104298001208001070282fc803008007ed003084800e0ec4b80012081b5ef0007fc801e0810811000688803c08397af000530803c0ef3d8006608045ad031214803c0849a4b0002d48072080224b018730831c14143803ce090fafb00004c805404048c001e08045f7000428803c080044503d520804805fdb0000a08021c10009b480421509780072078084009035b3a4005a08003c7156d808020080006502e7c0802a03568c00820584880026080013300c56c808e16098000320cadd15000004805808006c5ba8cf48084,
  0x8005ad08005db007c2d000808027770014b4800c080b5d5006454801008000d305790c800208092b900a870805a0800af300d0ac80522256d8003e01e524004c08012af0013748138312c6c005a8e3b000038080185501c1f0809c080003508001a504a249002e32cc4c000e08109e7000260801805b07000840800eb7100f18800c08010bb2ee4f0803408001cf08001eb0187c9000616bad400540800dcd0205a4809005ee9c01c408148310027ec801c136d64069c98ca9c001e0800f170596a08054d4b1b8003c0800bf503ff008006080032b49850480185ff87400321e14e0002208003e5095784803cdbf65400141aab54000c4cf1e4002a080ed2f000d90802a27218c00180636ac004026354400b608039010005208006021674000427e8d4005607ca60002a031004000c6b6a4c004c4bcabc0068080023b31fe8c80a008001a300b67c81be,
  0xd4dd5c02dc080fbb1001dac81e80816d2700017c8034080051b0ab53480140806dcf0104cc801c0222cc024808078ad0002148006080065b132f68801608051e3000d74800278e1980090068198000c01ff90003aa9bb340024080496903041480c27e6e300150080207d0062f0803a42c504001e08005279ca14080c802345000a2426614002e0800acf001590806e08fed370000148004540084001a2df1b8003a080119b004ecc804208001fd0d0c80843208240d700006c816e08030fd004440810a03a00c001c163f4400144f1dec0060085fa0d00004c80a008003f501ccd4813e03bc70004e080062f0835a4803002e94400b408005e70f5574805408cb5c005008197b10000c4800c0800c2f09dcac802809963e500000c800e080fc370002e0802408006fd007b88801808071c3003f38803cde17300060080472f01d0f0819e0808e7f0051dc851a080007f1fbf008012,
  0x5d8a0008c080b5ff00704882bc16b63002c60812be90006d4807830007c0042080038f0fb050801e0bae44001e0802ed3000a5880a60800e1715aeb4809802152c001c16edec000c023364001e06a7d00032080233501feec80582da2e4000c08121b100015c8012080463d01608080c008005772dd800801a366e8c01d202dd0800ae08e1aa3000024800e082dc190000d080a20244e4003a081736f00028882baa464c4002a07e070001e0805d0b00c0a480f00810cd5000b8c816ea72798002a080089f31e994801608001bb146718804228d6ac00140800c95004c4c80c40200c400322db420010e08002951ab8a4801c90567c00ce0497b00022b042ac00668bd8e0003608043e10009fc802c39c1ac011e08005db01d8e08150080010f091f80801e08db1f7000054801a01fa90006408034e103379880983f7138003a,
  0x8003d100745880860845dd30001c4801002c514001808020b100b93480060811087000420800e08046b1005f6c800a021ab00048080004f097c20803e02a934002e21ed180018080001709e148803e04ea9c001004f43400d2080085f00bb0881b80801f1b00651880a00805815000618800c08015cd00ea9080200800eb1022a5080585ccfa00008b4c350002a08096d100023c805813347c006608127bd00090080c0081237300018080da0802ee70193f4801269ed5801da080011908c72c800408099850005f4800c08038410004ec806cbbcd0400d80801c33002c94800e0800617004730814a080916700022c80660802681050870807c080070911db88806e0800089b94884803ad16178007408054c5017ba0800a080105103042c803608000a7060420800608096fb00090c802a0db24000660804c0d0038948038b5409c0178055a4c010402525c007e8def50003a080151f04b9cc801e,
  0x3181080116928a740004080a6ff0001d480360800e7d011628800e08015c500ee3c805a080316d001028801c74d510000e6211c40004083aadd00005480141334d40106081dcb9000168804808014bd000e5880960820a4f00039c806eb8b22002501d280000b008000970240e0816c4afc880008080038f004d78802401a93000460818dcf0000e4808c08023ef00076480060b2f4000302aec60004e08021c100611c81860811359000668832e080aac90026c4801808065ad026154802a08001a300ade8802c080312d017c80805e14808c00780804a5700195c800c0805381018024802a080007108000a30b7af9001a03f724000c033d9c0012c67aa8004c0ae2a0006c27307800140bcc20001e0f4094015017afdc05a60802813009bd8802408025cf009970801e082d24700008c803a1f3440000c0800d13004b78803008029030076f8802a080164f3080f48036,
  0x6a5a40154080052f0507e4800ca6107c00240b0d84007a2c1d7000a80801f510045a0814e080004942b694803c51a61400427875d800200804285000f28803a0815a57000324803812562c0006028168002a08028db004c2480467d91d8009c0800061091b008072b3ee0c0050028d3c001223304800460804d8d001af480c2c66c980538080179500142880840803481003d508078080163d20c5e0800810c1b000825d13440026082bed3000380802a0800de5001e148084080d837000764806c0c1b74002a0e74e800340816c030005d0801408000b5243b18803a0a7466700000c8024081cb400a408094a5000314817208007c30a18808050081d1770006a081200801c2d00bea0809608abbe30000648058080cedd00033c80140874fc00820800101080016f01d11900020a09849000014818a08001670139808030080033b01d76080140a2295b000008824408016390224d0821c,
  0x8209b4003008077350003ac807c08003a1008ff480bc0b8b5f7000004806608030550006c8803a080540d0089f48060080115909a08c80683a8f14000608bdfa90000688040080001d0b90b8801208030d7021444800e080022d00e4f8817a02cd14007e08007d3045ba8818c080ddcb000a1081000800035127d708356387eb400ea080015b51f53080360804ed700043480e409b834007c83126400120800a39012240800c01e22800360b954400360b4b10003051c390000e02037400760801f97000a388014513940007e08001cf18f0a4800a0800b5d02bcb08048080102b045ba080c8080026b0a48d080cc01deb80162dd447c001047904c004e08c60b900001880060800425092c048036cc0c00000c08000f10398b8801e0bc00400440431bc010c08001a312eea481520804f2d01008882620815bb90001ec811c1124a4000a08002e75b29d88030080004f380dd880e6,
  0x801073008f2881380800083028ed880a8080594b005aa8812c0d7f1000560803a670017bc8010080146f001194805403e16c00860814b0f0022308070080100f0103b083ea05361c00560245f00024080340100daf880300ab8b9b00000880240800bf5005f60807c750618001a0801b7f021fc4805a1226c0000a08001bb61755c8072080269b0c46c88038327338004c080a457000240808c67a84800e408142630003e0805a0437d4009c08002cf2bd074807e080035500b52880100801a87004218802050c678003c0cb620003c02b0b800242c15e000280802ba9003030803288cc9c002a01c9a80084080092300209082be0810b7900012483a03d6d9401c8080cb990055ec802a080082754a290801416e068005e08005bf01e33c803c03a554004408000ef01e9ac805808025d9000ce4801e50b0e0006e080085f00448480704d622c0008080041b0293748048,
  0x1812ac003409228b500003c80120225c000060800095032c4c80180d62e400560800bdd13c1488012a039dc00c0080083f55c55c8022117810000e13d1140076080042d0ecce880d20800b7b001c5c801e08000c1164388800e6d4374004233687801a40c59e000ae080061f0298fc83de08004070527a88270557e580034387840010e0eb6a400360807d59007ae8800608bc34100003c809e08000430800107212c51001e08111470007b48016082c8b5000168802a080094f18ac5c807a08000710eb6c0800a06e724004e08013d91d9a90802a080a52900e6f48006080c95f001d108036080341900063c804408da6c004edc6720001807d4d0008a1553e4001c08015c504e084805a3abc900014297db8004608006fd0186b480120800239080040f006559002408092ad000390803808000c105c8a08154cbeff8001808061910007c8801828dad8003e0701fc012a,
  0x94c58002e0d5f3c001e0801b4f009210800202141c003c08070270002e481f8085903f00003481ea08023270ca6b0804e080055d0093248062080503f0014f0803c0801d5d0da048808a08037c90071a48084080065304a02480ee080179b027120802a24219c00120800c89002ef880900c7b48007a0804b77001d0c800a01ac4002180805c0900041081d80804e050170a0804e080d15d0001a480181c920c00c832302c00d801dfec003010bcac00049c0fb400380803dab00061c80521fb28800620837bb900032c800c0806b95000884803a0348a80018039c18006630a164008a13ccc8010408096c100cbf080600800b5705bc10808e080114508dd7482300801e4d015f2c8192080169f09329083340c43f800aa0907640076956118005c0249100010080017f277110804816e1800026080139100b60c804c080cd490038dc80540800427080089b0047ad0014,
  0x82bb1d0001c480761113c000600800097080015d1a9e81000e0805cbf0270a4800c0344fc002402ef04008a0800fd3080ef080341800007895f088048080013955fea880660803979018b94800e080490d042370801601e744002c03a30c00be084e113000090801e08028f70342cc80720de390007e6ed4a400720800049114510809c080cd5b0043c8801a06a0cc0082a00aa0009e28210401c8081b11f0000ec821c0802ec30032e48060080022d0c81a481900f43bc00080803dc1003ff4807202ad58000c68c05000224c0b9c00180805c47000ad4802613f0100082080019900b9648012039b2800c087d9f800bc080127303047082b6d867a4006014a15c000c080012504b30c8012080011b034c9880361e4d04008008018b3024e14801808001c908002f500c0f50082080003b05cbc880ec180000b606fd0805a08482ef0000648076c8a570004a0813069001cc4805a,
  0x80227f0276dc8070b4872401c808001b701985480b40472bc0014080017f080036d00dc7d001008001eb606f9c80300800ef93b687480140811083001a8c8034d3dd3c002408002d7011b5c806608000ef0127688006035d9c0036020bb00050948d3000ac0800fb30f10c88038080574700192881060801273003f3c8008a82ec4003a01cba8002408030a9000e70801801f62000c808002ef5147f08354043b980076080290500426c81283aefc400f608009fd00fdc080f408002512b88b8805a081b77b0001bc8038083dce1000064800c3981ac000a8ddba800382b8d58005a0811ccf0009dc80ca0801bd7036510822a0650b4001c0a57ec003c22f11c007a0802c93001c7881443eb370000c1ab14800645d56100012099744001ec76a70003e0800b9b00ab04810c081be6500059483c271f22800043d06b0006838c0e000ba,
  0x800859003940800a09d86c003208004b101b8a88006082baab000514808a0801d87015958805a33a5440004080132d000f9c8230080b8cd00b1ac80e808002e3011c7c80a40ca47400dc09a115500000c82fa0800e570038b881fe08abcdf0000b480500db77c0046080091d171f608050080015100de808030080ac450060a08024cf6ad8000412b2b0002c08003d703c268802e0808d0b005ff48036082d3590003908006080018d030c0c804a0800eed00707080581c8ae000fe081933f00127480cc0f9ab40096cb3f200126080062b0436cc807830d63c0028a3ce840042080007108001eb023c71001e37ec6c0096639f18001e080a3e7002a848032080052900489881a49a814000ba080029304ba6c83603ec69c00400620c4001e0807aa5008e50804871b8c0002613e9a4001c9b81c4003608023a704cfb08024026e08002a0804a7d02580c8042087d3a10000308002,
  0x8005f322037480380801381001cfc807008519ef00039c8044080a3310005b480400800c071489d480e62569a000b80800cb31a68b0800ca7122804e03625f8001e058284007e08005e7112e608032080f9cd002af480f61000053034c1080181c4de000300807d9f00d88080160800a490064bc80180537fc002408011390f7e6c8008022afc00120800761023ac88048198d78009408014e7047a908014080082788ffb8804e08001c90514c4801e080088378ad3080724f7d9400601d0194000c026174007c0804d1b0073a4800e08015410032e0802e080d9eb000ccc8006c9dd58003208001073124dc801835af4400be080146b001e18815c080128f00a8f085e406b738006408004a3005be0801e0801b23001af480660db5b8004e03cce4000c08081b3002fac80200813fcd00025c802808019c717edc4801aca26a000040800061082428803208005110733c4804e080021d00ab08800c,
  0x80479900bdf4807c02c88c001e0800d4f2daff883360804bcb000b9481760987e0002208003b900699c804e06bd00003e5c806c002808007450036b480120815175001950800e0a71a40042080041903e030800a3bc4b400022a2b880028080335b003df8801204527c0050080d5ef00076c80de0800a97001cb8808808000e5080010104ca5900388265580012067bf4003a08000e3062430840a0ae56c052e700000277155ac00a43bb4c001e8b92f0000c0802b69000948804208002a1077ea4801a08085b70018a0809408018eb0060488008099c28000428ff20000e0803dc9000ac48010607eb4005401eabc00380fbd640024071f5c00220a2540001e080e2ff0030cc8042c765000044080059573a648804caa7720000ebd48d4017219ad6000a2080011900e31c803208014b108b628800a0b65bc003e3862180052,
  0x804a890010748014080cd1f0003bc807e1ee5700004068c280050080079d7a33d88030080037100a208804811e9b80042080011b0d8d94806403359400c2222218017a08f7d0300001481dada4f20000408002dd17e458808c034540000a080ce65000444804a0440d800100800191080064700f649000c04812000480e2050005a4a34e4009208005a70232488324080025108899081c0080f5fb0000f0801204f82400380a1c2400460800449043590801208006fb002c34801a0807159005ae880ac08004fd01266080200f9f200012026b9c000408017e100144c80a803777c004e08002c51a25488062084a94b00007c807c064b84002408087710044f482be08005d5009588800e05b7bc00060800053080087103f7a1001e0d75dc000c5af284014208008f50f274882ea08cb04006c08043370003948024080111501a8fc8018080084116966480043ad67c0038,
  0x8005ab014ee080180800ffb03f3f0800ebf29c4001c080618b01a8ec80680590e4008a03c308001e085e7a100005c804e080015d01d420800402902802fc08003732f25e081ea610e84003e6514900120080024b169d5083a8060500001008143e10010e0804e09dced300000c801820aa140008080147100727480120800f0d0b75e080340802f27030f4880082a34580016080076108201480bc0854f3700005c800a080064d003db0801402afe80088079128001e14be24003808000f11d6bcc800a08000890551b880807077280042c04a6c0006081be170000c88052122214003808619ab00002c80600801583001a2481080836dc700031c811a0800239583e508070081374b003090822808008a507d3a0801208007bb081ce480322f8c480030080d9730002f880040800a390114f0805a08021f50645548096080004308000650579310168080015d080065500c3c1009001aee002e80801b55115d10801e,
  0x25ad4001e0801a3f0074c8804202f534009a3a2120000646e3fc043e192fa801ec15cd80002608c0f13000014803008041e700074c8024101674007e463430000c120628001023b0c8006e2b3174000a0803cbf00c94880981944e8002205079c000608004d50582788044080016f00a3a0801e0800bb786bad4800a6f4470000208001cf008c8c80280808c990039e48002b3799800880803acd010d288014080037101678080464f85040098124e2c001c08011450af86c85360800b3f09b7e080ca2905d40054080c1ff00315c807e023598004a080904300086c82080844fc3000414808ca817240016080006720df008020080076199254080460800c2500270c801a08030a301d000800408028bd000d6880660803f6700096c8026081458d0030e0808e449d9c00564f904800041134f000680803517082fc0800c080207d004fd88004,
  0x579fc0072077760000c0800407006d38802a3f21e4004e080049d0045d8800c0817041001200800c0800445006af8805608148d500026c800c08006b902d9348034500a9c001201fde8001208008e144091c8002082f665000130800c0800509029e1880180800515034c28804c09081c100003080780800e2f316f20804a08013bb054ea480ca49144800306c03a80096a0755c009c22a43c0062073090010c55bd38002c080064dc0f280806008007db010540809a28ebf4008c0d15840082080013901cd70812646f02c001a0802287002f908286080021d517854837e0ea438002408000a701f4a0805c2d14d800060804b850032ec8078100124000a0800269031c988024080637d01ef308042708dd4002008000c50d9eac80c40801d9900462c802004487c005825862400500800dcd007ec480421102f00072a56cdc000605b3400036,
  0x389d100046b2c9d4000208093190052008060080002508000f19589410034080027708007eb009af900260214e4000c1000059082634802801dc4c002408099d70001d4801808221d10000cc80fc01e0e4006808070e5003824802208003b38f3fa08030044ac0000802f4b000600b9d10000408089cf0002b880240800053332d60801a05998400583051cc00ea080050b088cf88602034724005a9ac09000365bd75c000608021d7015bf880763e4da4001a2a8428003a08039a1000a4480d208002830180008048080017508003a900ed91001456acf8004c08005e70294f08002086ce3900016c80641ab05c001e0800f5300235880600800e6b006258809c2015d0002c080a88f00099880340803a5b001b30808c080102b08c6688072080804b00cdcc801008007e100bf04808608025270420588102c7abc4035a0801d4b0eb73080ea08062ad00da3c844a0e0548004c080062b0f26108006,
  0x80334100eb5c800e02cb40000c081da3b0000c8803408013270228c08012080094d001a7c80800801b4f000a94805e080006108000a39ac321001a036fbc00d20820167000b38807e0800455028e14814a0801f5100c54880960838eb500068c80d27d850800645b03e000240800b1118bc5880aa052e2c000a2ce6b0004e0801f0d13e75c800c080116f02d7bc80440801f67003bd4800408164750002ac80240804193006c6c80720897c00060024f00019a08005ad006fd483fc08000a70c31e48070084178b0001a48014029af4004608000ef061440807808008bf334b9080266ad38c0016080038f0043088014080eb5b0007d08034638ef8003c210630001402b9b80048080d20d0001a883e40356b0000448871800180801ff31488788024bd6510006e02890c001c9222cc0066081a26f00009080242bc668002a0801a351254fc80c808031d5003e3c821a080038b03c2d08200,
  0xb299900076ab7b6c000254524002b2080013301bf448046d53db00072490b0c000838ac44007e01a4e000720804c79000314811a08006cd08007d3003509003a080085904ed5c800c0a6630f00000c812608119ed000c9080685641a000166f97ec0014084950b00037c802447f14400dc0800c11632ff480c2b4fea8010c0e44b000200807d3b0151f08022052884002a1e8d1800020a2484002408014cb102f9480902073040012246c3800fa0800ae52af60c804811f4b4003811d02c0018083f90b000074832208016c32b72208072024e7c00180800b93007c448084046cd40030080230b028644801402108c0058080089b007cec80ea08002dd037d58819a021eec03d008002f50188948032397880001e4a0aec001c080cc89002a3c801e080049d619f50801a0806155003f64803c0802cef000ddc805808134c30000cc800c,
  0x75e04000208078a1012da8801008010510038588056080566b0127f480240e52f4011207ec90004e0806c65001944803c0801241002fac805a0800c070046988012080044901539c808a0c5910002c81a4f80006036d34002821858c000e081bdf70012e08010139c800060081fca30009c080ae08108f500081c8020080025917e814812c1ac0fc0246022ac000b42f1698058e08001b135fca4800a2fd498003c0800acf001dd0801a05a26c00220800d1f014148806c209be00042080541101662c800c29232c000c080049d03b0f48006993120003608001c100dd1c80600800e1d013a04802008009c7018524801c046d1c004208005cf349848800e0816b950006ac800a080362301fd28802004c5b800120ddda4001e236f080016080014b08001e7025d65000c08001eb00c894800608031430004c8801e1751dc0050080411501c1fc80464390500020,
  0x85e0a9000158803a08022b700804c80b608002956f5758801c08006fb24e4c08002080263f03017c802e08001a307e36080c0acf86000d40614c8021a0803ffd00105c81386b4f9c013a0826a0020a08009fd0108748094049c74000e6175480084080058f08006530038c10090080283d01fe2080042eb9a8001a52c73c005208000290bcac0801e18720c001e0808d5f0017e8806e8e0774001c0803e2f02f37c819408059e90097b4807e644e30000a08090170018fc80c001a1e4004e08436a90002a0811a0809ef90019148026080556700296080480800e09040f108064121998000c080b4c7000150809202820400069116c0001e0802a8b0043b48072194c60000c080ecb90007a8814e08008ad0159fc8428034654027c081680d0000a480100800805dc9efc803c080028700bd2480500834fab00035c800a0803347029658801e303504000ccac734001e080011901d058804e,
  0x252cc001402345c00223fd8780050080038f37d5588034082be730000f080083cdf60004829a13000a008000ef0149108044080618b000788861208000df2a0ac4810208000b50d1f60807008000610e64c0804808009ef00273080d8056b800012c95b74000202c8a80064529d10002c0261c80004516c90009008001153e6e50801a64c4240072080228501320880100b43d80072080006502391c801a08009770188c081301c7ca0004e076ee4000c52538400020877b4500008880420800239041d5c803408aaa40006080058103519080500c2c50004c08119330002888162083e93300015c81760801ea1000ae880d00800685003408848601f854005012fc74000a629478000e3b413c003002335c000c0cc2247000004804608003df095b98800816d2a800dc7a6e800098a738d000e8082c69f0001808014,
  0x15067c01f20802ccb00452082ec08036af004998800c0802a970122d080060a22a3700000c801e15dff8000e0cf5a4004c0801d750bd4148036059598022408024cd00a3c0803a082445d0001ec8156123ea00102041d6c005c0800f471844bc80121009c0001e01d69c001055ab5c003c0cc00c000608009f7009f6080320800b3f05bdec803c03beac001808004c7025ffc804e31475800a26cdda4007e080167503c668816209e2fc04980838b0f000104800a08024c5000ff080a208029ab00836480060694200006081e39b0003b48006080006108000df5a6a690012080019113475480140800f29000fd4802a0800b9b06e34881a20a9ecc001a0800a611155b0800407b8e8004a057c5c00106a10dc00060d2108001408007c301cf00801808007c9015fd0800a083cb410002c480600aa70c000e080089f018020801e75a07c00beb016a80042,
  0x8419030002e88054128070006c9cea7801680ba88800c63e1684002c04f62401020800a8103ec60802808013d502c01082fc0aad0800ee0a5c9c0008082830d0001cc8048028844002e080055d1ed740800e3a7b3c00280801a870062dc803209354490000108030207d30003c081bf3700020880046543f00090080059f0137108002c1c99c01bc08000d35173c4808a0360a000161197e4015208005db00ead0820e0800115020a0c804208040db027ff080540800fbb1585f8804a08059d101c6ac80840813e6d003cc480289d7034000608021e502571080780806ceb0009608048080457d00f75080442e2f98023a080025102f9cc808e080143b0042a8805c0800fd303488080f60e2d240096080080501f3d8805e08007ed00cccc8008080037761a9fc8028080083f008f94802a0658680012080673f00162c802a08004bd39d380806808019930db070804c08042890003d880aa,
  0x80c64100093080500d00d0002e0842c40050911f54004008059ff0036e48018a8cb1c009c070fec00440815c8f00013481e034fb14009c2d7534015a390b5800fe0e9dac015a0801ab9040c388038362978000c17096000300409c001cc080006d08001990507a90066022cbc01140382a400500388540052c1d8b0007a0800a61001c7c800c081246d00030480dc3d5bac00260800139080015d01f161004e0804c0d00044c8070075a5c00080de38c00408e7e7400a8080099b0158f48120081b451000ec482ba01f7b000465cb4ac00321cefa0001809079e1000010805808104e7000780800e0808c890001e4800a08000c108006cd013a710050077710007e08000e908001390860ed003008a74c00de0b3df8014e062fdc0050083c0dd00004c814a0804c6700141880547fcbe000fa080c89500027c80e00bddcc006a,
  0x803701006018800203da440046098da8004eb1eff400eada9a4801c842538800a809d463b00001881145f9b80030208023630653bc80363f84d0001608002bd00594c80080be51c0028080042701293c800e6657f8008402c0e000e2080016f01368c80c808008bdc9e8ac8138ce0c9c016e1748c0003408016251f3d5880140369700034124ba80066080022d02a0b4801858464c00aa080dfc7000598820a0574f4000a08009050b53b0801e080021d02b3a480021280b0002e080f40d00027c8014029164008e0823e550000f08122080002506160c80de02dd1001ba08045a3004c8c8024080d8290001a480a808ed8e900005480140800d2b5ae3cc805e93d9800204080166f01ecd8805608000b51e384480e401b974002eb06a1800ae1ada140048356d24004208025970009d88026080a69300073c801008000a708000e301a4e5001e,
  0x80b1b90016fc800408002ab035ea4805608000fb0800107251151000a0c2ab4002c0832dfb0007fc811a080024b05b6d0800a08006a3463df4804e0cf0000066080083f4e4134811a0802cb3025500807808033a300b7f080380890aa3000020803c0800ffb001fa88066028fb40028084fe7900003c8062133c78001008110bd000738803623b524001a08029690872d88090030158000a08613250000cc800e01b6680016080446500975c82a60dcbc00138080240b037890800e05519c0072080c839000290806c02aa58012606f3d4039608002d704dc0080060801f990021c48070058d7c00126a54b00060081784b0003f0806e08132050000bc80be080235105ad68800e0800167080037300dfb5003c08163250011ec8046d9d35800060321b4002608ae607000020808a080475100c88c80e80b1ce40038219c2c00720800ceb001528802a0d43a4002e08023a7080ef880120820c2f0000fc8066,
  0x80085f001b2c80180beb4c00040668ac006c080004317c154802a0813ddb002f70800688dcc40038425e9c00be1bee98004e142af4003c0987b400620804d6b002e40809a08004fd5263ec800609e700004e036e1c00ce0804969005ff881780800cfb037a288134093fe67000010802408002b302e4d880120802ec1006b3c804e095d080022301cbc00720800647018fc0809c0801b05017b088038cb0278023e225ef401b6024b1001c40871261000038807603ee14000608059e900231080ba08029d70226d48008081ca5300019c80240801e4f006df4802484a87c0010080004308000c70b9155006c0843e850003e4807a13c130021c080ce2f000118812a0809da90073ec800cbf906400621abc28003c080bc990093508018701ae000460805c6f0059ac83c23811300012100274007008004256e7984803c03d2b4000803009400c0,
  0x47e80001e022d040060081295b0001ec800e083305f0000988046084171100006c80489882fc005a080029536ffa8802c3ba140002a080076d00b3ec801e08012790057d08054086cfbf000068801e24615400424fd4b8002842a7e8008c026b60000c0b5e3800064f7c140048a8846400480826f350001e480d025e39c050408011833595ec8288c84b3400aa083b3d70000b0808a416eb4001604e7b0000c081ab130004f8809c08005d1078f00804a03697c004027600c003808006410084ec801c1865c400080808ba9004c548036ad5f58004e68d80c0012120458003ad547940002c5279000c60cae14010e0808fef0007d881f00806b57001128807408007610dd4a08174023dc8002e0802ce1007c44800e088bc0300004080240ff778006a4e885c001a0801e130133d083420ca6653000004803c,
  0x109a6800a80804159027cb8810cc859e0000608078d3000c0c8024019f140020080198105a1c480c608007f7151d00807c170a1800ae08000b508006490216b5009c26976c02ae0a3e0800161b47c4002089872c004208001a301ae78809a08004cd007b2480140801741005774801c589e24000603931800a40802ab909c4c080764c011c02a6080180700c498803e080660700080c800c0c81440048104044024c021bd4003a08001750cc2b8805026978800347dc910006608016d9002dfc8392435be0000a020394000ea687d00010080009d044190803208025930c7bf4800c3c652c00220e0610004e62c2740008081c91f00010480965915c800300a91f77000008802a0800c6d2fcaec801201fb20013c0809d5b0032588014863180003a080b0410001ec8204080017f2917bc824e0815d310007e8801e5df37400d6,
  0x80336700117080ea080016f0b2884802c08002091cb61c80281986cc0134080227300418c80be080642b006bd080bc08009a992be588036081610500072480ba0873f6700003881da0801b7f00497c808a0800c0b057df081422e89540006080025f008460805c0573c800164b2acc00800800095162fec805208087770131588030080004308001670d2ac9002a08086e90004bc80380a183c01ec11d58c00220e077800140802afb000bf080cc04a48801863ead94000c080010d08001eb0203b500040810a330004bc80ae2eda90003c086c5650000a880420800e9b00645c803008f8e39000024801a08000e335830080640800b998c839880360800551351354802aa0e97800565d77bc028e06f370002e1d048400480800e3500cd2c804e020aa8001e080ff7f003ffc82c008698470001ac804e0800139035cb08046510eac004e79c368003e0803e2f0046ac805a080d4930014d8801c56acc0005c,
  0x85161300003080ba080062b112494814a08004195df43881860809de70014948090083829f0006b48002080014b0492c8802a5cecb4006a1e8490032401eaf800325d2d7400a82108cc003c0c1f34003c08003fb010f7c80180805f7700340480241000047a29f7c804e01a41000185934a000b2383cf400120801ac904e0d8808c08002b300ea80800c0808851002be8800c1b5d7000ac0800cf7732df880720a8476b00000c802011b4bc003011509c03ca11a420000e01b9ac001208029a105cda080285f4c90001e08013ed00f384802a08000a704ecc0808414293800600ab6a802848a96b000100800dfd510bd0801408006110df1d880700801381057318800c,
]

theorem S0 : RSFrame.seg 52999972000000 52999972997596 0x410400000110500114000114100000414410014410104114410000114414014504104504504014510404510404504504010114404100400114510514104500010514500014114510514404514510104514514414514104504404000510504410504514010514114004414510100504514010514514114414114510504514400510510514514414115515505554455555555514555554554505555555514155555554514555555515155555514155511114515554515514555514554515555505554514555455114554555554515555554515555555514555554155514115415544554515555515514555554554554555115515144554555555514515555515514514515154155554555554555555555515504555554555555555555554555514155555545555515545555555555555555555555555555555555555555555555555551555555555555555555555555555555555555515555555555555555555555555555555555545555555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999971991808 0x0 D0 7585 = true := by decide +kernel

theorem F : RSFrame.finOK 52999972000000 52999973000000 52999972997596 0x410400000110500114000114100000414410014410104114410000114414014504104504504014510404510404504504010114404100400114510514104500010514500014114510514404514510104514514414514104504404000510504410504514010514114004414510100504514010514514114414114510504514400510510514514414115515505554455555555514555554554505555555514155555554514555555515155555514155511114515554515514555514554515555505554514555455114554555554515555554515555555514555554155514115415544554515555515514555554554554555115515144554555555514515555515514514515154155554555554555555555515504555554555555555555554555514155555545555515545555555555555555555555555555555555555555555555555551555555555555555555555555555555555555515555555555555555555555555555555555545555555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999972 * 1000000 ≤ n → n < 52999973 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999972000000 52999971991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999972 <= b) (hhi : b < 52999973) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999972 52999973 RSData.cov b hb hlo hhi
