-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999912
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:38.142347+00:00
-- url     : https://prove2.me/submissions/13b32f71-83d9-4348-b538-eef86df3c549

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999912. Every even n in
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
  0x1c674002c08003fb00383c800403156c003c78d11c0002075d0000220800445040c14805008041930143a4801c0800ac13f0b7c80fc2d485400062214600014080207d079d38805a05d82c001c09b6fef00000c80143d90e4002e0800493007ea881526c478c00e40e2edc05d608052c900a97080c408008e1004f3880180731e800ae0800e1d00e64c803e10000350800059095ce100340fde18008408027550eaff080240804e0b006a6880320861ac300008c802a0800043323b708082260454003009e3040014080035b02905480400807bf100122480084ea45c0064983b8c00127b2118002c01db300022080041b053c1c8068080564b010ae4804c08000c104ac1c80380800cbb0013b4801c0808fb900018c801a0800175025b8880062305ac00220801e95008d48802a25a454003024d41c00380800e7d05e7bc800a2336400030080026b01e7209634,
  0x8000e3080013301b1690026080035900d7e480100800269b2da3c804a0801c1300c7a8805a081ca4700166481c808ae28700002c8010080341900147c808a080015b305d3080aa0817bcf000aac80a00800f07023ff484220399b801a80aa2980014421f40001e0383cc004e08010c9002758802404c1e000460882d350000848060a871640006080011902cad880840800b23011f4080740806fe30003688028025e4800368f5e0c006c0800a49423024804eb6c0e802540f5e000060080031d0dffc0802a01fb8c0010080943f000444800603e6400006082ea330000b480140a2446b00001480300907b4006608000c508005950271a101b6678a3c055e025d3800240800de50d4a708004042a9800020804dd70083b4802e0228a800120c4134002a080444500be50802a0801b05020424805a0999e2300001883626ed52c000a080047f0b48d080021f6c9c0016080388f0084008012,
  0x4e26800f05730980012642904003a0865ef3000030800612a10400605a13ec002608269770001588024061510001c08004a90040f88152b2044400280821f4003e411328002a041aa400b4354214001c08016db013d3480606b813400180834a6b00006c805a0800139018b708044080008399e0088034080ab73004e00807e0800d03126e0480cc080172700690c82220801acf05dd38826642c10c001e080022d8d4c6080240c50d800ac0801c3d07f080801808000298cef5080260bcfbc00667201d802d009534801d208c33400088df53c000c08d773b000014801cac337400787bf5040006366be800320807ebb0008bc80060773f800160802b4f01c44c802a0bbdb800062927dc003c64a67c00180800355004c5c8062100002b39ff108048080044905f0e0800608000e308001f71b306500765501880150,
  0x34bafc001e080184d26db808166081222f00345c80e6082445d0001488010025b180014659ba0005408098f90105f8801608028db00ede4805405b7c400f008009c7002a84808607e6380022080017506ce4c8012080b01b008d90804a1ffce400be01efc0001a04b76c0028080b25b003ffc8044032f54000c5fef4c0072085b5801b408009ef7d46f083020800b2d05ae24802208120b3000108803c080060d003e708006192594003208768d90000a080d60800065036d1480680c51615000004809a1a98b0009808001e70956c0810c332a78000c0313b0009208005ad04ee6c8012080078b01e568802208029f300e964804e080073711d43881ec45f21000020845ff70000348024080055d01ee24802803735c003008415c100018c8050080c8db00368c800c08004810153ec803ca644ec00c00a2eb400ca08007550034b081220a8af403e808005c90026f480da,
  0x315c0c001a3c9e000024036da8004608000bf08001511038e5002a0813c79000ee8809854132800040800d85005160801a08042550004e48022080006b080006d096a09001808018c7001ed8818608568c01e232fa98019008046b1001638828ab811d400280800b15027534802608002a10444c8805208d512d0000248014082dec009408004e17f3ee4802408c3d5d000084803e636e6000220a4997100000c80800800c9d0065bc80e80f327c004a0336e8003c01cb80001608014e3010b6c802a08000350c7800800c080022300712881f874c748002a08e65c000808096a100952c808208003730256b0801e080008335fc3480982afdb4000a080006b080030110a4f100181a69a00044399cc800ba080012500e8b4814e98b60801e0080007102710881147c89600038080606b000b5080d208062db021524800a6240d801040832155000590802408011e70381f88090080ba790001e88006,
  0x2cd180020080346d0228f880a80bb2c800e256badc00e674e4a8004e080340105531c8094a9536c000c080546b011acc801a08ade8002a08412af0000dc805e0801ab11409b880540802f290008d0819a08011270010dc82aa0828715000078813a080007102f414804602170800729b9b44003608b448b000048802408aea8500009080540807e91001d588014085a9d10000808048168df0006a0803121001f2c800e0800f0d1d5000809a08030c70402b4800212b2b800128a61e400400811d77000a2c80a8080098fb6be6c81c4083a39100007c81aa043b5802700805f27021b6884381708880016080b807000444801a081285d0002088054036aa000360bf22930000048040080569b001434804e081ea57000078800c8a120000200803a5101244080100800aab10b8a080120800b890103bc8042080107b0422b88078080395b0007c8803c0800bdd08ae10809608000ef080061f0281ad0012080035f0771c08006,
  0x800a9700acb080b461d50801dc08027af00065080c6080597502ca6480e408024af001c8480ee08005031911c08050080127d01fca080040844ce9000048800c08000251a6a0080d808000df0800175044d9100362fbe3c008032bd54002408008698b252481061f97d00050c12d7000ee705f8400ec08023c902c62481c60802b8d002af0803824094000ee08002cf08003ad01bdbd0138080181300cfb480180808740002081650100154080280802eeb000c30802c0802b3100ecf880540e9ab00016080107903159c81fe080013d01fab880120a9023100000c8098082ea9300008c81a4080002508004d5083d4d0046080025f029d608002081264900028c801e0801d950063208006080109d57b02482220800e2f006df082260801c2b0208bc80ea080008306b550809c18124800120b69ac0020c641ec00420800d1f008890804808000e30799c0803a081f5e30005dc804a032eb80012081770d0006ac80100800125013b0c805008150f100028c80be,
  0x800199019e84804a080003d2962b8c02a08180ef000524803c096ecc00300807a05000c74803a024978001277bb6c0024080183b00104480086148e4002854d37400020800fd1002498816608015c1000c3c841c080349d0066ec802e08001613b4c78801804768800502a23d8001c027bd00032172bd400100e41a40050c10954001008000b3c36d148026080041bda12c0807e080142f000bb4800a08016130030f082dc08002573d33f88186080119b11b4948206080492b0070a0800618616c004008743b700002480b60808015004178801208a28770000ac8046ba0078001e5ac7bc002492d1ec00087d9da4001c0358a4005cb5e79c01c210e850000a37290c00240ba0b4009808031b1000e24805a0800b2900b630801c0802ae300292880020ab89c001e0801145104618805e688554001e0d77000056080029500a15481a2,
  0x8006a3003660806e080c25300053c80966f1f58010c081e1bb0009c0836c3f6ac800060801acf0008ac800808b01c004c0ff53400c20807859001ab08088080083f0038a0803808018c726a430800408001f31ad108806204ac74000608de380016a9b564001408075d10038a48052571e60002601d164003a0803dab003ba0826c08fe7801180eab88005a080d29d000bac80140815c4100310c80460800da3068df0800202678c001808d705700002c8012082f48f000878804e08417a700008c805a08014330013d88040081b14f001ed88038080048100d9a880180800c2f00cbd88076080040903e5ec82c601c2b0017808018df00ba008074dab238002e062dcc000e08002a1dd51e080060800b7b00157c801608000710800115052f39009608012290015fc806c090470500003c802008001cd007fdc8028087ce91000084808408aa01d000084816e0801181000e10824809766000ea08001b1036a948028,
  0x20a7e4001c147a4400120809575007b1880720802f8300077480301b82bc0054080d56700108c82ae08002dd005b9080720800f9500dcf4801204e758002e080015101b5648092262418004c0805ae50158108044080831b006a7880100800a57003ca880300806371000a688060085094500013881a05e406800e23000003b0d4ac814c6348ec0012080009512cb68814e08010910017c4800608013452b200080484ea8300060223050001e4ded94004a08061c9000b2080460802173000cfc821e080016103177880360802e25000a9480cc0d8224012c085e89b00007c80a80847a830001cc805a0800d69007328800408005cb09dbf080a808000710be260803008000bf01ef008068064b70006402f0b8001e01effc006e0879e43000070819826d7600210082a137000500802808000c708001fd17ba11003c2e0d88003c2b1c40000c03ab78007e0822963000234803c08003e5024d14802a,
  0xc0cf403ea4cff7800400376f8000236199c00280811cff00021c80680801549003754801008011e7035e44800c0800977026ea4801a06bf18000a080044303b304801e0804229014cb8803eca0bd40040080024b58ca34805408052c7017a54819a0a1f80000abdbc040050ad0344003c04e97c02c2beb1b0001a66c344007037a10c027e2047c001f60453b400da0801d7109cfe080be08059e90021fc803e0800773011b28800602b01c00060491900064080006d134bf880600805855000618806e08aabcf00008c80b8080017b080035900e67d001819b1a4000c0b313c002008000bf02260c804210ce5000460803661025d4c801e08013f909c91880720832d590005948042098700009208df3401087f90340516427660000a06ab6c002608f1a410000408018028150001c0802ba900331880de08168490008dc8014,
  0x41478c005c080177700691480160437e800240d5330002008006ad003d9083660802ec30266ec804008007130034d480620800083022d60c00a080363101641c8050d486ac00a0c55e0c014601f420016c080158f001bd8803c01a3d00006082914d000bdc80d8082942f00009c80080973f4028c080020b01e5c480361500c0000c08011a5025e1880365dd3bc005019861c0018080016102590c8024082f9a500067480b80800ec300aecc81fa081daeb0002c08108444910001e083a00d00056c8010080051700f81c8068081f13b00183480162f7ee8008405a1500020080352d026a50807840ca20002e08009a90b3c0480fe01d3c8004e0800083059854801008003fd019524800c087acdb00003c8086068de8016c0823797000450800c08001cf01fba8804e08032a70032f4807209a592500001882d620a38400061d52c0007808002cf0241b08014080a83b001f78804e,
  0x8aa58100001c804c0800b990095ac801208006d900219085c4080be9f000a388036080187100b574800208003d71151f88010021408000c08009350053408020023b000024332bd800040802221016f5080440804c7f015ad8802a080139300128c801c4c37ac007e0800fa30283e080200800da30ed260800a13e084004808d129100002480140879dcf00002c800a0800f6b001c80802608082330036ec803608685450000388042361294001c081b4250005348020a05c44002893885c00f00800101010194802c0bf104020204c8c00020080138b274700801207fb4c002a08d47801da080b269000544806a08003d1014a00808002d100003601fd14031808c180500009480281f8bf400263833d8004c0871b75000030800c085dd6f000168800c1f2300004e080a4d1000a8c817c19ea4c00a0080040904c11c8050080077314b93c800c080085f076684802e1ecee8001e,
  0x15fd24000408006110c5acc8060086e6b700003c800c080bcf300467480480801525018c6c807e080004f089760802c060f9800a62565fc00780353f40096080018d0203a0802c4ecda8016e0807277000c44837e6d82f000fa02043c001e0808a190010808068084b0430002b08066080239501070c80b80800329019704802c0807d030036f481083da5c4000c080009d0203ec805808001c10811a4805c0802fb30242a480602af83c00587815b400180800b29009834801e080db55000b10806633f6b40008930c440010081136b0028bc803c08002b303c0cc802407926c00781ddbc400ae0800071118e18809008025010168488030080092b001ba8803608036050006248036080035b006f308036c3dbcc006201ee6000460800af17d733c800c042ef400241ea5840006081d131000e588006147abc007821ae6c000c074994003c26592c0038,
  0x80010101b334800c07a29c00480814d5500032c8066427dd80184080293f00bbb0848e080360705327c801e0899cd900006880068b5b5c00cc084366f0002fc800484aa7c002a024cd800080a38880096093271300001c801c3f915c00360234a8010812c1f8000608052ab0035c4803808009c7114784800c10474c00103a29b4005c0801aad00409c803008063b30006d4803608347000ac0808f450033488080080139101ab188028084b35300004880140800a21004ac080101cc0e0002a0ebf8c003e0801fff007c90825608021c7000ec482a6084b0c7000198812e08029ab00db4c801e8b6dc0001815e63000120b4acc003a1c5a98007a080166f0089ec8322498e4000145ce7c80022020f34003804a084001e166f580028080bac1000288807e080114500146480d40815161000c04816e080dc510001588052080010d597d748014,
  0x80026b7b80fc80100804c570150fc805a0800e3b01ab50800819c3c00198954bb002080800047033900808008008e194c600817408005cb04fa38803401d7f0004ec4971c0018080028352440c806c061d3400500800fa10416bc80160e8a40000e01c054001806f62c00880800655006d8c805a10000b50684f0800e11fd44017e08030850008b8801a0837c430002bc803609f3319000008806a0800fa714cdb4808c484f54007c15e7b400ead2f6c0000e02344400420870271000160808e0a107c02340996b4d00000c81220806d39016a188058080c047000378800c5f33d0020408002cf08005c900cbe900e60cce0c00305340740010051474003208510a1000178804e51fac4000c081354d00065c80100800ed500189c807a0813297000c1080dc080076102b4b8815c085e57d0001e081200205e0001a3f83a400580bc1e400200ce4940018,
  0x8006791b709c801205f698003402ec200080440ce0008ecec82c00e6080535d00282880a0166f9803360800257017fdc83e001abac00040800aa9a0932c801a5373d0004e0816ecd000124801c0802eb700173480440802975001d5c8018081d2ed00047c819646cf98005408ab7000120800191023424802a1083d8001a22fb2c000c080be9300a03c8028080013d3bce8c808a080cabb0082f88002080a7d1003214802265f1000018065250005608009d90174ac813e9f854800e40fa460037c08037a3062ad8823c080618b000d10800a08001eb007b9c803608000a3080048106d5f1000208010bb005dac8004338c94001208001074d60408014080085db685688058057828002c028bd000b408043bd0005f88040027c48005408002dd080059300900100480535b000300800161024b10806e040414010c0800083037a648170293834005408a71b900002c82b8,
  0x6a41c057e46d018000608001150b237c800408b5d3f00005480440801a2d00f1848066044920003c14e658002e08037c904b38480121deb1800200806d3f0061a8801613a07c006608021f501df70801a020a4400700e2584002a1fca280042080775f01458c800e0800287007ef88018080177702076880a26f3164002a0800b2900196081027cbbcc0018080e683004004806a7aa2880180071c58008a083f9bb0002f48026080074b0a7be8806603e2fc0124080d5350018e4812c080221b000f24844a6bd0d8000608001b70cf2ac801a08014d503dc18803a08087f70004d4808a08002090800419006f91002603563c00220803a2b01a2e0805c081a5cd0000e880120ef66c002a0893a8b00007080060f607c0012084e1030001008016080002b230d0c8026a4fff80042080d745000374809c0800dc900975480300230bc0048080051700841c803c46c15c003c,
  0x3ca910000c0f5248001c02d960003e08004eb06115480240805035003e8c802e08020ef03c900800e4419a40082080353b02eaa080240243780050051ea8010208010a3003cac801c060aa40002757228000a0bd39c00300b44ec00140813e010001048078081f46300026c8034080033503bba4809808510a7000214807c08000fb080017b00e79d001e0800265179d60803c023fb8005602d14c006c080189b1263c4820e05dd08027808003590171388372080097708c0e480780bd49400160e67780012055e0c000ca4820c0024110454003c08002b356582480540855cc009c080008b0dc974807807cefc00840e399400623703c0001e0800f43578a8c800c814cc4001608030df0020408042080045d003bc480305d8604001a080b9ef000748805a01fb7c0072053d10002a051a540292082357b001278814a,
  0x138a00006a0800293080062300891d000c08011a108874c801e4178e800082f0fa8028e080060d00c3d481900250d401fa0454e8004e6a7b6c0006076910001205ee1c006a154a58000c0450600050080026b33914080480800bfb01339080dc0800dff21292880840815d85000b7080c60801ddb00c1bc834a18c89000040b44f80084080478701b6c080cc08d97f30000188026105c64000a16a0e8002608018f505fec48004081e1cd000084802c080044526a80c82aa0899b80048083221b000138810402cd70003c089f39d000038802a08023e300f4e48030081ad310000d480163a4a780030133d5800083af6d8005408000e308001af01b04100120801ef70348948042080298702c878801e39406c002808797ff0000fc801e080c101005c7080b0081a3b100025080960800209012e2c805e0800685005538802a05c1fc02e816f9d4006c081413d00024c854e,
  0x8000c71aecd080221204ec0006080107344ebc0804a08007513c03bc801208003f512150880280806df7003d3880a808000431b7038806e17668c020a2f0a9801d20955381000024821672acf80362022544002230d020000824095000228669f4000e03ee3000160802a830c399c803c08001a500f474801208009ad0038e880380af088003008100c1005be880640809b9f00a1d08084080072700754881d608005770086fc8006379f10000a080a795000ec480140b4a64004e0800623010808802a08002cf0155cc801808137110005fc804c0800305d43ba480860800ae78540b08040ba61b000600802d890a2270801a0801ba700143c8250080c457005874823606227000dc080083f035b68823a08121a500015c808c0815fa30021bc806403feac002a08007373d94108018081d201000a80801a0804c55002a94802808016d90530348002080afcf000278800c08a13e100002080d8490bb00018,
  0x73bdc001e032ae80076080038b1e24cc80440801e4d02576c80062028c80030080ac1500bb288058080009d626538801494f930001e83e03c002208005f31a50b0802608011a70071b4802a080082300e05080dc80f298000e0801af30066f4800608005d103e1b080600801f01000d7080de3318ec0058708a1400020801c3316aba0804e08027ef0054c480520800509062220806e0806179000b148228492a4c00782c7adc0004989e2c000e0807e6b013160808a0803a2b01bf1c810e08013ed0176b081bcc0a8f8005873c7e80020082790b0007b880a00802e7f00580880060801867006504800c0805f57000a44805008008cb0241f48028080038f1bb4cc8048026de401080801ad72005d483980831d8d000314827c1f5ca400061000097018ce0800a1da72c0018080930b00393c80120c63a8001e0506ac004e080001308006df154aa1004a4f83740028080005908007cf02ab1d0056,
  0x8000e5028d208040080e8db001e6080a40268e8002494de3000f03599b0006008001192f35f08052088c39b0000848020c25624005e0800655024b70804808052450120c0804a0836f8b0002cc8022080283d00b3e880180844959000108802a08074410035dc83ce080033bcd6ad8839a0772a4002c08237e50000c4802e080100f0023a0800c0248280048082218003008c1d2100001880120800029143b748020049844002a3104e0001e244c0c00060804b43010a688102080048b058784800c60025c000c08002bd8e4714800c0807b1700146c801c385b9c003008043eb030e1c804e0800e3b3d9ab8803c52ede002ee080242900291c800206dd80004008001b1225300801208002514b53dc803e0804445016660810c0800eef001de88008998f68003c32e9c000ac02d9480204083421d000060816e08188c300018c82100801499003e648002080019903e2a0801005dfc0003e,
  0x530330001228ce94002408024af001034809c7910cc04eac8266800486393a8001e080040701f5b4801803c7ec007a18ed68003408001eb080080f00a9210012080077302dfb4800e08018e5001f6080540425c8003c02b7c0002a06a5040192080010d080017f16fc49002a4212ac00d8080050304656480a208003a1026c8080c008051a3001600803c0e3e48000a1d1d8c00427b29100080dc7dd000281271a0000ca736b80048082179f000c48802408031c70005d0804208000e5245ba4809e0800cf7151f708028054ae00042080095502a05480ba0809c9700166881aa08004fd2a662480da0a35e002bc13a6b8017629320c000a68164800241bafe000f60803ff10033e4800e080107917571880700800c9d003408809811e418002e0302c4002031665400ca08363230000488020b0e5680028519b880074,
  0x800e7d3763bc803c12df5c02300b8fe40016053ef800784a3c88003c0800115d9c560800804fa3002680801b470154808008080012501c870800c02544800180801613056908802807291800d408000590800061235eb1017406e008008205430c00f234e9e0004c080254b067368804e0800665cdccbc8020080060700742c8034080a5cb00525c80620800eef05c6c08030080715f0002e08054080894d002758806a08010c103ff6c801a190610011e77e3a4013e081e9df0004988360116a78002608000a7015cd4c0d60800241080024b009541027e0803c0d00f7c48042082e8490001c0800c0972193000028801e68c7ac001e0804b65000550802808002e704f92080c0080009708000e5ac99e10012764f9400261c1ef00004b920680114434c40002a080055d00684c8030080d4f50001448038080274d00e53c80280806d61004734800e080017500a090800c08007c333e7588030080090500b7388024,
  0x5aa68000961a144403c08135c4001a01fea000540ba178001c0805e0700084080600804e95006600800e01eed400522b4040011431e0480156041184001e082ee2500075081a6cba3c400d208d4afb000040801c08c709d00001880b020fa38000c0802e6f02c470805a088eadb000064802a0863869000128804e1cc9c400521b3c48005c080095f25d1d080e208003ad004ca480140801a4d063f74801e226168004848c84800160d0bb40030802fa4000c1c61040074595f24001c080040900785480b09cb54c006008012bf0a5c44803c081061f000dac802a06f548005a2745c4004c08001a508002f502015500060800dc7002f1080183a1be000983bfbf0007c0806fb50051a880ba08000a308001395fc725007a080bbc90003d080e408001a5016e6881b00803d2d002d98813c0804135000b708018d53b4000442bf5980076,
  0x800397004e5c83c04b1d9c00280807ef7000e4c8018080049d46e414803c0800943101e44800608005cf02abe88036bb36ec002c081357f00389c801608007130dae08810292d74400aa2d103001e401fc38002a0800e8f007b3c818c0800167048abc800e0801e01023d808012029b9c0058080022da208dc805419ad9c000e080e2190019e88004046b600146109f54001e5057d80082044a54007a0802f4b003ca0803652706c001c0801d7100126c8006081ab8b00039080329899fc005208105f1001158840a0803b8901015c818408003fd00be748002027e3800240801a5102440081cc099138003248dbf400ac08200b300036c81326e73d8015008087cb000498800e06a864003c0813ab700019c801655ab68000808011a7285d78804009e478001a0805f99001a74802ac5747000280800617278580805c0298780030081662b00048880f4,
  0x1aed4000c08077cf000dd4800e0808d010010a880cc0801583001000800c0802239003db8803408000c10af380800208054610012f480d608070910076b080240801e49021978807e26a9e4006608013ed0015c081340804b2501ad888126061a5c011e13fbf0002c08005c929550881440804307030970815626555c020208001d3767c40821c08005fb006fa8802c080bed9000290802408020e300a228802e06a4dc000208065ff00e708802408049370214c08022d7c7e4003208039a7032038801c0800ddb0fd0208030080042500a680802a08001f301df4c800c08000df09675c8048080010f05f1fc8216076698021e0800c77001aa4800428590c00067ab2780030403488002c0494f00060055cf000600800cc70e6a70805a025b4c000a184c08006e0800449977c5c805403734c004c080062b003b1c801a080353b01f1a8800c1ae420001e08019db0174348012082bf0d00014080d2,
  0x292d04000e4f3348001e0800aed01ad44804ea5517000306d3fd00004081be8f000468802408000530954c0803c0800dfd0402188084b66f4000020fd7e400be0800907002c40800e04d3cc00ac0312cc00262fab800006c260e40316080da7d000fd881b8158258001e08012af08831c82742047ec002408157a5002244804861632c005c41d704017a08031f702acb080640801faf00b298807808110690011588020083109d0001888010100001d0e79a8802c0f3dc0008a03e6fc0108092104300001c801c08000671d826c805a06c810007a3da9d4017a0bcf680048080077906be4880420f77ec006c23c86c0130080220903bf7c82223b4dc8018808d51800120800ffd03f7e4802e08007d348f048800608068450012fc804e080004709ae008284085154b000038810e32a4ac004e08004cd009c4080220802f810a857c8018,
  0xc3b8000580800b3f004f50802635d8240018696afc000a06a740000e0800cc70114ec805a0812701004490800637f81402b0b4a764000608000df87f1c8809c08006a10be740802608024d9017f748034080647500c3fc84fa08100b7000d28803c1ed8a0018a16170c001401c04c002408054a900131c8006392db000100801c81007710801408003fd06fd88800c07d5d0002a2ac9640004080022d3f16ec806808007eb001f3c80240803871004e14806a0a8888003c08170770007508026715b7c004c03473400240afefc005a3aa2b0002407e88800a8110628002a080e6ad00362480c008246290000cc80620b482003ca08004bd296ea480a40800dab00185c81b608a0c4b00003883ee083184700009c803609533770000308006556e0c00420801b7f016740801e02a63c01160800713246da880060812e7700016480220213a80012,
  0xc6bf4000c089f359000084803c080091d08afb480423f54300008080ffa90054a0801808160730011f08006271c04001608018b30009d8802c1c96a0008a080227500365c801008038b700a0bc81744b4e0c01d4080079f041b44801864b0240032035e780006021254001e080b6e1000e00800a08025cd0007d4803824095c00420b754800963ddaec000a1213f800140807e79006ef08072080253d00ebfc80360801d69005bc0801008009890ed1e080f608000250c17dc800e0800463023f18800604135c00660407c000300800a57daeee0801808019ab009e30807e02aa6c002a08103cd00566080b408006792a8e7883ac08a26cd000060822813fe3002b8080047f0e8260800c172cc8000208020ff0012ec808a044270001008005030052b0808419255800de080316d01d49c803801d48c000c0801eef001c8480e40804973001e74805408008e100bec4802a,
  0x8002dd2ea5e08036082993b0005c4802412717c0030080281301545c827001f10402fa08000a72298a881aa080f1a5001a7c803608003df011ec8802636025c00060890deb000020807003e940000e047d140096080033b0800727007fb90010080018d08005950093a900360353c4011c0800bdd00f55c8088080425b003e7c80e60810f0700030880240800607018470801608c6157000084801a0803f41009af0804c02347800f60800287008cdc8002080b28b005768802a15847c00120db250003a17d48c003608009250080108026080042529329c80240804e9b0038fc8054088112700001c807e0800c3103bfa880ac03da40005ca71fb802c208029bf00ebd4801e413bf80068252ce8000c0228a000100f2940009e080059503dcf4803c08122530002ec809609e4e00040b1dc20053444cb08001e080273700078c8050095cfc0010080088308f91c80680808d5b00074c8094,
  0x83c49300006c82960b09c8001201fc54009008349390000ac800a139fe0008a080003516632c80020a184800ac83bc500068080413b0003a08034080006512fe58805c0801357005c008088083e623000090800e080009d08000df1e9305003ca4e3b4004e0813c990008c0802a08011d7254a94808208002e300c888800208009f507beb480400800115080012505367d01ec45647400660803f67004bc08038645970000c095007f00002880180800f5b00cba8804c08001d304cd1080b608a69b100002c824c05920400be080077302067081b215fa9401680c57d4007208091c100f81880220803ee705b314800608001850257e88048080800f00070880980a89c8000604a5b4001029c01c00c20e49c800a211eedc000a080023b3267c08044d60778008408082b1000cd080f008b3fb30000508016a03a0400260802593006568807008046e5006a98804e19e4d40012080130d12c858800c,
  0x107b18009c082535700014080160fe07c0012080004308000b303bf1100aa082941f0005148004081739b0002dc8018071364004a03f830004c080197900c7c880020476bc00e8156e4c01dc0800cf101725481560806ef9011a8081f208167ef00059c800c0808e250002e480400800abd228e1c83d423056c006a08009c70c9018801e0800239120714800e1fe350001e0ef654001c080047f009b7c80240818247002574805a0800edb082bc0803c038208004229685c0038988d8400480802c2304c0b4804c2e5624003c0800e1d0095f4805461692c001e08a4ca10000308062082368d00017c8054549ea4001c032c7c002a080008b0a8438801808023b10086288072bfbd3400742300e400a008015291321a481aa0876885000108801a086237b00008c80040352a4000e181fd000780802a8b01e20080ba11aa64004e080290500139082260800977018f548060,
  0x800025071700800208000e94c3784810601c3b00068080099b3fab20820a09b79400280800a7500d7dc80544ce66c00300810cd500333c80aa080006d02dce0801208bcfff000014802812c8ac0030820704006604614000482d3870001a2aa3e4008ed52460008c09ebd8033408016e5003de08012080139f05ab1c800e0810f790003a08096330b740034080d21f005cac80362e2c60008c08e82950000388144080015d16b380806c080025100e3a88028080038b38ce0880544da0f000b08914d0001c0b3a18001e83ba340018082250500026480320804b85000388804e11f33c000a0800757da1678800cc24780004e08fae8f00003c801408bf22b00001480a20801a7b001a9883f002a9b80034023610015c0800aa9001d8881f808044830015a880260801181027ae4803c0823c6b00016c803a0cc8d0000c080187702d7c8801201e834000e,
  0x511bc0012080019907c9e081762b849c002a45a0a0006008008cb01f5e086e2080059300ad64801208015910344b8802a08019fd09291c801e2692f8000c1c5b70005a01afc40018080240b002154802a0800233063a38800e080c7ff000b24801c0800a930018fc80b6080015101c35880780822aa70004e880061c681c002a07adf8009c085dd210001d0801808023f3096e20800c0811cdb002e88801008049d30003488012080609d00090c8002080903b001b80805e1591ec009005d6fc001a0dcfd000180802011059cc0801003b76001320800313080035900b2d502482495cc012a081bb810000a883f2080a6c9000d7c8066083792b00077880060401b40004080655f004a6480560800f2959a4e88022080962f00048c80249a04ac00267c4e7000d2080093501b05c800c080166f0a1f54801c08000c708dc3c8078080c99d00075c80382074f4006008d7d6d000014807c1a1e1c0042,
  0x22967800040800371227550803e134f84003008087cb00212c80242c96cc0076080109101146081100863da5000080801e7381f400242143640022024dc8004a07e3f4002a14b6300022050634001a21fef8001c0239a0000c04c338000208034ff00d0948006b46868002e0808dd9002b74803c1e81b400120810097000600802a08009ad077f948080d8ea4400d804963c01181681140110756ee4039a0806b41000cd881b63ddb1400140804dfb000d348030080291100072480960807861000508803c0711e000a00800313005a6080aaa16dc400a00800e7100255c80b608002ef010ea08084080eb31000748800636afcc0004080e4a900216c800c101d0c00080923f83000034801c08002655b980c801e08017230009d880020800ce3008fa4800a176af00038d53da0002a579464002a090838003a,
  0x2b890000e07147c002222fcb0000c0800f9506c6d8800e06fc7400b276f878006c848be0004a08046e500386c806a08000e332e5d8802612178c00060809373001760808808016eb2ba43080b4435918000e17752400424540e800360800d3f0324d4802408983c00040802a0100339c80da080130700675880069f3cac005e0801e130aa2b0806e080cb63000484805a0801d4b142400847a0897f5700001c81da08005cbc630f881020b60bc003a08004810040e08018215d30003814ddc000a60800da30d278c8026080263f05db9880061b9e6c0040035a3c008c0800565a7ddb48076080092f007e18801227945c00cc0805f5d0097ec807a065468000403402000062dd794000808006d3029d4480340800133044b2c808c1b00f40196265f98026a09ed3c048e0800137080067900bde9003a1993ec002608002c52319288018,
  0x30a3800080800c250b4668805406e240000a0801f4900150c804e0800061058470804e0856fa500003c804412f5e40130080062b05f48484fe18f33000aa080373f03b45c801e080038f0e6c8080300294e0000623b33c0006080b66f0001b8800a81243c000e080240b01be78803a0805fa1024894802482cf2c000208029a1019208804825eda800a80801e95075a5880700801fbb004398806c08000a7412f80800e0800287005aec801c08011fb0022bc803808000e50800101060a9d0066080032b6265108028509e20003e09b60c001c080434f032ab48018ddd444003801ab1c00360781a0000608006470247ac802a06d18000c014200000f4045408007459a2f000300800f533e67108046032b5c0038085b1c90000348186084dad10002d8803c0800f4d0e8b108304d4a37802ba080092f003ea4814e13c72800480216780018080468d0011b88084,
  0x80007108001373b8a2d00ba08013ff001250811e0801253002454807a0801d99016a2081140800a67001b6881da01d47400826e6e80000c25e37800540800e35057b40800c3b620800020263e4001c08017a5000bf4806605cd6001ac047b58000c072e50002401f82800065a524c0010053c6400e6105b3001060801ec101158c84a40800d8702edc4801208001b701681880ce367eac006070bebc00400802b6900366c80301e7a6400020800b9b0059088096080133703cd3c818a080010d5b51c880ba1731b4002c032ac400161b3f00000e0801b4f005c0c802408122e70001f4806c0f932c00701c8fcc00264334180010390a3800140802afb0577f08046083304100018c803c346eb401520800cbb6914a880a808003a1028d48803c068920000c0800043080004f121cd900587aaeb80338080033d080035b00602900460872cb90001d48012,
  0x801e010035f88012089138d000104803003f58c001608007f701597880020809da900d7d4802430458c0018028d44016846bddc00ee08006830459c0821608041cb0029ac816e0800f4d0e81e8822e6cc504001a0702580054080007116c780803c08001250387b880820803127016dac80383dcdd4014e081ffab000cd8801e0813c7b00018c8014528f34000c177a64001271d1b80036081212500142c800c048f7c003c25ca54005a0804d1b004aa8801808038050021b880040462f000927018c4005415ab8c005a08013d90016f0801e5aa0cc008274c4f0003c9d4448003e12fbbc004e084ad1f0000e0805808016db1b63908008041b600054113048001e0825d2f0007c4814808005fb0788ac80a408018d7002504801c0801933187a4c80240802351000d8c803216a840002808023d5070b3081e008079d9018e10812e8f175400a8,
  0x1158cc004237a010004e0804f2501302c806c08000a3080016f2c1b7d005a0800623002b9880a208000ef027474803c0811f3300453c80bc5937ec01560817b3100090880e402012000fad79844012c0804c0f006324800e0800e5700347880ee0810c67000c8480240c0624008c31cfb40004080074fab8e74803e047b4800460800c0700d5b48078080a9870002648060694c2c0002105b48010202cf9c001c0a02e0100000c801808003351035548020081ec310010dc805a0802717037aa880ea01d9a4055008007d312ad1c80981ef49c00a242ebf00066080079d0072ac80100800347004e0c802a7102b00074080a30100021880460800d5501722c801e077e80001e034884002402928c00ba08055e70073c88044031c00007c080036d01c6c8802a097b2400365959f80066080010f31e174802a218e080012258b7c008a0800133061d70802c,
  0x801459001f4480de08b920017643f4bc000a080112d19b7e0802c0800f951d5208800c0800f47001310800a0801c8b04f3bc8068763dfc002808006659ae3e482fc0413e40388080048b01e63c80021a7df0005e54552c000c107d54004a08009a91d250880400281e8003e080009d107e1c803608022a30017e080e4041318008808086e9001bd8800e080012500e5b4808a081b36b00011880521b764400480800065080014b0716350006bd1398001402e45000280805dd3000960802a057714002a080be250013c8808c080110b001f60803c0802a97000b988150395ff802580564c802e801d848004c0800e0904a010803e080016f08003fd036db500b408029e3001bf481c208004cf007e0880ac08017b3174c308044080eac50045c880283f3a380032046f9c002808008f900a14c8008d638dc0012d417900004080088002a0800d692e4b74807e0800071038b088012,
  0x800e6b00a3d480a40813927000bbc801c0805e2100689482420399e0000c094ae87000038804208327310000bc803c0803491048124805e080009708002a1027cf10006080263b002934800c080006503af5c806c408474002008004c1480fbc803c0800347bd93a480b805763c00ae0801faf00bf10800e08025e10007048010a2a95c002c40b8ec03e404bfd400c008003f10283ac8034086ca8d0000e4802a081f2e50000d88012080089f250e6c801e01f1b8001a0800c0700e8dc80043036fc0024091824013808130cf0026348066026a18036c08000a33b3f40800e0800acf00667c80b408afd45000094805808034c90455c4804408000c502ed8c80180862ffb0000748010080a3af0011c4803835042c004c080085d0e63ac8008c0b794000c054e0c001890f96400760800be110594880140800d1f013b4080f0081ec470001608016080300d0027b4808a2c262001022ec23c00328c8ef800ee,
  0x52bee400ae08188830021f8809c080024110b49081c60b6c1c001208d2d09000060808c080349d000a18804889ce58000608008bd00cb0c803408005bf005e2c8038081aa67001e4c8028080061719607480f622ee2800f6080018d08ed64802a080692f000c78802622a81c006c190ae4007e0817e45000148800408004cd06fb10801e166fec00c208104bd00043080c403472801760802875001ce4834e0800bb9002de0802e04abec026c08251e900007c802808002a1005bbc80ae520980006610a4b400662ebf18006c080019103aa7080b61c7fa4000a0808be10001b0809208411c001608036e9006cc08008050dd0000c08028810608d880460800ad9239844800e080062b00817080280807b350128a0801a0802b8d000a3c803017ed6c002ac4fce800e8533da8005a059544000c03fc0c02580807ef100fa5c83081d7dc400ae080363b015e80802e,
  0xc9e50004e080a9eb0068148064080025f176b74804a06f118000c08047dd000620805e08808f700015c801802c1fc004408008ad1c78fc817a3dcd3802da89c06400d81af40c049a1cd66000e201b38400500bf5c4003c0800907531784803c0801ca500109480160800469636960800c087d845000048801203564c001812948c002c0800a2129f36c8006080022d01b6108028102f000018080003d06d2f08014080238f001dc88016080079f6ee07480021c5e68001c023640002093fe000058024db0008c63d5f8002a08006f7aa6b34800a08004b1af9b90803e0d7a94005a080351d0163608196081a8f900021c81f8078dbc001808004eb018e0480060703f8000808002bd1d5b9880840800fd100cbb080220801d7d00df44800e07c850009c080057704650880220ae51c006c025b8400b40802159004d1c80aa1f2d40010e,
  0x383dd8006c05a6f0005a1060d4004845be8c00420801f3900769887ee0807cf70037648004080566b0007d4804a0287b000900800551020750800c09d1179000008801c0861043000060802408be71d0000188014080467f02f5f0800c021db800304c51780004a211d0003057f7b0008605a75400220800133080017f020f41014011bc40003c0b7a78002293de840014189a7c0010080156b11cff480568c2090000465131800b40220e0001a27461c004e051550004e08009ef154ba4810ccabe340032607ad802f8080963d0002b8812c080051b00b5b0818c080060d0d9ab8806008004190183a8800c08017e900c6008050cf0a60006603a244003c0a6dbc02800801fbb002dfc8096082fb550005d080264f30640012100013904e98080160801d9f00098480140800f29002e9c80240800dc7246d6c80de0cee78003c,
  0xa87c98001e02f5d4005a0805afd02c3e8806c0706e00032067a3c049008001d3cd314c8008030b84002254dae8006e023bdc004c065d0c03d4080078b1b1324806a080dd7d0009a88014020390001208004cf004814803a082159f000168802a08000f10d2cb480421ed740007805b2f00098704ea0001e10fedc004008055b700078c801a1285900040080083f005310807408670fd0001b8801608019db0489b4801e08025190069608050ab1cc0000a099e0400141601ec002a030490004608c8bc00e0054afc028015584402340800259677f34815203cd48006c080026b00a300800c0a5c58003001bfb800401000013827bc880440800be913e9808084c32bd80060048088000c08001d30f65e0813808005bf00e990804608970c007e08000530f6b88801e080028d00b274803833ef2c000a,
  0x8cdd9c0118080079f00224480a408d10c00420801dc5000d18800c080195b00118080ca046374009e08003552012508136080160700443481040800edb009b8c801608000292f6df08006316c740036129798004e08001bb02097c81580b87dc300000480a60800be1536100803608031db00087c802c1fb5540042080099b473198800408002a10978f08014035008004c0800e2106a4d0804e930714012219eef002b8692aa0036c080021db6a4e8800a17e5b40026041a58002ea577640006364b00004e08a6f8500006c80987f23ac01c8080688701cafc802208036d10004e0808608008dd004b7480160797e8003c080014b08002cf01bd51003c41de58000c02eaa0005c086456700015880120805b3d00d12c8030080a0ab00463c801608021e9132498809c0800829525780800c080063d43a8c8806c08029ed000990801408061090025488084100003b08000670a2ee1000a080078d00e7548072,
  0x5fb2c800645db3700074575bb8001007852800080800a6101a378801608026f500d1c4801808010a52ca6fc801208003050747d88026025774003c2002c4000a0cdaa0002a06a1f4001208004c70d801880500319e8000c080098518019080100800337016ef0800c0803bc304e228802cdae1e0001e0800e8f02ca5c80220884c73000120802a086622700003c801e02f49001040800905002b4881720801655001e3c80684c9664016c084ec2f00014485cc082e87100050c805a01cfd0003c0801f8503fb9880280801f4b00100880120806db100821480548402f4000828396400100800293144fe480140800269007f7c8018087fc2b00016c80460802e25001848802a0790ec0030159eac007e080010d0189a8801808005e7004d8880262a9dc400303ef9140024361e940060092edc01600c4b8401fa0800773088640804201d96c0054,
  0x8007c9002740805a080092f01d11c802e35d570018c03979800680807fcf0002188016080010d080010f0597cd00080831dc900013480040804d33041bd48024080285b00255c80b481d08c00500806f4d000a54803608027e3000838803a0808db5000654803001aa9c00c83b439401060805083000ac8825a62b9dc000c0a880c002208000df0bc26880b60d3fcc006474942400b65bc918010c080085103ca5081380800805004f20825408180130002788010709578003208051e30046c4800408212e900051c8006080163300ace080b008007b5002f80804008000a3cd86008056b822fc00224392f0007808005950031e080260809a4b005c54801208007eb0050f0805806e100007e080668b00a0448024141d74003207d66800fc0802beb001ee080300800175d77d0080820212dc006e2798e00012081c9d90000bc867675d2f0037a08064ab002fcc801e0802c390007608024,
  0x831f0d0004ac803605e838001808006830461a8803c0801a0502a230800c0e9618004008002bd0560588096080001f080005314808d029409d5cc005a031d70038009a7491000010802e0803b5f007b0c803e080405d00680880600833ae100017880180800065682b28803a080c98f001824800804c79c00f6081d50f00021880240804b5901b490801603303c02ee127458001e021fcc00741074ec004208007ed04dc80803c0801d4b00086880400338e80042080bedb0010ec804a0808cad000310802a082199700008c80e408034c90019f4801019c41c00ce1d1d4800940800dc700ced0809008000834d7bd0801e06f1a4024c08010fd084f6c8126080089b09c8d080560801efd006284802a0801a510099d0805a08019c7001f34803c080035f47906c802a080031d006c108018080006504798080241a9b28006c024b2000460803cbf0014ac800208011a700d870806c0805d6d000308812008008f904733880fc,
  0x8000133fa74c802408004b102dce480080801b91010514800a1cdc4000a2084554b00003c83ba01b58800a4512ec000180511700010081c3030003f08066130fec001e0806f7900025880a42482a0005e0984ec500000c80140800eb10559f4801e08001a308002a1010c01000a080e1250002ac80021387d8009608007094e9ea480345d0d1401a00808cc5003b84800412b2d400386fd21c006608001af0f5690811a080682d0028ac8138080d04f00011c804267f0480040046a88006c0803c53008eb0801a0257cc004001aa2400e40320640186080052f02ce98806e08362ff00076c80e408002cf01091c81b408023a7027c9c804408271210002cc803a031ec000140953f800160447fc002a0258480024234ab0007208039b3000ad4809208b2225000028805403cb60007e0a31fc1000014819c0453cc0198d0f494002a0804adb000c788002,
  0x85a7c00080815c65000644805a0c8098001c0a8660002008001c10cbae080b40801633001a0880701a8638001404e4f0001832e6c0000c0514780004080084138e860804e7eabcc001a08144130014b0801ed73fa4004608187ed001d58800e0b8c6400847a9c740040080e80700048c82de42d5b8002a080006d17828c813c3224f400c2118298004e08010c1073fcc81aa01ac7801f80800527049f8881e609a82c002e359a90007808020e302ee608054066a68000c080013308003a10376e1000e080082100218c80040c83f4002adbe4a80018324e2800364e3924002a080003b08000e50502f900020806b270017cc806009c38c01bc5d9d24023a029918007e8973ac004005b32c008a378b88000c0809ebf003ba0805608006df011bb4802218d2300042080114728a0948018080027707d04c8048,
  0x80e7df00119880240378d0003c4016780054d0e250009c061978007c080004f08001c103db0100202015c001a41c6df8003408003c70077708038b3eb2000ca080136d00740480660800a3100c54080022c9b3c004c0d2e4c006c080035f00f324801e0956a0f000030800e1b950c0066080016108001d301f7a9002e0956dc014a08000d308002cf03478902a80805e1b000fc880d21cf034021c1077640246be4900002808001330174f0807e0801df9003e4c806e0a0aa8b00000880cc34bec0003a7071b4000c04cbfc000c7cdf4c001e0805b0f014ca0801408034970018c8801e0499ac00286d067400aa08003cb0602f8800408002e7b0f7f08048080079f037140804e085cbbd00008480d808006a30bfc1c800608007790190c880500803029005bb8804ea0c3840136082512900024081b028000059aa3a0824c086e6410000a882b809d3080012084f74d000054800c,
  0x1afb8005a08004071fd8bc80020802047001570800a02060400381421e4004602a2400032a9645400220c6c4800423d78ec00180801e2b0f5cac800803a304001e13d558002204863c011408002f50328d4802c080959b0009a4813c1edaac00aa15650802da0825dbd0001a481380800e950f2a3c83787109940012080016f028c508072080febd00087c807e0bf97000323e88ec001807c00c000c631b34005a0cd7b00012021b540028089bfef000084806208022f70006b8822001c698001809664db000018806e080eb01001a3c807001e1a4004408010390032d48072084f5070000408030ab1760005e0f5034001215378000140802f6f0071a880c408035dd002130801e12dd6400320803d37049c908070054ab005dcd972680020082cb070002188024080068301765080061feee40036,
  0x3553c8005a3ca1ac001e5ea86800600751c800ec49f7c0018a08036e901215c8140043cdc04ec1930cc006662540800be13d90400480b5fbc006002577c0002db13e80004080024b0299d0803c0800649022ea880141457f000041acf580036080031d005124805a08001e7014b08800208025bd0cf89c80300801ad5006a1c80420800617003b808010080033d005ee08044556ca80042059584001025e3cc001213b57000ba115be4004a103a9800120800c77004f4c80047780a40030246e6405b4b6a9dc03e4030fbc00180801115000ed4800c080139f0018148094082ef7900027c802608013670680b0800c16ad88004608610c000623aae000864fb124001004bdbc001a089bb210000808010080003506d1a0803c080085f01bbe88044047de0001009f3c0009c,
  0x822d410001bc807aa7d7a800e4080042700b42080160800a39053a0c8288080254f0151a48416080202700dd08801808030230012f880240801619006580800a0802d3b012fe480a408005110502cc80a2080010d2206a0801e08042190015f4803c200f6c006605e5a00094101f58004808002ef01f4588006080018d00fe3480549349a40020080019934606c8064036324001e0801bbf0064b0803209944c0096080259d0af4e080241dd418003408022e10946508080080319900901080965015a4038e08004277da7f8809008915d3000048838c08759830000708168702620006c125408000a08152c90000b480b408006f7017afc801e2a07b0000c47cf88000208e930300002c805811226c00240804f19008f6480020921ca5000028801c448bc0000e3eb244001c08018c709e214801e0803c0d0078f080081d09600072081315d0000c4800a0813e8f000eb880d408000d35b6000801c,
  0x80c509000554801e0800dc929b7188018030e780030080033708006ad009d59005a32f44c007c0806c350007ec81e0080023b00c1ec821682f56001fa08e938d00005c807e080273500aaf0801c9e48b800ec223be000940802737012fa880120848fbf0001a4801e0801645219648803c080092f103920800c08026f5009468803e08001b1034f0480401fbf9c002c0805d6500313c8034080024104839c800e578ed0000c028f280058042a38000208340ed000064805a02111002a00a6f07d00001084c206061c014408a20eb00001c801c10000490e7ec4805608008bf133b80800a092304005406a9740002aa0440000608045c701c6c480280801c1902d1a4802c084ff40004810b34007e0c37c801441bca80002a0fc51c000808059f50053b4804c081dca5001b2480240800f070b870480545ed784003c08002a50066cc8096285e7000cc08050b7021eb8801e,
  0x37a48006008a7d2b00002880a00c0738000e4572c402ee136f30001c08069f70006a8802408005510bddb0802a2739cc0018080f40300342c800e38881000821ce30c00020de96801b008043eb006f28808a081f2770001548016128d78005a01bc840024632fac00240b2f44002c0800bdd1579c480040948beb00000c803008000fb080023912e815001e0805e45000708802cbc4010000608006bb02667480360ffe48001c0801aa70092a080483742b000061c97c400181aff4c00060881b63000078801809e7b73000018807808001bb01c78880f008063c1000fa8868a4e64ec0018080378d04a85c801a0c14b00082ce1eac000c023b2c005c191f6c001c080025908003cb00c2c5000e5b500800400801d8701a17880861fd5cc0048080017f08001df01586d004c0809d610015cc800c0d01ac007a080121f029ee88012080052f005e848060,
  0x54ca7402c60934e8001010b3a80012639d74000c080016708001cf029c65004a43df08000c08062d500307080280800a3d6f0cc080020dfc340160994f14016e027060002a0991140074207544007e18d9d800b209c76e700000c800c07ece4000e08008cb00829080ca0806d25013d9480c8080014b898514816c0800209121eb480388f1efc00280420cc003e17a488006c08000bf13ed408348080050bd5089080648df108004808117f70001088002081ab9f000b6c802e0524b8000208003cb00ed8c805a080854b000a40803a080332505e95c80e00807af5001a9c80a608055a90003c080a2c215f401dc0800827211f0480245bbeb400280835a1f00006c80060800fbb2a71a0803208002ef03131c802208498f700004880ea0342e4007e162918002601c18c0034086eddd00006c803c01f494007439b534003c09775c03ba,
  0x80215f003e5881680800a7b2698c881880424a802440815145001ad0802a080038b005874803808001b12b870c800408307c10008f480261279e800480807225018ab880640800b3f0c39c0803202287400220806251000b58801a0802ac50140848064080b65f00051c8006d50ed000c203493c000406b9ac00d4080b9ef00a9c480ee100002f2467808050080028100986082c808018371b2010805008025cf02431080300b723000100802669012f3080260807a930007b4801c60fdec005a2878c80026286a74005a0802cdb00e19882040473f000b208011a100d20c828a037d6800109ec9b8002a0800ac1012a5c801863695400260800e95002888804ea3645c00a2035e88003a0805c87000ce480de085a7070001f8805608025e1023d8c80161582e001f2075c54008608000b30723108016080089b02ac84802622c04800420800b2d07a30c80f6084412b0000f88112,
  0x81e63d000804806608004630bfb80804a080049d037a6c806c0c72727000004806418f654002a08f7d770000188024082b1f50000f080b40800565017868806c02db100084080010703fb88802602b89401441e671c02b808001390fd2ec80f00800c2f349954800a08000e901b3908024bae6e800920801f9d00139c8094084dda9000264802a0801e8900dae8800e4f0444008a0803a2b000e4880280806c2b0157688042081b9fd0000848174080006b08001390f88a5000c0802f050703a480480801e2f01f47c802408039bf00227480180802d1f00a8248024070a94001874dad400380800f2502c54c803a0814c81000360802a08034d3057c9c806e093cb000fa02c8bc00c29f3598004c080146f15216080f806f470002a04a43403400382ec000208afea3000058800408756dd000090805a250644001808ba82100009c8134080024b0a486c8078040a9c001608032770022c8800c5461b0009c,
  0x41f354002408048470014a480160800c89284970800c080835d011da8803c100001dd8e580804438a298001e0aa8fc000c080161b09074c802a080035916a57080940803e8101b88880129957b4016208003f10081c08030080020b0130e08014165db8004e030994005a0e8918010c081a19b000b10820c080006b02eaf881c00823f09000078803e0813f550008cc8010080098f00539480b4085d1e5000114803808010af315adc816606a0f8001e08001fd06ceac806c080038b27b154805008003b90087dc80901dc17400780801949001e04800a0801139032b20802c0808af1009d8881783a2ee80050174e780102083186b00004c801c0800a6108df548078487e0c002608046c702f84080de080262709223480760837f33000138801e083019100018c80c20801d7b05ebf8801208a0d403660a96280012050b4c004208006f7273dc081360877f7100006c807272c57000b4080092f188298801e,
  0x81afe30000ac80101ea98c0014088cc2900002c8004dcfbb400382d713c000405d834000208036d10041508028080132703cd2080d4031d38004e08000650e3774800408008e9023d6c80f08ba3ac00b401a244005062827c000a080035b00a548809c231360003e32e5dc011a1d5db0019e04082c02ca0814b850000e084c00fac2000060360fc002c24b2640016080031d035bb0801e08039fb00111c800e08317fb000538800a0807e29004dac8074080496900526c801e080001d08000291b2d8100400800c9d005d00801201b444004208001f7018d6880aa01d554000a18f45000180800455006b408030239e20003e08000fb09619c801c08003c76f61d48186136aa0003c01bdc80014021200003008058f1005f2080f603781401d20823d590004b082c4d9414804527cfe2c001208004cd21ed40800a099951100000c8014,
  0x225b8000a08027e300b0c48006080024b0104e8804a2914c40042a922e000100839e570006c080140ece88001e081562500013c802e080017b01e780801208100c30001bc805a0800e17003f78803c0805d0b00903082cc0800089080010d074d290346080170900de9c80a208fe2ff000048804aaa6abc00a609d1280032080dcb7002d04802e66f0a800320852ea1000334800a04d85000020cbbdcb000004800a05938800080800139c90bf882ec0809f53000210801408005bf003d58804c314970001208080cb0006e4806201c3b8000c08016ed06f670804c080417b0041e8802404251000800811183000770806608000650f1ef4808a08001f30294b0808a080122b0809e4817201c638012c080011500d3e080da58863400ea8ef25802400261b8000c139ac0002a08000c10251bc800c0801c4b0220cc80c40800335006aa480a8080d57700039c821659793001041b60380006,
  0x89a979000090807208009558f2a7c800e8a9250004c6a1fb8002408713ab000030800e0802b3300100c801e0ec588002a0804ea1026b9c800a021b100138080037764ce6083bc5016b8004208109b700119c8012087ac1700008080a0020f4000840859ca10000d8800e0d391c000a083c28003e080128f0439048076d296600222028fd4016e020580002c08003d7017a38802e080011504aed48008080028d0134e48006075b30004e0800151080035f01abad00ac08ced400080c09c210000048012080875b002878809a08000497e2cf4804403ed5c002803498c00f20801d21000a48827c023aa00264080099b004108809c08013bb00c7a080403739200030030fc0000e0804f2500092c806a01a31000a225cbfc00060800611007680800608008db7e1efc803608000350738d88002080564d0008d4809a080e1cb000270803808003f13255a081240805e2d0119e88140,
  0x8000b308001190241f901b8031d0801fc0829327000150805a08069d3002a24801805bdf400740815e350000d481ba0800943046230824294d41c006a0800269017b688030139c68015c0800ce506ca208054599418000e109c24002a08013ff000de8800a08005f300cfe4805c23f63c002e080013900eb20800209d2e43000014802a08078bf0033e8801205b1e4001e082661b0002a880160802c2300912c81464bbad0009a09de0c013208006b90f40088272080c91f00133c800605304802b008005110050588014025de0000a08000c5080015b2f6a9d0038080266f009464800618277000be04ad6c00320800425040ab08012cb9984000a080d9a9003bb88002449ef4001208063f5001eb080a6080f3d700066c801a76ac5000460808acb0079a480320800d1f69da20804008007370242a0801e09abfc00c20234e0008e0800aab1ad2f4816a1097f00304080c3cb0003d8803c,
  0x8db88035c693a0000c6038dac0172080052901e75080d202c34c017a0800ffb0402188014080076100aeb0801c204a3800ae020b14005a08029230045a880da080038b00637480f408002770da31c802410001d300d41c80301a1f2400063565c8000e031fb4002a258398003608666c001808114df00011c80109e3d8400c8284b8401bc080058f0ef5848052080006b080006d22f561023a0cbd5400300865dc100015c8014168034006a088a8e9000030802c08000e5015b98800c080064103c320801e080138700350c80906246940042b5dec000ac034cc8006e4b19fc03183e824c00040802359001164807e0492180014080010d08899080a008129470005d080440800815003c8880160382a4007e0809d2d00564080440839db50001e8807005c6e8003620487c003c08321f10001d4801408650ff000194800608008ef0259408064,
  0x878874002a0805d3d0258f08224d8d1a800b8080033d006af88066080e7f100018c80260311c0000c080274d0007788024ca21a0002808003a10d04d0800e080cfcd000ecc80cc080189d000994802e0803bd7000600805608067bd000c1c801e08000890729e8802807c218006e0800d55005f8c811a5a0388022860981800e408669e30000e0803a0832d3d00012c800e0804577016e1080400801253011310801e080434f000a74803608004090800445007249001408012cd119b40801c0800851003228802a06b7cc013e6669a8003026fe68003602a2940116085fc0001c080dae700742881b0080017b467e6881340ce7400060080060d1e1100800407b94800069406a4008c109e14006a080004315bd0080205197c0002a34567400dc0bd6e4000e08009a900b16880ba0207f400280807957006864802c4fad34006035efdc001c082503300090c8066,
  0x4d2ec0005c0802ea5009d48803a08100730003fc8098080022d144f94810c08012973092c4802a5e6c38001218ca2c000866a30c007208002e3004ee0801601dd3c000e0805ddd00f32880240801e8f00a510802208006bb06693c81ee988130001c301a88002a08003e500900c80300800c730816b480083572b4005a0eb900001809f8fc500001080a2084647b0000ac801c080026b027fe482c6080075100387883a008023dd023028803c080195100555080d47d0ab8003a08000ad12cdd4800809d40c00460e7d6800140474b00010080008903a1d080180801b23010b60805c0800c110bce58809a0708fc004a08000610327a0800c081091b0024b880044f9140001a08b36c0054080143b016a24807c87c0cc0230083f06d000094826e2b2c3000bc1d22380022080b38700072c806c080184d04688480840800107080011503e22d006245c770005a0801fb502b804801c,
  0xe00040020080448f0006748030080014b01edcc800a0e53500114080001f325368c032080c941003d9c80040213840020081fea9001394801850abfc00a008207590000e4802a080037700a48880440800e1d013e10802e0530dc0050080236b00509c807283d1700078083d3f300004082b6418014022270d130000208009430046b48004080d9a50009b4801208017d50d22a080442b13f80036cd3eec00060303e0003c0803b9f00b4288046080003b08006070b39350008373f9c005a0800bb900ee1880f6080020904eb3c8114080043f37459c82ce46e348001a080040f008f4480040cf1ec002c0e156c0034080089f4a04e480603d29e400085814ec0040055f2c001a11d478002a866e9c0472080c1bd001050800c0806dcd000348800c08000df5c088080121202dc00080800139539744802e080008308000fb1e92710038147080002a64cf240076,
  0x8001af01e37882b8028938008cc0fa300066c2b36c001c03c0b400301689cc001a28ba48005a63c2cc005a54ee90003a25497c009608012c135edd0800808014b72101608028530bb0001e080a5d900a44c80fe0800edb0098188378082e2d3000b3880641bc1e00044080159b000c5880760802c0f00060c805c1c51c40076080293f01ce7880501c9e2800d608000bf0afdc480260aac300022032484005a2a6648004408000df09d450805814b68000682e3fd000240800aed0a25a8834027496800ce08005bf0de3ec802807032c001808002f50c6aa480a204660800080824ca9000248826e0c55a4001e0802543022320800e13b0a4001843df5c009c0afb940052033b5800540b2b90002c0616b8008443e1d000462cfb1401d608001af01ffb8809608012fd001e148034,
  0x8043f10050c4806e0d358801549fdd1001aa1e8544013828611c002608007550027808016080273501746c800208581000b20803191007ecc80140800047080082904798d0028080018581d134800e080429d0008d8803c0800a6302a8e0807808071510019d080540800989008308818a2c163c02ee080037111e78880624b9cf4002a08005bf3844c080240800fa3001f78802a08002410f3a8480520803ca7032d00800c01e108001a0812ed7001b4480cc080352d002b54812008b551100001c824a0801e3d0699a8801a0801f3900c7e480100801597034404800210d17000ac02aa68008c054e8000100804c8d0072608036080406d0035f4800609c6a8005c09cb3f700001080a20807ced0001e4805a0389a800287a0088019408000fb080015b01244100b4080024b080035b009059020a080158300260c80d01000065171534803e033ba8000a080006b0800557022d95002a0800f67004d40800c08038e305fda880ba087182d00003c80ae,
  0xa7bd400145510cc002a15b470004e08bb8dd00006480522ce9b0013208000c71b65048218034eec004e0304000030080003d0f83e080541941f800180800ec3011e5880180cb1e800e40817533000230827608018a70154b4822e080ce8f000278801008008ad00a368800607946400843e4d1400480801e07046c5c801824ef7c00a2080051b0a94708054921438001e080008b08000fb055f5d0006ca94a000d40801fe70030c8801203e31400220369300008196240002ab2849400a004bf6c003c080136900135c804208000c501e69080320905d3f000014800c08011d7007b64812a10000c109d2608044b13f08004c4884c001280800dbd046190801e12e1d40064080049d028974814055850c005e8b67700006100003b0d5e1c801235dc000006080298709c5ac80e48bca640050080067f00467c816e080006d08002411fc9f1014e,
  0x8008c3985b2080342069b8002a188b14005a080be21005f70836e03effc011a02b5e0007e0891e6d00008c803c0cc4fc0070a928640042080002f0bb27880b61c21cc001c08004272e170c800608003fd08006bb003be9005a82d5a4004a646e100004080453100274880060d7fc4001496a3dc005e0803c01006078800201cc34006008003010d79248004080458f0009cc80360801d3f002fa0807a155a7c012608c81f500002085140d1b98004208000c7080026b10799542520806e33003b7080300ec790003e08005f33c4324804e08151e50031288016080f04f0025a480080835a650000448016080048bb08e908036884784012c08001990eebfc801a240998007207412c00540801d870010e4806002aa840016080095f00528080207675c000060802d4d000bbc800c4159c4000a080928d0044e88002236e0c0016080380b000fd880ba036dbc003c,
  0x8001cf01eb048012080016700d3508020b7ceb0002208007c936fcb4801e093de030000308036080075581048c8006c958f8001aa08c64000a04083000085fd4c0001608001bb08001c9083a550036080004f0800089040d29003808002a508002f901605900160801c330a4a54802a34b0d8004e0813b950006fc80b0202804021c11840c0018a18264013608028f7000af8804e43542c006e0800a1300c0d0804e13d64400520801a93000a50801808085db005b808018080080f142b3080900800049080011505445100f20d660c006c1d16ac042c08007d30bd22c802a08097370002488016034f740024191964004e0972ba100001880180685c8000276fff400b806cef400c8081b3d900160c82a009aa75b000014800403633c006008019150069b48054095d84001e1407480068080188500095880703af458000e3e4ee40004379cd4002a08001c1048f3080c8,
  0x40af64004a082af25000700800604d18c00280800a6f014544802c46c204000408d79090000848006080108500fc48801a08002ef03346c801c080021d18c45c804435780c014803588c00d49e884c000a0802911033a6880022a4e4400760afb18004a080074f2e9ffc803c57d2d4005e080240b0024c0801a0602ec0078080159b0016fc82f8091fa401200817113000b648168030c9c023c6852ac00120808609000f80801003d920001a24f9ac005e080021d07a5b0801e084245b0000fc8060353f9400080876415000164801c050d84009e0f4fd000246b10080072a7a26c00060a7eea900000880e40333d002ee0c9f4c00161fef480050081cafb000268800a0804735003c6c80920232d000c60805e070070dc827cb52c4c01b6080177b001960801056f1000018080010d08001b702a871004e13fa4c01e0,
  0x801a2d0b24a4815a08001f300f570808c23b9b800220801bef007e9c800c080088300612c80428c70a8002c432d0000040347b800662369640014038b6c000a0806c29007ad08008b93620002a081608700010480b2024498011a08022e500756c800208083b10007108006b0419400460803367062838801e0800b6f0823ec801408209c300025c800c0805dd300a76c806c0800515060cdc80661488b804189fe658015e080204707ce94801605712000bc1a2c480034080007f046140808a080211303b184802a081479d000e888002081e4d900078480782a7094003029b63401080800059080059507618d00061534e8000c08022730080308028066f00005608005db0052cc80040801843072f848024080739f000da4803e085a9800ea047b3c004c0800a1f42d43482460403b000e4081e0c5000078806808002dd094c588054030fb0023410002e7015ff882aa,
  0x586ad00006080033d00864c800208005154e4100800a2bb7bc004201f6c8000e080217d003a6c800c147dac007e0e4f9804cc037c2002dc08001d3008ef880028927b4006a08010510013508024080097705b57880c6242364001208000a70800137028c0900080802e7f01ef0880040da1000008080061100a19080040d894800b408034e1001f8080380d3810000c1e960800e808030cb001ff8804466a5e0000602926c001009e9f400140c2c9c004608352610000c080140a7a28001c0802f4d01ea20802a080340f004be4801e0b71500074105068002a23cd34006c0800089023014800c1e6adc00244a8f0c000c080ec6f00049c801e08073f3000cf880a20800d8708586483b2080c51d0025e0832c01ad3800342e8ea00038203ab00028080ff8b0007e0803830c6b000d0d661d000600800aa900c5708086,
  0x80179b001be8800a083558d000534800e082641f0000888070080035b0578588072080022d03fa2c80560803e2f0003c8801008154ab00232880680801f0f09d618806c081f0390002f0802a0807fcf00ab948024c9106c002a08082430010a0800608007db0bedec80240804b250032a48006080118d152980801c080013d09dc08807e0800e5705f2a4800e01a530000ac6d7dc0050080e171002d94802408002ab00624480540cebdc00221d55a80044080089b01e640804e400a3c0024080529702c76480300d7f2c00100c0e1c00e608f4b67000010809003491000c028289004f2080ae610039448040051b640006080004f291a80811a095c9c7000024807a2167880150465758007814a398001608111df000fcc80600324fc00480804e910003fc80a80813951001f5c800e042320001608000f15d64a4802489dbf4003c08b52ef00003c80627cef500004080009d08001910767e9000c,
  0x74ef4006a08009d93885a8801a080e22d00058c801608128a50042a8801208007bb2cf40c812208009f50126b08016044844002a0529b0009608014e7008b5c800e10f0780084080005308000e503df41000c0804969032308802a77d10400d8032384005e0aef7802fc882d1000f4081560500037880240803ab7042fc0811c48740800064ae9dc00368a5090001608026c906a4f481620d3e60041c081c9f900048880300800067080015102d0e90004080222b000a808060080368f03c540800208000b308004bd017d2d00283b1c6c00680800509015e0c801c080cc23000aec803e0805701002ab880180808bd90095188024118e70014e0686c4031277a0900026022f54006c1e3c64004608005bf0800869003c01000e53920c0036146138005a084e2ef0002fc814239d8c002c41af2f8002c3ca120007808001f702219080700800a1f0042f0800624edfc0026,
  0x80032900fbac802002b034003415728400441e07e40022860a7801860822315000504800e14db8001900800a7f001920801e0802cef00bc64800e3abec8000c08010bb483f708078143800011408046df0007a8802a054dac00c008258310002d4802e08000a7080018d0216d9002a0415bc062c0800557003644801621c45000380816ae30024e0802a0800b6f0027f4804c08280450002c48020080029307de9c800a0801549052620803024e9400072026e2c001a080166f0166b8800a8841fc0018080004308002c504350d0038082483b00039480420800e71006f50802e089d3c00b608321fb0002788378256b38001e3312ec005408001390233e48022a72a7000ae21e31c00422a38d0015e08187490000ac819e06c7d8024a15629400b4080016700e184800cce7804000e180011500eab8801c0800371448050800608003a901c11c8066080306703e9b88026,
  0x58028c0004080016706366c804a080023b008620807c080a3f10001c8802404866000060802a6d0059ac8086020798005408ca90d0000208042149ee402228c2f4804d4115b700034080023b05ce08801408e05370000208012191aa40078080002908000ef86162d00400abc53b00000c801e02ec500030080044f3fa5f080060800a810105e4802aa681500018080027700b52080260851143000124810031943400380802197000bec804c08001f7345b34801274d288005c084530007c08009f5001728809eb57e0c008402183c001c09d44c003e100010d0854c08196080295d000a1480aa0800329080058f00d0c10226081834d002094809027cbf40012080bcb90007b08002080ace70051bc80a808a7baf00007c800c08001c9196b0480400800119080018d01995d002008067cd00323c80b8060eac001407ca840022123d0800b0081780d0018f8804e0802063002ca48046100010108ef208042,
  0x8003d15f77bc8072176a4800201000013080010f2c52f9006a01b2c4004402ba14019008062210039fc81320289c8036e5c50c4000620a6a000b409d1edb000008809c03a60002a4183af8002c080011500e5a080100800989001a40802054d4000042080412103e0248004080013d0ad544801e8325d80006463524009c399e3400180800565b00a84800208127b700064080361ca48c001e080195b0010888006a3352c003a0a8ac800144c1e10001e02c584002a080102b1098208046080999100b2d4803e08017f3005a08808a0712dc01de080129700d4e882f008004e1003d1880d207f2c4018608005e7005ac8801c0800ceb221ac0801e080c7c0024080955d00a8cc803c27d6740042080013908003d1014dc10002d521ac0052063a68000e080e1cb00050c806a72736800062b1754005a0822c15000168819e088302100006c8038,
  0x8003400ae08794fb000060807e0802849000744805c08049b50006dc8052080130d006fd88102098597700000c821c104c4c00ce0793700036074dac00120800be105c8a0800c4dd7e8000603cf94001802341c003c1fd9b401a208000e31266f0808a110a24000e08012fd14b8e080460800af3160e9c80980848d6700040c803c3fec3c000a10000b3040ae880180800851030fd881762737fc01920806e9f000d28806c080045d009d00807808011ef0bb57080160801e01007efc80120435c00038026590002808a30001a0083be2b00004082700819457000260800a0228b40024287754005a11eb90003808000591b94a080040801c5500b8c8807808001e705c928800e08018b908e89481f815739c00eea4ad8000440808f4b002ee880220801fa50008f4800c01d85c004e0846ae70003008006070c2c002c08d97b900002c80760271500012,
  0x80028103d6208096080625300bd3c802608000a31fce58806685e9dc013e088657b0000a083ea0847483000164800a17074800060809f6d000f84809c0807ef700ba0c801419badc006008427400220ae1680042080035523cd3c80840800ce300c99c802a08062090002e88032084dbf900005c80220836cbb0000c0802c6078380030080030101e84880a208037f7027b24805a1c0c700120128d1000e40801acf0013a8800a080009707e5948020b38094001c08088a50004a480183be44c0092083d33900054880400800199a4a4f880300801e95001338808c08004ff0090b0800a31a0c40012080052900ca38803208012b3436d74802e080093500b3e8808a1f1304001e0391f800480804f7b01ba98801a080345500076c80f4080327b0005ac801e080174102e38081084f293000900800cb50042f0815638f2bc01220323e0001e7ad19c004c478e8400d402b72c0094,
  0x801d1b00138480dc08039910082ec80503d3c6c0016080094900e178800805be580028084c1830002b8807e5d240c0054089949300006c80a40c34dcd00000480340800c4101f67480381069040012080013d049900802e08010c10025ec8038a7f68400045f2a4c000e5f4fd000040807bf10051488044080002f080092f062481400408051a3001878805a080003508cdcc8008080474b0021bc80a208027ef007690806c3b76e801ba29091c037e1e3258007a0803fe9000c1c80a2085b3bd0002b081ae0d383c001228401000c821aca0009a0804417008de48074080018d086f9c800a080025100a05080260c15bc002408035b7005a04802208002778bd928800e0801855000c34800a0800955004548805c0831553000290807609876c0062342ec00004080102b59dac8802625f5c4007e08055b100169081d20b4aec01760881ca7000020801e06979c000a76b4500018,
  0x8038b700132880180330980034628e000018080035b0099f080120d4ebc0006080624b009c6080c00d9da000020801e95031bec80120807079001f188034082956900015080d2040d3400021bfc28004208011ab00c97c80e80809f91000f9c8074438a7c01bc08003290075dc8118082b2a900036c810408006470fa87c80dc080014b2f214c803002646c005006502c002a077e10003a08000350efa24809008000a30229a48054242bd4012e0ff2a801e004fee800ea081108300061c803608027e300c1b880220324cc004402e964002a0801ff301be08800c0daba000820825ad100072c80180805701006bac805a0837561000108802c8637e0008a06a1bc0168080016103c0dc801c080013d00c3e4801e01a328000e1ec5ec0034b7369c001e080003b83116880d8080149f00bdd881b00376c8027814970803462de4e40038,
  0x1e358021c0f69d000223351b4014c11915c0024080024100c88c80040801b050126fc809e08218890004e880160801ba700b36481dc5ec43c0052081c1bd0000c08006524fc4000e141ff8000c17fb000010080009d080015b0691e1006c06a668001a02198c004c3a28340090080e95100405c8006080769f0002d0803c3ff408007a105dcc0078080275500352c846c080003d08003c70fd285005a080027700a1e8807e23913c003208006550049e8802a080144512dba4802854aa1c00a20813643001320803002fb80000c082b9cf0000a8804a080155f020b9c8072a4723000a008004b146f59080d40802e2d00726880967f45c40222085864b0002f880300a9be8000414dab0000c1672f800380800097027a88807c05be9000720800c6d0081cc8036269460007a081a64034e0805a2f007c108126165e5c0118081e263000624815e,
  0x2265ec0046080038f01b4b0803808007730b4e60801608007cf2b5bdc801e081531d000c48802a0800161080037701c1f500120800f4d001140807e0f7e2400c208002d700674080460802be7000f6c803e0288b8004633888c008a030198004855cf68007411a6200072051b14004005a24c00e60800151014570802272fad40056475580005a1e92440514080363b012f24803205b0c000180db53000060250f400546635a40012345508003478c750006e2bdf7400c4080031301580480aa080038f30ab98803408005770098d0802c78d628006449a130004a0846969000094811a0815c410004d88124080334701b18080064d984400ba859e00004e0505ec001a0800295066250809c0806f1f004a988310657708002c0800133094a80801c081e2090000788020080e92d000158806608006fb003e0c804008013df0394ec80aa,
  0x150a7c001608507bf000030800808082bd001180801c080015d2686c880542d402000066d2f84000e081278005208001e700ac74806008000fbd005fc80022346b002bc91ca28005008005cb005f98814808005a706fa68813e08003b307a84480c208075d10008f8810e0801b7f0017248010080144d00f20480a2080033d1ef438806cbfd2d0003208a2d3100002c802a133dc8000a080096b00747c8102080568902b2c080980804e05000370812c0800047080028d040e990022080008b080025f024e7d003808030a30198d48052b980e0000c0818daf0017b8802c08089c30004d0805208008235750948020082396b000874803a32cc88001e080dcbd0003848156080c4f7000510801a25f3cc006a0e68680032080238300212c80060800c0700890881fe7c27ac003003a32403fc0801b471518d48070080091d00434480b6340d9801ce080013905cc8c80281783a4000608061130023a080960aa1cc002c,
  0x800565003f1c80522fd0f0003e08015c100b0b4804e01df38001c08019b5058ce0800e080477103b014800c0bd00a3000004800408002c5011d2480180800761822fb48006080058fc947e880380888e801b602be8c03222c1b8800e4042f00000c132f48018c08001330728d080260800773118574802a0801ebb16bd90803014b550011e37a31c0144080307900066c8002080003d05b1f880300844aef000058805a081591100271c802407badc007e080199303f430800c0357980006080015d1ea4cc8010c9e4b4000e9f1490002257ad9400b408001f30cca2c809c1b0504008c080f3190007b480425fb550002803f78004880687700130081f65b001410805c043328002a08353710006ac803c2f63740028080b92f000b3480080328840070080227308aa8c8008043f6c001e08000471054008252625ef401201169a40030,
  0x2a06801ea0806f8500150c801a080035b41c9c0801017b1a00030080692f007140800e02c08c00760800463003318814486aed0013a1baa8c001e5e5b80000cd36238005e08001510105e4806e974890002408185d10003e8828c08cec710000908062034db40070075fcc0038c7954400060802ce1001c9080100800d8500b130801808016a90ebe0080aa08478690000448118081f3cf00011483007d1744009c0840bf700009c803e080074f01da38801806170800420674e40054082e35700092c802e5714d0002a0802c770ba654809218743801d8080064102a19882dc06fff0002608043c700076c802a0831aa7000110800c08383a7000658801c08003a93fb7c0803e0802cdb04edfc807cbc430c000208193db000848805474c920007c0809b6f000cd880020802a13005dac81200805dc10002848258080541900050c80280801369004e9c801438a2cc00b4,
  0x8002ab0266b08300080486d009110802e3a191c008aa273e000020800b5723b68480120d3e880076349e3c003c08187c900021c807a5bb4600064bca0d8000c080092b01a4c0809c080360703c168801401f5e0006608fa223000034800a586680006008004fdc81fc0803608059e900a1ac80200458a400ea08003ad064340805401d1380028080017b260f58811408009717466a080cc080373f001db880aa9123f4024c8bb4c4013e083410f0001a0807808067bd00679080ac08011a5004b788044080f60d000c50824a0802e1f00423c80fe09a6c000700203a0000e08098050008bc802208009430cc780803e08113ef0000dc801208002590062e08022210c540008080f96d0031c48004043d7c00962ea718005640487c025805ec7c00280800683030da4802a08039bb008988800cc89f4000120a641c0056085c8df00025081780801ab9089280811c,
  0x89273d00006c800c0803373000564800208009050800977001911007e2796f400066d3cb800240bed20002808102370000f080c8080772d00118080a803fcb001420800067080006b2d0f3d00120803dcf0066488032081406f00010c804c0be674003202fde8002808001a3040968805007284800a8035848017808003e5080047f004ae90194045fd0010c0815ddf000e8880a41813f0001208095b10047e4804208018f500d238800c05375000280858e250001e08012083160300005480380739dc00300419bc00840804c0100e38c8004080863f000ffc836008055ed000714815cbb1124002c0813a810000d480280ee3bc004208006a11dcb08813ea5fa440060080c93d00098480ea0215b801283eba18005a0807e430033ac809c30fcdc00a20f017800060a8c4400600802e3705bdb4800a60ba48003c088290001a080061703378480481166a4013e,
  0x1000017ada250c03a086438b0001ec8086080044f125f90806008182510003b0800608111170001ac807c342c3c0056c3152000a0083658900036081b808005cf01043081b408001c19c99d880ea080ef93005ae480e008022bd1104bc802a080004f0ef42082aa8b81ec008c01c514000610b8f8001e40b844001608013d500ff00802c1a21980046070d04008c09443c0096081d0bd001c58806c08004b100790080be084fd5f00005480120574e00054088756b0000488018077658005008029d504d528800a1cc2540006071dd800060801df902727c80360a6f50002c0806ac901fa3881ea0b11a403a20303600014080057700c178801608005fb27aac4801e0800ceb02fc1080aa0800ed500422c800a025ff80020280058021a08000ad018d44806208013431d20d0800608009070225bc805a149a50001c94e5e8004e08005d13e7d44808c08faf81000014801c,
  0x80359b005814803001bd14009e0a92a0002a09417401a2080073702e0f8802a082a5db000b7c825a0808675006ac0817206c66c034e0501c0000208b618300008c800a0800dcd035778801e0802795000d5c801e082d70001408a10c500002880408e9008001a0800bf5018c2c81260827dbb000698802801e978002408001df080f7080d47df138003c081028f0004f0801c0822c8500016880264ec0740036080570b000e208034080da290015a88018080d8bf004db88074338a20001e082f8a900020c81960814ebb000438837208005030060e483c6243618000e2ab56c002a0834fc90008a8803c2d572000a0080af8b007860802c247418004c0805c05000b1080300800557079710806008279dd000d50800eac2d64002a083d7d10003a080640801aa70014e88008338dc80042087daad000074809004eae4000c430f7c001008019c004a080f4210028b88024,
  0x8000e31ca4f0803cae151800260cb444001202c7380016dd7cb4001e080002b08000613af5c1001e96dd0400362cb30800260809c5f00028c803c1d7c4c00a00802e390010448006080118340db08806ebc936c0054134b8400066cfc3800100805cc300031880b00801085018628801603fe7c015c081f2f50003fc800808016971653a4800c08004690034e4801e0806d2b002b70843808001672ad3c081d482662800d8080d98b000158827a7006bc0018282ad4000238a64000120b9d85b000004804226a3380004876e1000240805d41000f4880fc0825d650000f0801e03f78c00140803d37004b14803605af80006a0800db73eecd4801e0800083080009d081331001208000a7040bfc800e06e990004c07e168004804af880012048264000c08793570001a480f003483c006e0dae30000a0802ed300828c80180803ea101389c80a8,
  0x80006d06f8dc8056678f50005e15e6ac02364591480132080a26b000e2480ca0862a97000030804802b4400014030e68005a32dfdc00300853dc001c080048b00e2a4800ed52150002e08000a308a35480141cdedc0036d13ec0009c09cd8800fa087a60900003c803205c990008e0816b1d0000e4804e0802b9700b478815c080d44b0006c082b4b885a8016c0809319001c8080e608124070010fc81260802383002ea8813808007e1018ad881e00ff118000a1aa414003c0800b110059c4801e08000c108003b3028d71000c027b58001408203a10000d08024086900b000088803608001cf2e41c4801e08012b3000ec08016081881b00273c8008085107100018480340e56d400120821d970002b880060800b8d14958c80320800511017348819608006ad07332c800e080017502fb408042085990300007c81840811545000f0c821207fa9006180883a9d0000208010bbe2400018,
  0x80061f0558c0800e08003730222748004024bdc000e080976f0006808030080044f2d992080640803167000528805016f288001c080005908003cb02e981008446b3d8007a26b5a4008a0807357000230800a080f863001a0481380848719000054801406d924008405d3d4018a08004cd02b5a88066080b8af0005dc8078080094304590c80620801c2b01d9d8800c0aa0f0006608004690ab3f4805a06bb900030084d473000050803c2bb308002a0801c130405bc802808483c50000548114082e3cf00017482c64b482001f0080dc7500108080861a9c5c002e092118001808bb2ad0000488020593a08006608060bf01e0ec801ccb0bec008c080245f07df3c805208012fd05f8f880080800eb70192f8805e0813e0d00327c80ec080033d00517c80342831f40230080ffef000184808e0805f11005b20806253bff4004c86001c001e08000591aa0d88024080db250049808038080015b286450803a,
  0x8000b5080011937e3a50016028cf805a008006df0c352880a243ef0c001a0801ab1018e30805216f0bc00200ac754003408000a3035694801e080273502a3a88014080051102f6e080580c4cb00006080be150004a4802a0810a030004b080b40803d2d023898801870f84800548238300042031fbc000ea36190001608044650012fc800e0800c8309fd488010037c08003008037ab0007c8802408015b50236a08062541684004e080063d03a840804808001a5008b70802a5a294400045491d4000c01a874003208013670020a880f4080b52d00057080140800df3004eb882682b5318025213169401620813caf000c9081aa0808a7700168c8072082bb070000a880ce1c4944001808e91cb00004480a2082465f000118802a0bfa1c002a16f72000120801b41001b8c80d25a8cd8000a113f94006c0800061080014b1ad6b50014086e309000154800a030b100078,
  0x21a900002a0814f57002d6480ae197dd00012768dac001c080d81100038480020986d19000010800608030850069ec800c02aa1c003a058c68000c98cc4000a206c06c003c3116dc002634415800ca01eb1c00740803b8100302c803c088e1fb0000448006082fc0f000788818408030cb01e930800c080b7d100b7a880080830aaf000158801c01ae500032091e7400fc01aef4012013dfbc00b20642f00036aa730c002a08124cf000bd0807203c78c007a09c6f8009408000bf013230808634485400dc0803cdf00045c80a208005a772fc7880800d49d80006080151f001e3480b408009ef001f4c80180807e9b002804800a6b31f0001a07f90c0006083b3590003b080220237240038080110b06d42c801e08007eb30c560804c080004308000fb058819409e08028bd0629548082080102b002d48804808008210036d88036080084101c3d4820c,
  0x6e5af400020802a83000eb08028080b3a5000960800e641ce400120fdea0002e081cc0d00045c8006048b5800a4080243d008470811808230950006c0804a0709c4001c0800c1106b814803c083f7c004822395c00089d31540078085fac00c608011632a6320863c04c5280180c84a480024aa44a00004080004f0800067069a69002a0803ebf00d8cc801e088ea0b000078800ccaf590007808010a3007c8080140872df9000158819008127df0003a8803e0304b4002e08005fb1a9be0800c0800503215da8800803c3e8001882b57800280800617058e1880560526fc004057009c00120334f8000c0422d000140f4978002833d00800569ead7c009681e20000a81654d001b0080003d0d52f0816008029d5005a9081020804f3f000e4c84c80800f25007b6c8078080a6f10048fc800627f600005408019fd0b9658802c,
  0x638d8002e274aac027608005a702e59080ea080004f0aeef48026040130000a08008dd086f0480780828ad10000cc804202137800ae153a2c00028ab57800420800859061ef48018080017f00f4f480280800b8d0038348024392a9c0044110374001e080f787000598801e04c60c000422b42c0192080003d08001f34e7d1102d80802ff9002680801e41b42c0010035604005618d028019e1f9a5c023a080e2f3000158804008005e715d4b880a8080637d0026e8800e038ce400400800c5f26d8ac80b618b690002a0909b8300002c804608009a9010e90804e08003b90d8e64804a0800d2d001160800608058f90020e4819803b56c000a0801ce1016e30800c146388004e0800de517a33c80380800935004a14806a080047f066be88048080c9eb0091f882960806f3d01a54c807c42b394001a080eedf0007908460100001108000a793a23100da85ab7c004208658eb0002388082,
  0x800e5d00164480180842b5100027c801a0704e0003a08847c00901ae2fc00fc08416990001ec804a53af80004c18e6b80006080601100254480021ba3e800960ba3bb9000004803c080042d080078d004b5d00b4682c4c002406df64000a133770001a080035b00840480420801d89000848848c08002650086e080220800eed0135cc8024080034701932c801e11ea8800180863dc900004880ce26828c006c08042dd009c8c80525c93d0009c0b1dc800026fbaec001e139238001c080107b02e0e0808a770cc400606a248c00b408004cf00752480260801bbf002d9880a8093d31b0000288016080133701b624805a08005bf9d47a880303980280002062c54001c0800871c344ac8030080012500cda4807e950cd0004e0876157000024801e0dbaf8016a08008e106f08c811408c86ad00008c83a608009d91dde10802c2e3b6800101c97280050,
  0x84e93700003083ec03845802b8153b68004008002690a85b88024149be000240806511001338801201bedc00201809ac005801ffec003209d0600016080e1c10075e4815e88b698001e63bf3c00548656e400100804a45001734808c05e63c003402007c005abe5c0000b602644c00280801ea101d5d4801a0800059561710802a040e4c001c39f0e4003c08026590239c48032503368005217dc9c003c08024f500d2fc8006080047f0139808098029ef00028080568d018600800c08002d746b2b88012043e54002a01ecf0000808328a9000320808203035403501aad6c00225738b8000c03012000180311d0003c0819ff7001ed88006080595d0159fc801a0808db500c968809408a37dd000030834a080002511b0ac803a08017cb29cc58805c08001f3008cf0800ad5ca8c0014d907ec0028,
  0x13bfb400143fd7fc001c071ab40056082150001e06c11c0064080024b0ca2848044080024100716c80462693e8011a0351e400ec30f5d400ea07ee080226080033500e16c819a09f012300000880222a23ac00020800d2111779080040800265080048b009559001227b82c005c2183b400120a67259000008801008062dd0003a8811c085cd00064082b40f0002b8810e08004eb1928f480020d7768003608001f302a574803c46e82400160e1ca8001408079ff016f3080340809e230079c8802a10b8ac00aa06902002b608006790030b4804a08021970008608204084338b00050880600804d83000c2881c60800a1f51e964807a0c90b800040801003576f3080560801ad5000cbc80180802a65001bd4803a0801dd70dbcc080384eeab000341fb918008008019810cb918808e0803e090012fc80180a7f040018095412f00000c800e0599500070,
  0x8007e100bcfc806408004cd0d3f2c801e083a7650000f08086080623b000c7c816809b0a4018003b75c027c01a65c001c09b15d700000c800c088643d00002480cc080009d080075701a19d000e0800abd0057c8800a07eb4c00600802c3900d824806808095f900019c801615af08001e095b73700000c800608030c7026ac08020053680001c0893d99000078800c64bab0008014c210004024bf10013e050b44001a18460000520837ba10007448360080377500105c8032080760f000bd884901f81680012083daa70000b4800c08007550062c480120c1bd8002c08228ef001460801202d8ec000608635000180800be11804008024b4dcb800783cf87800a608002ef03a3bc803c072b4c001a0814009000230800c09c33a3000008803c08000ad08001a301fc4100c003b6c0005a180214001e15dc300184080040902407880620217dc000a81a830005a,
  0x800377025b8c804c066b34058406a1b40064080062f04178480260800107080010d049599000c080230b0037c0809c084eab5000038808803f798006c8e7760002408003730040f880660f7ddc000e08091bd0031d080180874c000280751b00038049d8000300800fb5014420807001d640006808115010001708024188ca8000a0809d0100078c80c208006df00ca1080e242f24c0006080004f080038b063241002002b5800034020298001220bf2c009208005d1002b30834c080875b000228806e0840a4b00048480e80805213002b14800608000fb017e80800e0800eb90085dc80600800469192e54800c498a6400d20208d8034e0f5c9c008204b108003208ad6ff000094802408021730834d480820802da9002fb8801e7f0a4c00da0917780028084b78b0001088012080024b07c2cc80b60801ea108f218801c0800251006f908048080cff1000c0080240801b05000a088002,
  0x3e2f800780806cb301753880722636f4000608009850189a8801a0801ff3100a2c80340255cc005606a9d000608697b0008a08509450001c4800a080007f08000ad0cd189003208006f7a7665480340800269016dc4804a085f88000a0800c410eaa2c80420803023031050801801b9c0001e08137e70000cc800cdd5824004e080587301be70801808049e70025e0805a080ba290008c48240050f1c027c0800167061884809e1316c801d2080109d05405481920386d000020800ac19abb3c80240803d6f008f54802a080055d0f9790801239f9d400700241bc002a086212f000048810258d8ec0072081593b001f50800e01bebc0072080010d08001cf01b7d1004e08000b50259048028388d94000e13e69800361e8954003402c84400b46e1cfc004404714c009c0800f07004cfc81cc081456f00018c8162270930004a060ecc0046080002b080023b0a98910002,
  0x1a40d000160815d310000b4807a3ca9f0004601ce54003808001c98b9ec4800a080dcd5000ba0802c921db800240785c00006080ace1007714801008000bf019884808008001332ffccc807e0800f6b0032d881180a5a680054080aac9001bc08018080110b123b708078085f44300006082ae08001010795dc83ee08018f50035588042080008bb034fc8002030ce0006408252f70001088050080032b3f8768800a0fef7c001250b2c0002a04adfc0060080522701923c80020800043080009790f179006c0803d3300049080060f784c01000800dfd004704801268bc20002c0745a8001008001f342b5988050150028014208106af00012c80200801b230018d481f64bf13806320804e6700355c8018a1895400060804de10003e88022043554006208c890001ea8fe2400ac2c5d7c003608006bb016110803608006fb01bc6c8024082be070000cc80240b3cac001e,
  0x1ca80003c17cfa800160fd044002475f60c012047b6ec006e077c48010819514801fe080015b00d5a4802a05ef7800640812c13000db080bc968fa8022208991401ce046028005e080bd5f0002648024080010d080013d2c022d002a0837c5b0002a0800c08082f9015fd880b4081b15500012080060805f33000dd48008090582300002c8054021874015008120f5002294802e382920001a298ed4007007f794001e08000e901d49080060a1ab4003e080993b0002a8801c0818d3d00039080060892b010000cc8062080754d000e80804e08011150030d480520474c0014a1af8a4007a0803f9100d5b8801c080008b08000ad1366810012080149f00111c801454b3fc0084027b2c022c0800335010254838608299170001b8847eb264ac0018028ecc00120800209080048b019c69000c16ef6000069111e400021cf6f0005a08c2acd0000a48006,
  0x80403f00054c80860802ab9001d088114082ae05000070803a0808495015bac806c08009c7001824800c3b41a401c80800d790018b48096080546100873080020800d1f025a6c806c984ddc00060800eed001b68810c08005ab0558908026080060d01f84c805459bdcc006408007f705f3dc829408f2509000024804e06d2f000620801307042e3c807c08163db001e5480fe090d50f000038806402d6f0001a082895d000524828e15d5a000060bd3a40060046fdc010c080020b0339fc8036064fb0008006491000280a26c0001414a2a8001c066ae0019a0801d4b00362c8016080066500258080020ba9f4004c01d34c00380337dc00220818f490001b08092283b5c009c0257240216088397b00003881ae0ae714002409da94008a3ad2b0001a0806697000364822c0801697092e14800e0a95c800763181a4003c02b0ec0032,
  0x8001a30bcd688004025740001a0be7bc000408003b91a8a348024080035f1d34cc803c08012410024cc80d2080047f026ca08120080024b006de083e404ff98000604833c004802de7c013e0806da5001e008018080007f4167f0800e08369850006bc80060820f93000c98800624f7fc000a1281a8002a02576400260312b8006623dac40058100002b080008322994500322935d8001e08cf3c001612a6e0009808001eb01def080720803923004d5480ca080006508001af1e3b8900084edd18001e02433400420a2de69000008809cb70a70005a0805bb1000c44802a0801ab1007e58806c080120d053a7080a203057400961f006000165087c400382ac1b40028080060701548c806e1e4e9801567b85c403460805671002760808008001e7235d608004c32718012e080064d0142c48010080bbb1003084800c0f498c00060801a2d05ee7880ba,
  0x800a7574d7c8802c01e22001da0a2a9c001e03ff50004808007db00e4e080fa0800ab50062c480301452240024080011b08004c70102e5000c080016f73503c802a9214f800840801acf080550826608065fb0003448016080576100d368802c08007515c7280807c080cc2b009048804a080043f004964802805ccac005a1bc2700062080136d004d44803a08002ef05e2a88092050a9400fa027720010203d50c02a00801931241a34801a18d5f8005401bc80001808008690479b0807e05275c0004174da4006608016250502808018dd04900054080003b080051104aef9013808011451055b880960809575001f2c800c115ca4003e01bed800181be588011808041b70545e880200802dc705651880dc0800083080015b01e5a100a408043390049a8800602ceac0046080263f00384081406ae14000180832e550000b0801808019b1000d6082b6080010109941480d4080023b016b8c8042,
  0x9d230005aa7be24007208031a9000828802a08003770927fc80807bb89c0124080079f01325481ca085853b0000388006095e6c0040080040f04e12c806e08018d9121ea0801e08002ef035edc802808016d90039848036080e917000b88803008000c71280b8800e12fb0c000406a674003c02d804001e080069d0360308020052f30000cdbf4a8000a0c2db4003c08001cd3a4244803e0803d91000bb0800410efa80072396e7c0062080015101b26080e41b284801bc05d320037608051df0013448042083e6630005d080060800bfb003e94826a08146c50016b0803229017c007c099addf00002480f20938b00028083940002c0fbf480036080074517ab0c8046033ed00020080099b004a30804c080010d08003d7019669004a106384000408032d100068480841777bc001e0865299000078804418d3700264080139f0169b881260807aed00d25c8172,
  0x8051a10020708038080000b157c008072272ffc002208026ef08e93880203176f8003008000b5080017f063d79005404dab000a808006fb002440801804a690001c021a3800ba23d144001e0800e57019968801a08138ef000164808a2865a000120800eb700cbd4802208000c50281e88030bd17e800b408002230de390809808011ab09818081fe069704004c0fd9bc002008015bb0d327c842008005170145fc80cc4ddecc002a0800b99006580801c0800a210cc378806e43919c004c0742ec005401df7c004e0ae330005408021c700aae880120851ac001e080a05b000408800608254c90003e4805608024fb00dc3080a808007374e358081960460bc00240804eaf0019a4802408029030de33c80260310480018113638002e080553d00168c804807e75c0086c0e710018634c42c032a0481f0009a080014b08005e7021055001e08005cf3a1b8080d8,
  0x804a57000b38806ac1cac4001808004e1a8603c8060a9acdc00020800a2101261080ac6c82c8001208008270061bc8030027dd400d408001cdc54be48036403060002e0800f4f07eb1c80180805d4f00075c80120802c390113d080320801a87000b44803a080490d00430880720800a630056dc80c2080349d04dd108142c234cc00480689f403367c72500026da4a3c001ed31938001008024df004638808c08000950807d08048080144d21eda080a808151db00349082200203d001e2080051b04885480040813eef0011dc800e080df55005d58802a083c64300007c801c08009ad007b3c8008080285101291c80ee049d70000c216768005008004a300b3d8801608029690008f48192080063d008238800e0802c6900421c801834f99400760871d050000f080020804a2300442c800a0895b21000018801a01bc640052082630300078081340fcd88025049c938021608003cb03f0b482ee,
  0x2e9e000067ace2c004a01d780007e8dbe9c006c080064d05f14480760800083080043f038f4100020311540060083f8c0016081d4490000f080440335f8021c08050ed01a03080ca081b00500012c81a63e33f0004e085c05f00006480160801f0f044f288042aced44001e12c2e80032080fa97003ba48016080005308001df03ce89008a08021e91340f480140354ec001608325a90002d080144af49800ae04d55400100800e1d02d8ac82520800bb9096eb8801a0856b0f000064801ed98118000a082820b0001a4807a080134f4052f08012adb754015c1951dc016007e6e4003c0801279004d948030176c1c003208003d15c490880ae080015d063604803a15b7d8006837c9a8001c021e40007801dbb0000c080b22d0009a8814682b25c015608ae0001180801241052a70805c080009d03ce18811e08075b900102c81b2080016f00b4888030,
  0x807eb9005aa0823a100008302231c817e50b83000260804505000d0c800a07a2b0002c0800455061408801c0800425015f0080244949e8005678f004041e0801d35195e70802a0801f8500e664800808277930006ec8004080c71b000d8c803208001850f8b008030080013723f320809a0800833008094802402bb24004e080008b08002ab04ca2900423129e4002c08029e304ce1c800a0800a81008268801e02b40400480800301007f44801e0811e73002c10803e02bb64001e07b2f80012092fdbb00001482d4080076d0027cc8252080a78007808006a10433f8801a08047e10020d4800608001e72ac6c8802a0805d13028c4c80282fd69c002008004ff0273ac80541a56f400425dfcf800a8039538005a080067f3f8a148006080e0d5000388802a08006410036c48028081ba2500029480020800dc700353080a80849c1f0000a0829e0fce7c003e08000c708000e5012b6940700802d6503ae4881a4080044f020c408090,
  0x7b51c0048080023b9b2fd4808628052002e0070c200008084e299000070808e08006832f36648008081631f00019c800a2f43300008130100001c080bf7b000b2880fe08019ed0027d48042080c5510015f880100804bb500073880180801c3d00c2b88014ddd9b00036078a9400e42cfa4c00a208003df023f38806408003d70299708002080035bbe856c80041e4fa402840800aed006fec8492080008316bd2880100800287140bf88024080062b50a330806c080061f48b448803c08072e3000ba08048080056521f6f0805a080dae7003b04804e788c40005608002e7008164806411d00c0020d9466c00280800d4f00dee4801411cefc006609d3d800123ac474000a080009501d1f0801208001af150894801e081876f0001b080860800abd010afc800ad556d000aa082b2a70000bc8010080065b19704c809c827f0400120801db3117fc080441e4d0800b4030d900078,
  0x800eb900a8ec80e88767d4000e2bdfd80064080136700bee0802c08593c90000388022080f5210005c4800c02814c003626d0c000a2435a4400a802e61402180800665002b6c801e08004496df0c08054082fc7d000278802a095704003a0800e3b06e79080141afd580016081720700038482ee08008db11526080020810a03000f348064028e6c006008001cd00f1d482780801993002b0c811815f93c005c084feb3000034800a0800371004608803c080064d0054308008080aced000820800c37b968004208016bd003b848022080059925df4080240818abb0000d8805608002a1052bc4818c0801777003214815c056654000c0c10340036031618001208128a100010c80dc033b4c004e08003c714a00080500b9e60000a080040700549c80081883e4000407c494005c081560100046c81f06ccc6c0048c9e1e4029002a794013c0800b99003d8c815c,
  0x800ad90d9ccc802e080016708001cd034e190002081270d0003048058026c6400140800959006004800a3f8ec8014408020c3000e70804a05d3ac00be0800223080025900d261005c09f53800c018c538001c02a99000540384480080031a08003a9bcbd400b40274d404320800be90301c88006080006d080038f03d98d00260cc91000520800047080006b8efbfd00020800097041548800c0fdc70002808004a3409ce0807412126800160802593000e9481a003344c000c0801c451a755c806c18d7d4004c080026b034cd4805a04b810001a080033708003ad013485003406bebc0024713ae4005416d19c007a0542b000be08000e908000ef5247cd001a5fb72000821a7e94006e0800e710ad20083d6082602d0006848008081daeb00008c800c085b92b0000a48052080040933c168804a0800fe901dcfc801e0362d8000476839000666f8604004208004fd290d608026,
  0x8038dd007be4804282fde8002608000ef0164fc84ec080217300415c8040cdb744007e08017e901dbf8803886754800f6b96dc400225784a80012080430f000ad4802001e9dc000a080041ba41e70801408054490004b88018080335b000598801808140210005d880300805d6501664880220859ef10000e4806208005ad01cbe0801208023450162ec801e040d80007caea1b80074080340f006c2080166d9dc400080335cc005a05177001605f94f0007e080a7bf002afc810808038470067ec805cd77164000608006854371a0800c080eeab0004e8813c080a85500687081aa082b0e50007ec807808004a90087248008081500b0020d48006080188f000fb0800c01c2c8000ac0eacc000802707c0192107b10007208002bd015fec80dc080263f000e1c82e20804a45022950805a62d594002608071630028f081da830c74001c081337300011480120800061757560800e,
  0x812ea500357c803c0418ec003608001190e56e0801a08036e90070548006080030508005d1005d2100ac4f52e8002045632800060800f4300f3ac80300c175c0046080819d001050800e4884ac00701a3e14001eadd648007e08003a105607c80b612fb50002a08000bf2ba29481960800a81660030803604c0ec00680b9914027c021dc4053a08031d50106e8802408016f928d2c0802827b490001402dc88002a081cc13000154800a08011d123ffa0804e04e2c40054048aec002a04636800300805b010022f8800208005510059cc800a0807d63000ab08018080103901d3a080540834f550000488042081c30d001434803c3ad904008608017b917005080302e919000546d57d800400811b6300073880062befb40114080b3e1000654801e1a39e8028212bbec00780805441001dac803806f38c003c16e58400461b91500042,
  0x801633012bb08022491964005a028698002c08005db194da0809a080025723e914809804f87402e00800fa30750e4800808005bf080061f00691d058236e8e800340800565c3d200803e08090c1006854801608001b7015b8880446c4ab00028080006b0de18080420a2b5b300000c80483325d4000e08001671cc630805a23143400220826c8f000678800c08003b921ffc0800202db0c0082080008b08001bb126199001e065b5c00780810747000204802a2675e80008088cd80046080017f053154801208006170a95d88012081165d0045e4801a0575200120a4b9a0000a02ddec0060080684500039c8036080020900c7e0806204937c005208001250203588134080005908000fb045b5100463fe54402f019f79c02c410000971154cc800a08009710036d880180801c8d00643880240802cb3000690800e0800b03017fcc801c03cc3c001e0276c000028919d4008808001390eb53c8054,
  0x8000c508dc70801c080348b05c3e8807a0804a3900454c803a028290002008013d5009dd080cc0816abf001178868208016390015cc80300b0814003601f75800c008000b5022f98802c0800a754ca53080280800eb1220800808408007bb0a21988020080064dc2d248800c0800e5d0a4ea0804c0803daf008598801209d8fc001429dc4c000a03b1180002080052f00878c805295490000dad61b5400d202d4d80018094e880054154b10006a090654008a08571550001c8804408000a31068a080122a5e64004c08006d900ebbc804a01b9500010351f3002de081d8b500011c823e12ec5800560743bc025e086df390000d0807208014b100aacc80ca0abf1800020805053001034802e0800d692a2ce8801808092d700040880060acd7c000223d0e800c62506b4002a02b9a800460805f5d01037480120802eb10b3ce8803208114f50008a4802a,
  0x803577011408815488bcf001fa082b90f0002cc82f2080228503076882004547180030080510b025ce8806c024fe0002a047aec0006080006d11cfc0802a0818dcd0002e48028080b39b004074802008005950104e48012034328003a08001b100a83c803c093533d00000c8090092d79500000c800608001015386e080568c135c0028080b01500165c80d242d80000360805fa1001cbc8092080015b0fffd082082daf2001140800623021d6885dc08015250ab180803c040d58005c055f10001e080340101e934801e9f41080042080187701926480180e6c24000608135230025288046081746b0000cc8018080ab07004c8c801a081ea010001e88072120c740012080826f0029e0801e0807db7000b2c801c300324000e080cf19001b50804e38fe6400168767380042080774b007464803c0899fad00006c8032021a5800842022e0000c0d341800100735a8005c,
  0x4c3abc003407047c007a080aee30009f8801c080033d030a2080620b81fc500000480040811b670008dc809c08038c9008484802a080425300a1b8803cd18e90005421a9c8002408015bb0076208050435f80003c0800b7b01f838803408047290006608008080024100839080e82800003d89ec0802008000ef0e828080106095a000486638d00006080648d00b544818027579c018e0827f9d0001b8806c150b500132080443f003efc85320803e110031f88056080058f01bb5c801c1ea2fc0050080fca7000f1c801e4b5018005e05df24006c01a7fc004a8bd360000a08010c9001bcc803c051a4400421b2790001453a818005e080e5cf0003cc80080812469002dc480300801b4f010504807008018f5002acc8060025aac004a023428000608ceb5100002c80786c787400acd128240096080057730838880140808af10006e08082184b240002,
  0x80052913a750800401e0d8009608004552bb24c801475d09400e801b9b40068081c7c90006d4800a02d720000609164400140896b3900007c804c080e1bf001b6c807208005090d8ed0806008001990800251021b11003e6581cc033402f91c0114083b03f0000fc812608002dd009e2880384418d8003602b274000c080458f0070dc809008004a3c194d4803c08004bd1dd6c48022091add5000018800808570e30001b8804825e3f802aa1b296400ea080b683000180802a08005950c0b3480800803e1d00282480420c0ba800181d9b2800160811b2d001be480aa02aaa80016064fec0168080376100699c8014036e8c00fc96c3c400120241d80052080cc1d000d748018080259700543c805c028a8c00c00800649002584819808000c11cce7480341a61b4001e41bae800f2022fcc04f608000e50277f8803c08008e1007ef08006094039b00003c8008,
  0xb82ae00002080051717261c80060436f0004249057c007e080016108006a100d611044e13e99c0396080112d0146b8800808054f7012ab88078201b48000c08059b1015b30801808000e907f7c080120484fc0010081d34b00011480b408000b304e6b480660801b730b998880f2126df4001e01aa8800245216e0000408001fd1966988060080005908000710fd7e9001a0fa72c00040c117c0002080c06d0005c88016080041b760b548006372f6000840800d8b2b71188062372934002408053ab000e3c809a0800e87000fa88050b13aa8003cb13bc003062c2dfc01920800af30045508028249fc001f809c7b001886fdc40000a08010fd00396c801801cd4c001e0aca40000801ba70003c23a9280010066f480006080032b006864802c080154900208c80161a08380044b2388000a203a96c028c08009a30400bc801a,
  0x6835d00046080010f022b3c818e07a318003c352b10001004d3d0004e080021d0898748084803ab403ba161ce802e80800851062e9881684bf4c80002080812f007804801002970c0014080049d0075bc807802a4cc0066080358103ca90803008011154b02308018082574d0001a08024080013d0f6f6880300ab118005202385c00180803b710306fc8032080f21b0032c0801224772c003008078dd007a6c801808020b9131894802e0ab270003217069c00220808a5f00079880680432e80052091b54025a08002b3080ae0803a0800c1108e13480d20803f910043f880a4080100300c280819613167c0032022b50004ebc89c4005a0403600156080775d004984808e0874f801a00b9378000a08002a134248c80681ace24001006ceac00960802cdb008e988014080a27900b24080160800a67002364801203c9f00048,
  0x8003a96ca74c8018089753700002480202f0d3400409fc78c0018aff0d400062687b8003c0803bd1000db0800c0803a03005898801208044fb00069c80e60dce980214080010d285b408002080227f00073c807e5b4e40002e212ebc0132113a000026080560b00031480647f3c5c0006080079d00912080441d2828001e080321500205c801e08008ad068c20803c9c4838005a079214002e08014990051d880184d635800320809e81000bfc801004a58c0002080066501b9e080480af270002a39d414014e0801127065e2084b038d0c002540806779000f0880640e39d00008080259700134080100800ec3021960801808000830c7050801a404e040004080009703b15480024672d0002408000df030f9880c65746f40048080247f000fdc8022080253d00a9688078c5e728000e082c071000524802e08019490074a0801408007511101b88024,
  0x267dc0354080006508000ef1d7a85005a0452c8004e05092400781afb6c00122e43f80034036420000c0388c8001208001cd07c95c801208002413f900080482ca33000da08b5dff00001c8028518544003c082457b0000e4822a0800bf513cba0800608236470000ac8016080106901bdc8804e08001010156548014855a7c00100800d8d040b0c800651f5b8006c06a7a000c801ddb003720800ec32f5724839616610000220816a33000d8c800c0804dfb01d6c48008084f7a700034c802a01aec00004080da1d001308800604236c00680cc8a4001608004e101d97080360800fa300b0948018080df13000ad4801a08011a7000d6080100f7bc00084080025102011880300805957014118802a0a263c00c6080018d4bfe88803c080003b13c680800e084f6bd0000ac806a080001308002330f6091007208000bf2243c48362131cf800ca080051b08006d900399d00060804879035388805a,
  0xac92c002008003590182848042083e389000070814e02124c001e08000e508004490127f9003e08018fd0126bc806052d294001c0802329073efc802412876c00380801b6500b14480040801181007adc809c0801d0900fdd481ec080046900e544809e7c8418003c11846000040912ccd00001880089a3118002e0827c0500009c840898b0d40372080b819001488803e0ec0b400180800e9b2a5d4c8018080cbb9002054801e01e5e000a680a09c00200833f8500008c803c169784000c730634000a4817d0008008000df07a170802208055f300bebc8026080183b0216e0801e01cd6c0078064ebc001c064a64001202899800321eeddc006408087a1001b9c80240800f5b22826480d2080061116f5c08032035aec005e43bae000cc0917280062081e3ef0001cc804e064dc8000c01af90003a0516cc010a080132d085e98829a,
  0x805dd700057c800c07056c00620a4fae100000880040ebc50005c080061f003988808a0804325002c8c80580800d3d04ef8480080868e6d00004c80542417fc001c0800a61006c8482060802fb300303880480836bb10006688124abf60002c6083bc6500028c80a80802531001874806c04dda401629247d800d80800af30029d8802a0809bc00221d334000240800e9b04873880fe080059f136d2c80120809ded001118807008003d12a886880247cc950000c0a0100d000018806c2612400036082d36500015c806004a2a40026aa38780064080004f08001193e3881004808006bb00285082d8087074b000040803608059990064f4844e0eb90800420811359004a4c80146e3fd401560801b7308f9e080dc1966c80042278694000e08008e9072ef880420817fdd000a54800a087c90002a0527c400023720b8000a08010a5003384802a08001c1080037703cc91001808000c118b4008066,
  0x80010790042080960801d3f1212cc801e080050933f4c880840800167030c9082f0080121d008ab081b6c542ec0240031ce4005a0800829005a10807c1bdd88001e01e9540012080048b00877880a8946ea800ce08c554016e8a787000e408088910013b880060802bf900259c80100801645073a64803208000d3026098801c16bd80001808104ad0001b0801a080143b002434800a088cdb500004880060d7e5c0008080169f0928fc802e080021d00b670804208019a307a5148030080481900cec4801e282870045c0800dbd05b5788126080166f00212480300803f67000f3c841a081b257000bb88026080052900fc5c802a080a7590012e8800408017bf128d90800e085fdfb0000948036080dea100014880240804e79001460803666b16400a20800ce5009350800601c4e400b8080021d02d39c801443ac54003a034818001a080eee100073480280829c270002c48098081df4d00166c800a23f190004e,
  0x2d6d880096d94b9400ac0889bc00441c163c0028080095902b5fc800208002f9080076d0054e90016569f7c0056080931100320080220801b83000a4480f60366f000aa0802f410013248058a319640036080078d21942080a80850e4b0000f08026080107300416c80068fa38800d00fe988008c080110b003d0080940800d3f3410e8802c08021e9083a8082ce3ac5cc02f00a4494002408015bb00571c806c1e53cc001608000c508002770156a900021f5c2c00280801c7305a69c80b0042ed400b413e734005e08116bf000120802a0edcb4008a08047fb000678802a080076d032c048018382fa400962a139800f2081790f00017c800409b27bf00000c8008057c1c001e2e4b100006c0fff40054c29b6c00940800c6109ad1c801208003fd0e4e7080209cca70007c0b8d2800060657840026082600005e08011d107db8c8012,
  0x8240e90005f48042133878006c0554a0002c1ba56800100800e8f033c18805003b2480004080f2a7002ac080240807b8b002958807403c310065a3b068c016c9fc96c004203a2000054d387f8008a080363103282c80ce029b8800c008002a51b5738800a1703f400720800d01023f708024114c48004e0c8c340014080300100551c800420fa84004208008711192f8801402be1000182879c0002808054190010508060087ea99000030804874fd600014080083f00219880361613e400a601f2c001e80276d00232080003d043fbcc00c0e7a5c002a9ae96000e67a9e9c04ae02a9480008081b6e900110880340800503686b808024080477d001a58800266c4fc00160802263004e7880140804c730046608010080017b00ccc08002080083300c1ac803611281000420808b0900049c802a081b1c30000888120,
  0x800935013cbc8024080006108004270df7dd0030081a3bd00144c8006083b8c70000608008021d7000b2080467f04644c80120800f9500a9088006bd3a74000e336ce0003408058ff004d58803208005570355848130080341b012c2480ec60ea14003008073c1017524802ab92238004e156874005e0800445014bb0801401ea58003a08006ad2bfc1480d4c292ac02d00802897000f4483f0080105105c95480e4080074f00641c802804353c005491c2b4000c08009a3020a5480360800e350064988024021900002408079b1001ba8804408000a3018af0800a67dab4000c033edc00a20a0d40003e08006d337039c800aa07d30000e080269b05ffbc80040802069007aac808423394c001217b7a0000c0817f51000198802408000b5080013707c381004408044a501faf880240801297005330800408027190a62d8802408092c500d1a080300802ea3054900800262074400549de22c004c,
  0x1f161000243bc088001a10000951efd0c80220eb170005a08311590009fc80a41acb7c002a080078b006400804e8659f40034080bd41008a0c801844ebcc01f201e4f8001215884400de0d9518003208006cd0055c48190080039706c894800c080380b035004800e08005f302d850807e2615fc007e2fe6a8004608374f50002948026080128f0021808052080006b08004070d203d0026bf7850035e082748b0004ec805402d81c0038080091d0155cc81b0083b89700027480d20448780172080078b9c88a480060801efd02ba28803e08000a7080025f09bf3d009608005fb0051e080460ebc4400301063a400060804aef000ee88026086d12f00002c804cc8ff7c00388fff3c00280802ea5004764802c080038b0625e480a008d880f00006c80320800907002f68802408007bb002ec08088034cb0008604ebfc01aa6c09d005f20ed5dc000604b6600006,
  0x80014b1c07ac803211db78003c08b6d0001c0800d21003bb8800601b5340024080052702e3448072773f4000f64479540068262f4c0048085524300017c80280800035080009521b13d003c0802cdb00cbac80cc080022301317c80ce08010252ded5880f4080866300045082ea08002ab74863c80963232f001f80800125043460802803bf70006c020748006608d5c400360801f750c4ec0803e75a9f4001608008cb002838803208016d30158d4800a07bea00032173c14000a6731e8002408007b5a9b120806e572c0c0004b31c0c008c04891c00103fb87400320801357076fa080280800655a1a390801e631dc4009208040bd0004308040080142f00117080cc08004bd644778808c4ff70003700802e3302c1608230080793f00b74080e256b7ac003208000bf131be881b008017a516311880480d6408001c0a3a7000200801f0d007ab08010,
  0x1fffe004e60802ba901743c802423c094003c0804ce1001c5c81bc05d03c006e0802975063140806a080001d08002dd0908950014080089f073dd480461a94d8000e080215f000bfc80064adc100016080008301d094800608002ef038bc8802c8d3f8001aa080217d01a14c805e0801115167af08026156b0c000c0808fb7011ee4803c08002e701c67c807eb20bc800246b9b90001208009c700196c806a08406bb000048803e0800b7b19f99c805e0b3b20001e080263500135c8080080016f080033700e83d006c1f74940142043518006228e0c400640801cb70056f4807a08747670000b881f2054b1401200800e2f062f24816e080577d000d58800408026dd00e400801e057cfc003e0800c6103a8b8801e080570102e84c805a0987b55000028826e0f54cc0008080013d010d24803c740b1c0004080030509be14800e080230b062770802e080099b001fec80060ff8e80078080040f003f488036,
  0x13b880000a080797300a2b480080ad534006c0810aa5000bbc8006080121f0340d8806c034060002e0807e05002f0480200e6ce40018080251301eb74809a04a9a0005c080348b0005c880940800821027e40803e01dd440022080035f61b600802c080534700144880340800445aa1cc08048161370008c13faa80150081b14f0013a88126080916700570486ba7a5d68001227eedc002e08013bb001fc8802c43dc6000280802329000db080ba0800649003a14807a080531d0004d88016162744000c0ee4ac005408025b100f8048024081f79b0002dc8006080079f09a8a8802a0812fe9000f54802a0ba3c000260800cbb09a60c801008054530019ec803e08000a39eaea8806c08003a90a9a0080820800233020e5c81640800dff013bbc803044b534001002a534001403559c00160804a41000960804a16faa4006a0800907009fd8801e0802add00eed4808a2421780084,
  0x80118d11af0c80ba081d93f0000d88006084e4bb00003c800c5d135c005c3284fc00304fe154001e441fe000060800e8f00151480361cf978005808b5d8047608018d700127c810c0800dc71d3f94800e9e0af800040805ced000750806e063df400880852b4100024c800e0812ed700305880544d5a2000de1e9f6400d8080226702770481263ca298000a080742d018ffc80680c7d8fb000004803409575400260814b49001430807c08000657fed0880a802a648017c0848f0001c080110518ba1880021ac2b400342d852c0006080004f08000a31039e1009808001610800167149e71001c080194903bd788018080881b00085880aa081552900115c803c080079d1335ac802e080063d009a2080423c242400f8080229d00c8e48172080ab4d00028884d6085f62f0001548004080027701f31480060802bfd0081d8802040de88007e821944001623082000fc08002c50f3f188014,
  0x80060d00290880220803b5300615c805a0800107023130812c080019108002d701309900ce080b609000824802408b437300001c80100800a4900990c805422a3f4001e08000950245d080e077449002bc02aa9800cc05f5e00044080f9fd000b18805a0cf0bc005410dddc0010600aa4007208024670cad58809e74788c003a0d27f800448bd2c00004080009513dd48802699a5d4002a483f68012a1103dc021208001750357a080a008004c1007da0806e08d75a300006480528cdba0002608002a103b77c809a10b2a0006c025938003c531db0002008270a70000708030027190005a0801afb0335fc811a07328803469fa02c01283f48bc000a2c665800380801d9f0098688054231e80001601c7dc00505d4634000a08007bb4aeb6080305b8cc000cc08002f506460883306f80e800020800eed3475c4801c,
  0xb6d970046008000bf08002ef049e910026145474000408019b5003e0480560eb19000461aa9b4000208002930cbf80803a08007370034bc800c162da4000c119e5c0074081a4fd0012ac800c081439f000c8c806a035f5800780800509002cb8807e0b514c002408000fb080042501ac35002c080031303d8bc810e133ae000180806e7501309080880800bb90013e0807e8392bc007208095e9010140800601cf5c00360800871005d18800e0800281006c0480220844acb00010880da080223100148c80b808001bb09303c8170b19a9c029a0801a1107e170804c0430c8010a0d154c0288081268f0035ec804201e6d0000a08015cd002b448062080014b01df68802a08000df20578c80400806085000ad4801a08020ff004d90823e768f0c000c08159110000b480120800c610087d880920813b110001c4800a0800653080065b0040e100240802a8b000d98804a02378c002e0821965000078801e08007570068c48062,
  0x8fc7c006808026c9000db48028080128f002934805a0886cb1000048808408009c7040a1080a20800eb90045b482400938c4900000c817408003f11dd774803208000173d18a080d602058c002c0b596c00340806a9300021c8002059530004e082899f00010480360a40a97000008801208430eb000134808a080017f2ca29080360801597003f7c802e080085101dbc8801407e04000040f03d800140a1530001c0800e71001698806e08035ef010bdc8076216ab004b808008f900536080480802b4f002350800ca83268007028df280014083567d0002b080969a3ba400ae3654b8004c8adad000ae08022e100bbd4800208049190084d0800c065008001c08013af0045608054080010108005f300ea19001866fc48003e043bd400b208001f70c6f78809c08009eb026730804a0803fcd04ef1480dc08008330a2b1c804a08019fd0035b0804608002e7008fdc802a0874249000030804a080669501bb3c8306,
  0x1f578c006e08000b301d810802a08097c30003d4806408024fb0b03c4800e0800907015cf8800a0ace3c00303ef8bc00440800e2100777480c00399740010080013d0d3b3c801e0800427004e00805408016550013c8817a080206305f2bc8066080013901e378802aaf9d3400921756600108100023b013cf0801208005d100533c808e0800517005bb08054082d079000978803c0c9c300060080dfc3000330800ebb29bc001e0800abd005188802e09f7a1700000c803c08000ad01896c805a080eed5000390806c08045bb010f3880420801e49000ffc80604361f400546acd64011c04d1a400c008322f7000094804e03c4480028081215d0010388042081e257000b6480900f8b440020080f1402d01b274400d001aeec00960a0b48006607671c00383846a40064047d9c00b408245750000b480020802027005c98801008001153184c88074080094d0bb360800a,
  0x800773003008800c0801ebb01d6b0804208012d10061e4808208033790118c880140828f4f0000a080ae02094401a829ba6401ee0810817000418801e0838e010000ac803c0801faf00632c8012080e9d7000140800a08079af00623480960800761002d0080803800002c25ea0c05e1122240078080325d007764806011d8f401a6202cb800ca0800bb701c6a4802a07956000f62daf1400da0803ca7000ac0804808003d100c710801205e16c00aeacd810006a020f04015e08a5ed700002080a03fd260009001e840019808002f500a9b0802c0801a2f006e18800a84813c002c01d0cc0036080197900f2608048801cb0001206d15c00ca091aeb9000018800e080061100b04485e6390b10003e31801c001c09cb7c002c08115430001e4801614ffe8002408052db0004b080a2081164500039c8014087f9b100018480e40a2eca9000014811a085e471000068802e,
  0x80006b080062304efd900ea08025430b1bf480606644c400c80804ee90082548028035c3400266b486800240dd3f00006080189d04b3ec80360a382800066c6a340078089cc6d00009481f0080001126e2248020081e0f700019c804608136f1000330800601cc440002d3acc0002a08011fb002a8c801e085390b0000d0802a08000e5017f2c805408002691178b48034084b3850000b48194091c0401f0026cdc029c2a5dec008e0800a21059d308014333178007c0801f670026d0809201a2fc0022243d98000e29074c0024080be210004ac80581499f40026080015108001fd12077901a8206508009603cf24002c080048b02929c8082397e90009808000ef05e10080c0080065b505880800614aac40010a3d4e4002479a3c4003c080049d474834800e08000fb0133e880580802821094c9880fc0826e0100027080f601f7ac000e080b3030002d88030,
  0x3f5ab4003e712688009408040a30193b0825a0800e8f0072a4830c0800e35016d5c80228115600020776e6000120800ed50aedcc800408161210009e4804210d6700014080f74f0004e880100d83180006080963d00030c80360808ab30008d080189507c000b608001d3064dd4801807e0ec0030552c1400a60805d670015a882e8081a94d0001988116089653b00008c800a0800989002c88800808002650091a8801e0803a8700e1ec80360808717000e30801602a2340006080030558ced880a808012310b98f8800202c3e4026208003b30041a0800c30d308015e7d678c00301a444c000c0800a930f34cc802408024dd00244c8054080035b07a9b48010302d6c00d408002d70485bc801808004d5005314803c277f64000a08058d50082e080bc29c97800249583600010624240006008001cf2f0580817c080cd9f00273880c608094a500055c8064084173b00042c825e,
  0x8006df5e252c81200801efd01454c80f46f0d44008408160a90012248036080247f000bd0800c081b10f000d988044085061b0001f08016080059f38e884805a300cf0001e01b7ec0002080006d03db70802a08012b900b3b4801c08235c700039c80960803bf5000a088048b2fde80120111a680012561d8c00c00801af309ac1480ec3a324400e801dcf4000e0808803003f808006020f440040080008b08f25c802408023a7055bcc802608053b90026e080e239987c001a154988003a0f2a9c011a0802bcd00384080184bb7f00024a8d6f800bc0800161080025f01e471016cd994b802420800443070274800a038d60000808000c5c849108010156ab000bc08006790128f8804e01bbd4001e08046130004608052217044003008004fd1249a480260fad30002808236c30002408036,
]

theorem S0 : RSFrame.seg 52999912000000 52999912997354 0x410400000110500114000114100000414410014410104104000000110004010004104000514404000114510114400514110110414510014410514504104400110104151054114111554015500415514500541455055555115551451451415551545551451551551455455555551155554451555515551551455555555455555555555555555555515551555555555455555555555455555515455555555455555555551555555555555555455551555555455555555555555555555555555455555555555555555555555555555555555455555555555555545455555555555551555455455555555555555555555555455555555555555455551555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999911991808 0x0 D0 7542 = true := by decide +kernel

theorem F : RSFrame.finOK 52999912000000 52999913000000 52999912997354 0x410400000110500114000114100000414410014410104104000000110004010004104000514404000114510114400514110110414510014410514504104400110104151054114111554015500415514500541455055555115551451451415551545551451551551455455555551155554451555515551551455555555455555555555555555555515551555555555455555555555455555515455555555455555555551555555555555555455551555555455555555555555555555555555455555555555555555555555555555555555455555555555555545455555555555551555455455555555555555555555555455555555555555455551555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999912 * 1000000 ≤ n → n < 52999913 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999912000000 52999911991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999912 <= b) (hhi : b < 52999913) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999912 52999913 RSData.cov b hb hlo hhi
