-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999980
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:22:11.621111+00:00
-- url     : https://prove2.me/submissions/73dbb4ab-43c7-4769-9c13-ff768fc7ed0c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999980. Every even n in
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
  0x80089b002864801808012b90b26fc801008002d7080038b00666d0080081764b0000a480463ac548006028c15800180801feb0e4fd8802a08005bf01af7c8048361c14009808191b900112c80d0162fcc0008080fda90040c4815c0801b7f0019f4800a116dd800200800871005398804008000a70572b88006086034f00003c8002080226700cab8801c080023908ade08020258a6006360992440294080146b27e434802e093584d000030802a080188507731c804e081a4c50006c0801808002b300ae90801e0800277008334801a080004f7741a080100802441099780808cd28128001008002e3029bf88048d92d38004e081b64001e0c102000261c2994002a0804973000dc0801c08002dd6580f8803c022ef0007e081a8c000e080016f1d96088024076e50005e069c5400780801105017514806608006df1e47b88044081e62b000430800c054f88001e0838a7100076c806cd118b41606,
  0x37b118003c03608000ba25519c01800817f4b000df4816e08000a3080015d13a63100fa2b209c0168092c607000024800852711c003c089771d00007c8010369a2c000c080115f01aa54807a0800bcf0c82b8806c031420002204a1e40008126f5c002e256bf000b408006473a168881ec080008b0582f080800801c990016108042082d6110000bc822e214cf000d20803df30056e4810008000ad080028d02750500202e930c019008022310d0f5c8012080e76b00271880b4080069d1f9f8080840811525001608803208019db07ec5c800a08001b701b300805c088628008e0806d0d001254811608003b9a5a10080340fc5e8002c08000e96c5bc0801e756dac00786c4f4c01aa080045d498d40800ac3924c00600800581ba42e4802a0fc9a8000608000e508001150996e5002c09058f500002c812401c55400bc0bd3ac03d008002f9088a1c80b00801ac901627c8058081dae90001d48080,
  0x516980132080035903dc3480dc0801e71000d5c8284647084004009f4ec002a084832f0001e0801408b3b5b000028801c0800be9284d00803202092400e8029b4402960807ce500f1a0803a065ff400080800115080013301f9fd00100805d95002ba4804422e9c40052ce3c70014a17088c001808000710550bc801a08000c508000e50121a9007e0800815004de4825208029ed045f28801008016db10e348802628faa4000a09c8b3b000018805c105400027019b32001500a528001a2200d9c015808037ab01bc1c8012c45658003c88a45000b408001df017188803a388a94003c08a2cbb00006c80360801a0500d9b08038080096b0046408040080025fb2f140801208018df00d6ec8012080a2b3001038800608008e100a0bc802c0803bcb0008b48070080076d02a06c80720800f43357ab082f408004d50393788030080081519b6788018023358005c3f0be0004c08001f7080028d0470b90008,
  0x80c7c10013c8809808082f100156880520830bf5000054803e063508001c55632000ba10c71c01100801a3f007e7c800c08001f73944bc800a481aa0003219caec006a1b928800860800f07001064805208008cb09e80881b87ce6b801360aa66a900000c80683f294402984e1bcc017c080bd5f0002cc803c8e099400120973e8b0000288016080074b003a14801e02016000800c27e0001e08004811d0f9c80040812f490013bc800e035e00001e080422f00cbbc8040080b85500015c80ce0801a2d00729881f608001f3013614801e080020b2bf98080442345c8014208003a90128f48066101bf8002a25b6b400b4b6d15c02fccc87dc004803bf2400400800f3100383480300809e0b00033c801208001a545d9e08008091bcd500001080648b6a58004a0805bf100306480100800dfd00393c80020912bd100005080700981900038080161b0308808114,
  0x1429f0004e839ce4001e08002ab080032b010e29002acfa2d400340800bb900b91c803024f72c0020a01c1401120801625004248805a08033fd03c93c82960802fab0344188018080314501dc7880060377e40030085295b0000ac805edb5220003008213cb000780801417dba8001c080160f0022e0811a080161b00641480503232640064080019900a9ec809e088e36f0000f8854008001cf3ff448801006eef8000608012230096cc8026027df0001608007f701b5648014080910300a724800a0801f67004ab880a88e9b7802182839e8002e7fb7bc004e32e5f0001e0d9b6c0008035b24002a07b830002a08028030ecf0c803a0801ad500f2e880d405092001fecba724029208009d907e6c08174080057706a9f8804e0800ffb00278480144b5d64000a0804219059e8080200805e7500044080b808000c1110e50803c03670800665cca9c0012,
  0x80055d14c3e0807c081436f0022c8823684217401804d0b3c001608013f3061cb0800c0809373008ce8803008073850008e88090ad6aa8001808151ed00094885c408026650026408008028ed000060861f0900007c80d608e2180008080047f2e1648800a08002a14533b4803e32dba8000c045040003608001eb131164800c081fe5b00026c801801eae400880d91ac005c08038330046248070c6576c013e95863801c4b0e9a0004e120e240010545874003e081825300273880040563a0005606719c003404889401160889a000ae03804400886222e4000e200ca8007c0805e001be0801c2d0284b481620893600208034dd00018ca99e000080801115001090809a081546f002934801808005e707c4f4802407de14001e0802e9d036ca88008080aa35002f48804c0897b830000c0805c952dd8000c,
  0x174048004204544400180805579000f248002b86fc000180805f33002c308096121a2c002a0464b000183b4820004c0800b11002058803c080087148a5308048082004d0000c080bc21d65803a00841f290000a881b208001a509a7fc802a080015b1b63d080a00ac4100038083e33f0000a080120ce483b000004810e4186a0015a08228d900006c8006080128f24702081220790cc005a090386b000028807808000e902ea188016080051703009c800608003137ff200809043f560005c08137c5000328803a01c0bc00f042783c007a04fde0003c1a514800fa316824039208fc09d0000108064080858700dd888014080138b273860803408018f5050a78803c080065b004380804a07c7d4000409aa73700000c802c23a164006a080089f002bf8809608022bd001584802c55211c0010080220900078c80144bea64012435e8b40068080037700529c805a,
  0x800c0b6574bc801409b56fb000014800a99bc400008579fd000160e36340008036be400064bfe08001008583fd000168801814a5b8003205a64c0004cf789c00140c9fc4f000004800408018ad062fc48030051e64003608ed1000060d3fa4000c0b450400780801ab114ed64802a080494500c67880545127600054037278031804cae8003c081b1b50000908032821eac004e08005fbb2f8108196080020b0800301026b150098080121f003c8c8112080006d0c1ef082a808031ed003280806a21438c00264eafa0004003522000621b4bbc004e414680000c0814c9b0000c8803a25002c00026a44100034080139d04bdf8801aaf3694000a077dc003dacab1b4002e3f6ab000300800bf5126090805a0800239208a04802a081b27d00052880681aacf8018c080007f2c6aa0800c4e86180028,
  0x39cd88002a37795400a20802cdb01def0800a080142102ed048042608598005604171400180dfaa4000c08003a90053fc803075f1b40006080f4c3000d788030077ae8000a080021d02ef74800201fc60005e0803eef0011f4802c084c17d000034800cdb9c740030524b5400b29e45d000800803d37000a1080880804625017fa08540164ca0025e089ddb10000548030082f6db00060c807a255130001c08008510046688050080016110b8a8801e080e7fb00067480300800551086614802a0800641055c18800c0526f000d8039440005e3c633c0054080add100651c801a08030fd0004e8802808001cf00e238802c0803ca7020b00804008000c509a980801e080999b002cf4807a0801e8f01a830801217650c002838a1a40002921cb8001e081f9e500131c820e08003d76bf580808008022b700538081da0809f530063d486ae2459b0002a5666140010,
  0x8001af080020b021b290390080d96d000d9881e2073f9400106bffac00f631dfe80024080159b03138080200c34c00016068d84010e03a4e8000e08805f900002c80102ee69c000608073c1005cd080200837b73000070800a0800dd302d24c8026080078d085390803408002091cc21880440800b930c1520801e0802f4d0079cc800c0800277010c4c8066080721900080080646263b800a408015670083f080240b6bb8001e581da402080806f2f00fbac80d2081be690005e8802c023c6000540663f8010c08002c500d020822e08006d9040dac803608000f1080064d01294903a208003e5499df48020019f1c002408010730047548016080078b01a0a0801408082f90001e8800a14eb5400ce2128180078080df73001508800c08075e5000500801c086832f0001088042331af4000e08000d32ba34880665c0864001208005811707e880960809085004acc80280807faf00024c80a408099fb0005748006,
  0x1a9b900022080434f0028448012080642b01009880200800751044be88024080002f08004e10fc58100720800115080014b00e285000430552c004808024bb11961c800e082960b0005d880b21b186c00260803b230005c8803a274374003801d404002808009eb0052ec800e0284f800040812ec9000f60805c08c7ff30000988012080f73100300483720327a0002e0af35c002c161ccc01f2080215b000ce881aa0ac0f402820808bfd000370803415b088000608012af13041c801a080c77f000328801c0805219008fd0804e0288fc000805c3e4001808005d102a7b4802e086e2f10001388032080032b1c7bb4804c081e1990017dc808a0ec448000c041e50003c9c7fc800500e2d08001c124920002a61a424001e08675ad000090801e080019108003a900c265003c08000c7017c1c801404f06c00b20801ca50e1f3080080ace4000ee08440150003b48018034e24007e,
  0x53badc0002080009701c3b88030080dc6f0003388060388bf8004c08001670fd5c080540800f0d224c888056080025f01c00c801208012df03e258803679bc1c004c080577d00c3fc84b00816c0300033c81ee4216b8001c1b03f00044080166f0028a8804808145430001b880969718b4005e0967b0001408045f7001028800a080a54000608020c50e0cb88078080830b00bb0882120801a7d054484812ac56ee0000e0384d400644525ec003008002e7080034701fdc5001408016db04b6048052034bf0001a7a9d5c003c081282d001fc48070080aa17002b5c803624aa58004a08009fd0911fc800c0888ec0054080055700a21480280807a1500174c80380bdbb40096086ee80072442fac005a0800d69002cc080282213100108080030109912080c008048ef0014a080ea356784031a019f480072806df4015c9fa5c400dc093270d00003c828a,
  0x7652000be080014b25be1c802a080ddcb000510800808040b7019000805a9a7464007806f4b4005a0428d80198123d78014a0677a4020a0d1bf000ae1c8e5c000a08001e708003b300ada1002c08063710002d8804c08007cf003c30803c08013d91a4e588042d1220c00207f16540010b32e6c00141733a400a608035c300fae0801e306954002608000c108000e506aca90438302f3800160804e6700bc94801208002a1d514288030081abeb0022388026089478300009480640ad2ec0002080251300d160805848fcf00078a5dbc000360800d01008f4c808c0800c910a0e44806460d4c402f40b724c004854d74c003e08001a3009d00801cb7c528003203d75c0078080b43d0076ac80820e9f70000e8e0c3400a8081125d0001ac80a22032400024080058f3a0f488034080022d02feb0810a0e4fa4025c0800b2d023c4c8024,
  0x8016190250b481c208173750003a080040800a1f00edd880249d6ef000381509a0000a05fa3c014408036f7003d14801e0801421007818806208025ab01961c8012080187f0ee8e0800c0829201000d78808e0800cfb0073748018080008908000a302b6a500c00800943004ca4807a0801ecb001c5880280838a4300004880420801795000d74800c088f3f500003c805c0807f13000f4c806a1b47d0039e05e85c001001b15c001e02a378003c08001915b1d00802a06879c036c080109d00af74807208004495b0d70804402e888006c03cbb0000cc51b38005408018d9029fb0801208043ed00064c80120701480004850080000808005c9066370804e030aac001c0800923388e3c802405633400ba037e600086080d9a900730c803012319c003402cfdc001a08010930048f8802a0cdb740064080385f00159c82580806553014d3c803001e83400bc080fc730002d4802a,
  0x8001fd0075cc80180801541000b6480200800fd107b37c80300640e4004c42102c002c2096cc0034073b54000e0803139003710801c080164f01999880140286d0001215d574001208000c7d8d6e8801008001b7080024b011fe9401a13fb8c001215e4d0005408008dd0c75288082068424002a082479700009080080802b7b008740806ab1873c004a0800a6300f0e880fc080058f06eb60816609416b900000c825403e89400fa08166c100013882be080085100a17c80680ef5840114080cd81000604805a020e900016053f04001e0802b130781988012080e2d300515481101d9254005266b100000e156e1400163976c800de07b984008a0800977484068803e0d9004002e080151f0405f080200d3810001e0952957000014801c0cd9140020666e440046022290008608178210000c4809c081539b00035c82e8091a02300002c830c,
  0xb4c37c004c0807f8d002c34808654084800160801cc90f00fc80240753b4002a02e470002620f864005eaa87e8005a0da22c001a033040002808000ef5507d081440800c2569811880f065512800780b52780024081cbc700159080320805455001784807208002b30800397017d8901d20822b6700047483ce08655b7000038800616c6dc003004e60400240800b2d01d42c802e080139300f4388054080021d3d40d0800e50ed5c005a080097100644080f670bc4c0010081dae3000e4c800c08002bd006204804208086f500e4788018080061101576880085730c8003408009f7008eb0806203334c0004045a2c0050080b821001ec48102080314b014180813c0892f8004a12a31c00646e48040006080008b0b5920800c01f8d800de04b09c063228eb18005a0802ce100455c80402deab4002a08000e33677a08062be54dc0034,
  0x8145d90030cc801208004e113a040803c0a78f8000c1c2750004408002a513a078802ad1bc84000403cf9c001e0d9a70003208035c303266c801e25fed000c0080392f000eb080360803e770070ac801008092830099fc803621bf2800fe0960d40040080170f002b8c81e2084d88061e4847fc00400800119013dac80080553c4001208136210000c8800c0802b3105f59080281b9ba0003e0280ac00f6080035f3802e8808a08010250024c4804615dff8002a01dc7c0066080c09b008bc8801204f3bc00306352ec002c2be14c002e08001e7048f00801e080146f0e4294805ad2aef0009c08d518b0000488074080065b0167b081740b48f802c20828eef0002dc81f4082ba770004ac8010080006512234c800e01bd60006408000a30d31288018026658006e0bb75c0010080197901e1d4802a8385d8002c080098f015c408012,
  0x80040924dfa0800a08501b900006c80c6080103d009240805a02e194004a214f1800d208012b31e4e4c80280a9884001e080002f08000530c5299000e0460fc005a08f438001803bff8084408000d302de40807208089110002dc800615393000360a6c14003c5fc33400266809200096080025f02a3dc80120800d2d008350800a01e7a40036081e5170007b0801e10000a7087534802405afe400024623c80018a6cad80064080036d1ff230801830ca200018080026b16eb10803208fe3c500001c801c2fbd04005a080065503fa20803c085997d00007880680807c19000298801c087950100006080240773e800740411b0003c0803d1f000c98813e0809589000754801e09ddc000100802f810004e080ce51dc2406caae1ef000740803e1d00380880363df1ec0046080041b473610804e08001510e390480cc0f6384000602f4900036,
  0x801c2714170880440800115018d6080100fab0000061657d400120800481007e30800608f3293000024800c0803a7900396c803c0807b0100021c8078080009d080024b19b23500300801849000ffc80060800b2903df388054080044502b9b0802404eee8003801bb48000a08006f1008ebc806cb5812c0006063a8000cc08e9fb9000018807808306fd00037880320810dcb0002a480101150a4006233e5900046d0cbe400920801f49002b0080a0080040f16734080200802a550066808064bd6ac800140816ba1000190805a1e56a4001808039ef000544804c08022f7004614800c08009a9003c9c80440820add00143c80a00803cdd0016bc80260821c83000778802e08006ad008bd482b8027f2404260e1ab00014080010f0570e8802a0801069001094803cb8cb1400060807baf010810803a0803d0d01f80c80508b462c002886e68c0038211c3400042e215c002c30aab4001e,
  0x8c05200038080b03f0001d0802e0801a21000ce480180800b93007b6c803004f6ec007a08000a308001150a1231003a26aaa4006e34ffc000127b2bcc00220222d8002408028bb040bf0806e08008590f3fd4801e0804045010658800c049960003408018df003af881fe0c0e4c00a408096cb000c5c8028327aec0024080501b025a34806e6e47c0004e08019a318e044839a088f2e7000090828808145130007e080981d78f000041be628000c07f8f000681cb040005a02d8440006080741b005f00802807f350001e08092c300765c8050b7de14000a0800fa105154080020458a4000c51c2a4004e038cf8000cc48c50031e0444dc000c0d2e8c0010031ca4000243a218004607059c000c081557d0003248042085a53b0000f080300800e3b58ebd080e0080022d0257508204080089b15da08843808059bd0006e88088,
  0x23240007808257b300101080dc01ba38002a71abac000801c594002a08000430c4d2080280800a13009e10802c080d12f0032f88034080022d0069f0803c0800eef218b08800c0800a2105de40800808000530430308018080006d08004a3050c01002e4a8c74008c08215c9000104805208009433ea2e88030080636d00985880140993e0003a0b4dec000208a0e85000028804e1a8f84003485f674001e0809ef5000168801208005b3002fac80a20800059080ac0800267871c0012087d48f000028810608aee7d00009c8030080dd5f0005dc800c080715f0195fc800c76e48c00ce269120000a08059e30017ac806c04101c00c0064d34008cabdde400720932b4b000038800a08049e100072c8006080079f146658801e0852cf30000b480b408002650a4ed4801e08008db011b98803208014cb021dcc800408054eb00048c816e080033b04353083020801dc500134c810208032e90171b880400487680024,
  0x8018e500ba6880588aea4800205e1c08003c81dc10002a080066501b71c807810e43c005a5c3f0800d2167fb4034e084997500017880640802f5702f910803c355a2800a43c6f700010080006b08001b12541f100480800239041dc08054080dd39002838801e0c995400360802d650085b0801a045db400f471c904004a0804b77001c40814808006530132908230080038f008390800a0800fa7381e0480442e9d54003c1e8e64008808002650668c4803c0800067043e6c8356080249b04db288160080146b0070f880440800161498c40805e0464640014081b9a70002548016080023303e1f0804208005ad035afc8014080030103e24c808a3a76b00022a8e70c0062084ff80036311f2c002e0800ed10b8ce0800c14dca80032080058103b24c8034080016100a68c803c4015bc010a083090014806c7e002a8083890001678128404b2,
  0x65c88000e080023b16468c804e3cbd10003003bf30003440f3f8003c08095b1005af0801808004d5097aa0801a08030cb0044fc800c08001f710e43480420800a7f167170804c080227f000a68800808004630800493008e4900240801625001ca0809a08003b300ad64800802e504003a138708000e10be9c001e083cb9300017080940b4078005c286fd0004e08092a10019b480366e32b800d6080446f001704800c080004308000499e747500202bcbbc006c080248509784c80360815e5100022080040800407080051100e95906ba11556c0012068a0000740800a85838288801001fab80032085126f0000dc802a0804fd90005c0800c080164f008de88010187608001408031ff007120801206eb9c001601bd50007a0803acd0398cc800a081135100091882d8080228510fe28807c0800139080015b013321002c0800e2f294998800a08002ef01b57c802a080062f05b860803c0800013080035f596e39007a199f6c004e,
  0x8005510081d4800a08005bf1fdc58802417f370008a080009d09e54480f66783f0012e080023b6d9e1c8016084a569000048809ea9243c000c0802ec100091480460800a7502cfe88030080063d002e68809608008530de59480c20844d80046067ca400140ee154004e26b1a8002e130e6c002c0364f401e0088bcc100005c816e52cdc8050a0805aa300946c802a080052f0a9ab0802208261a70000cc80060800af300c6c080480b145000482a82e00060ad57a00002080b377006e6c802401d6bc00220800a63009cf0806008015491d37f08042080191501dfac807e01ca7000b623d3ac001c0800dc919da0c8030dcfb3c007a789998004821f5c8001c080c27b000690800208af265000044801c084c00700003c808005bd840106080006bc89ad8823408009d909d86080c20c336404c00d128c0018080004f08002e3033b4d005aae35880078,
  0x4f554002608399110001b8802808000df08001910c29e90096080c85700308480320815aed000b18805a025c2402a60849dd700015882ee080227500513480c024cf5c00042f2b9c007208009a3001ad0800603e22c001e08107b70006488090080158f00166880200ac558001c08006fd01c230801408001390774f8800c28253000a0bcbdd0002608037a3002cfc802a080019918c8b08022080007102499c804409ca6c001633de780060033c48000c080066532784080b6db3604006c080374f00f54482b06ef58c0002588db8001c08003130a82a08012047ea4002408038cf000f84805a080dc27002c40821c080247f0010c880aa0269a400ae080468d005e7880d208003710ac024805a05f90000a0080002b2ed040802a080041b0d12a4800e0870a5f00011080404a88900014080173306c7e880487384a80228080141b042c08810cd289d0000c08212f90002b88056,
  0x909d8c000808005db01eadc8022080253103a5788024080018d108330804808003970126c0800608019b100c0548014080020b007acc804208004c7177da880461189bc00380801367297764801e08004b109097080360801471004b94804c08292f90000b48008c30c34001841621c000a5a9bb8000c2c7a2000260981c6d00001c804608000430800095054c79000c0f65d000b42faac800aa0803e630003bc8312080006b7fb430828e080089b0030dc81d408043b5005f9c820405f84c004608078fb002808800208003cb52fe04800a08020ed04f560803c0801ba7001428800c8645100012080224b001284805a0800aed02aeb880020807d3f005e3480102a55a400060806c0500dcf8805408003591522e0800c08144e9000438800c0824c790009f080602963d0005a081285d0002ac805a0801357271c3880144fd060001008000a3152c40804408017772291a880160909b4008008015c501619c817e50f4f000c6,
  0x7a8aac003cb50b3c0018087511900006c80300e13fc000208007d305c4e88030148e58008e08000652c673c800c0800c890d4d84801e067518001a0215fc003008033d3000df4801010000ad8e977c80b008005090aa2e4803a191820009c977c580030dda048000808c7a710000288028080157f015d3880de0800259020ab484ce08007cd19f0b081b008003df00e8b080b055cb7000400800a314cecf080c627f3fc02821e57c00068080090703b630800608046c9000484801e03b788003c080006b38ecf0801c07f758001a080421f00a0e4802a08036b900299080282495a000206bffe00066061f84008808033b900af14806e08009a34307d8800cc34a50001c080011b493e788062081ae400060804f850004788030245d98004c080008904afd080020801645005e2480761738e0001402664804d84521d8041cd7ef100052,
  0x82a18b000078800e0812947002e3c80281ea8cc000e08001610461b0803408000a3080020b02a7390138036fa800142020f003180801cc900d88083640717a8001e0b3cdc00082fe57c001e3c45b00034084c87f000198804e0805449004254801208000e30800119412f390020080038b044d68800c0aebb000160cecf4000e0812f010000e8802a0820d6b00026c809a0802e3700e8e0801a15034c00340805ad3001b3c807e03dcf80006b46b7c008c15f6ac00246a3b8c005401a95c006c08000fb0c2404869019671400122d85e80154080411100d110804e01f4f4002a5a4380004e08008cb00746480969c4728000c080007113bd20806208019ed0a39ac800a064308002008001f7011918801c01ca10000211dc94005e08005990037b0803604eeac0020080084100445c801208007bb00304080420803ae100be348042036d58003a,
  0x4853280090080024101276880380801ef7023398800c08010fd002270815a080020900804c804219a6e807020800e95029cc4812608000e5010398802a0803c850004bc800e08033eb001078807e08875e30000348006080406101d15080966cd5a40064082cb4f0008ac802a05bb18005c97cb70000a087c9c000e1849a0000a080175d04b444809c080275f0575dc80260d37d80010083a621000588805408099cd0002408060080028300c780801a080aca900028c802802fe44006864f8640114b821b401d2080001d0b45a080f2066bbc05a608004c7011b30802e080074b01cc5c80060322080050080078d04bde8802a08018e501f994801c0800c070017348012080018d0ddfe880780bb51800180800e5d22e168803808004b10079e88004b551e0003e08008bd7de60c8036814eb8005e0800a13099024808c06f83c0028080803f000774800808000714a0344802206d0800024,
  0x800d7949a77c83c4055ee400380800d85003db4804608885cb00012080240800607015e2880080803eb9000a4880420801241000e0c80120800a319297e0801c13648800d20800ceb0de9cc80c20801f67080e0080225b446c0024080059500ad64800ea24e980022080fd850006b4801a0800745b5076080160804bad0005dc802009c31c00480830d1900005c80d60710b800320801a7b1f6e648018533ad4001e080160f0058a8801008010e7001458800ec6d5ec015608006fb0108808094080e455000738806c08004cf446880806c094d2ed000018816408007130363a0857c08001d376b898802e08007c3004f2c80060800ef905d4808002080037108004bd005d4d003a0805c77012c78800c0801709086c70803808000250800049196a81005e080011b44e8e4803c32604c00b6080194901936080721261240034080004703438c807808011834bf0b4800e0802b3302ed788018172e28002e08050e301614c8006651b7000020804b1f00055c803a,
  0x8000c50ddcac806e0800dd3005f00803c080207701a8d880482267d800060818757001114801e24a6100036c8af94003c3f8084000c08157c7000ff4808a12046000249538d800100800151092958807e074d9c00e008002f53746fc8256080193101acd08246080015d080045d03746500a408047ed000614802a08000df669ba8806609a03400163c19b0001a0803bf502cca480460800955007170806e0fe8940058080033701014c80a250136002ba080064907a6e48066080266500cda0800c0806c9100731880a61751ac005a0694f80032080023b01390480240585ec000a08014bd000f1881400801cf90019b8804e080032900c44c80be08000650e0af08056084ebf500007c808202784000062a0d2c001a0e76800018114370004c080122b00ebc880300800335011fb8802a080010708002bd05759500320805aa1004060805a0b827c02d00800b3f01c69c80ac01ce540188,
  0x80025902b158807204686c0012051270001e08006a300bbbc800e0802ccf07a348804008000e308001254e319900960804cf100e544800e0645d001723aa6640302080040700a8688028080015d00d2a880020d21240036080071f042448800a57b874005c03d5f400280be80c0002709c78006c080003b04c6d0802208038650020c4800e05c690000a08003d1027f54809028863c003808095350081ac800c0961b3900001480ae0800599128548803c09a000018c08142610001b8813008001eb025098822e05ccdc0038ad2ebc000448b4cc001a08092c300ea808106d56e340084b75cf4036e0381d0000c0f18280024138a1000642ab0b8000c08002f51b4b30801808033d3009ae08014080017b0ed808805403d250000a08065b90082a4800e08010f30090a080520e95140074083d3750001548064021354005c082d79300016c801c,
  0x5d228002a0806065000324805ab3e380013e08008ef006414806e0800c0700c14880040800cbb0fac2080380802f810926308004080b14d000288801208001b71ddf0c80b0c4d92400060f983800d2c4df1400063c20a8007239d6ac021c03c56c0028080b45b00b01c813e080006b127380805a0800d13091e0c80fc08017e100519c81d60809725001958802402aee0003008001bb02368081267f56ec0078acdbb400120820a000840fd4380010080049dc4936880200801d3f01cb388034583350014a084ec400320802e6f00432880a6080329f01a12480060800de700180080180804a0f013ef080360203f4003008026dd001c5c8032080467b00ef6080f008fd40007003a920008c08020c304caf881a203591c0572082790b0001608018032e70001602eb6c000208031b10058408006080863900050c80840800a7b0e7e14800a08004c1cd72388030,
  0x8011fb022c20804e35f49c003e18366800060ddc5c000a0802db50a516880200832d130006f8804e080842300355c8012111a28005209180c00028fcf80000c08073ab00f928807c123870002404381801be080d21f003df4817412511c0370080006106ab548012670d4000140803f8b04062880be080bfe3001f2c8026080115f022a90826e076aac00084db6840016081f4ed001518802c04ea60008854b7300044c5f0c8002e57285c0036080035f090f00804808008cb0708f08030084f4e7000090802c08349800300801625035728802a08004190d81b48046080142101609880420805cf9002e44803e081e0f70000c88028083d7f9000528800e08029e3008794807c0803d85013af480360801f39000b28809801b65803c006b13800b40c34d001e416cf98002011334800520842a0700005481ce080081505a318804a0803b2d000c8c8016,
  0x800eef0040c88018080079f02b068803808003b9011608808216706400144fc49c0066080037107e310802a6a50c4000a08012bf007b18805a0800a6701ce9c805c08086a500023c8024d2f10400283c2f94001ea30f980048080083f26182880080800f29009808801c0800e5d3dedb08018080f445005d60802a36a6bc006805591c00a208000971b2d08809a081a69f00015c828a0801a21017b3080b2080085900294c8006080046349ecc08144080178d04999880380301a8019263847c02100800449014af480600805d0b00500c8042057440000a0800a930182f4806c03abfc00a2080043f1491f080a401ce88001c415950002a0803cc700131480540d2e04007a051fe0001e0817c150024a4806c01e64c02a408006f7046524808a0885bf7000030815c08004810f60188408030d38002a0bbd7c00141c68d4002e219f3000082922800010,
  0x82eefb0000e08012082b3cd000064800c0806cb3009c1c80480806ef901b2148054997e1c05a00817ee10016b480100800cf1023ae48036080c6a10011a0802c699848005a08af5bf00005c804e026c780034940290005a080090700768c800c0801fe108e89c8024080006b08000c71209e5003c08001af01e30c8018150a44001e0804a6b00703880440c79900372026fbc001008003f11d4b4c80c6080010f01f2008024080c1e10002e8803824b738001e02b9e40016080f2ed000f6080080808da7000230800c08009a3003f08803a08001998adeb48012d00ce0005c080358d051dd8801e388c54001c080062f1d0f94810e0801d9f0a870880ae08000c50a380c80c81cf90c02680800397116f7c8036080a1050008d0801a05695400220becc8000c081bdf70002a0805408071330029588018025278000271ecdc043c124adc001a0802e7f064a68806c24314000300263e0001c,
  0x80011908005c90107fd0046080028708003a100e1f10054080a7800ba080101f0371f4806209823000520800a7f0166d4801808109030004448150080060787344480d2080006d080018d0b7f49016a03c16c03960802bf90034a880840be5b00094080064101e1688026080e243000394801010a46c00720800c0730fd38801a087faff00002c80720854aa900008080ca15cb4c00360a99800008d485d0000a10d0ac00120803cf1020c88808cc274a0002a485cd4006401c0a4001a0803235007cd080880805d5b00054080bc5e8358002808004cd041ad8806c08031f70196e0803008027c10c5040812c0787c8035408006ad0102c08050192260019008002c5c8fa0081b20827373000134803c0fd1a4002208000a304f860802a080d19900099c803e08032b7089f90801c080098f01ccc8806c05b800000648449400560800283008b88808202925c003e08033cb087d5880ac0b7db00008,
  0x80316d0015808046d2db3c00420800d210037b080324211a4006008f2ec100001481d46cd5ec0204086e46100004482e0639624002a08f29a7000048803008012cd000d98808a08044db04a6c4807a43e22000b24120a4018008073c10020f4805a0250380014d9c360006c0800b93021ea880780801f010318f88012080014b2a3554800a0ce8e0001e080ad5d00015c804208000e5078de0802c087aa8001808007ed0dc5b88066b81534003a36b53805dc084c97f00036080f0190440000811fcb0001e080024b16ee8c803a944400005c96e30800120466840066080023b18f448803608060df00c884807e165fd0009670c3e400840a995400066812b0002e08014330463bc8060185f4c000ea6a318003c727300001e08040f700048480900868575000034801608008ad001c98801e08001fd1a7534804e0801f0f08ee608002,
  0xae20f4002004fd240016080266902e728802c03dc0000480800665084c108036b513840010301c2c00268ce7480084147cb0001c18f978007208233b3000c3c816a080064da4f3e08024088f7e90000c8801611928c00240807c070006b4800208019310d50208018084eb5d0000d0812001cb50002808004cf04eae0806008004c10070e080b608baedb00008c801812accc033c0801db701706c841a0eb7780058582e88000e081e22900011c800ad9e198005a080080f095f048006080013d02a5588030080077300586880020ee994006428000055bc0bc80b49459e4000c0d8f6c000c0801b470918b4802c08004bd01bd6c804608031ff00c2d080b4088218000608033470018548012de0e88004e04a31c001e08005770259e080124b3b04002a083565d0000788050c4b3c8001c080b393002a9080421310ac0038054f74004e,
  0x8003a1037d9881c008037750005e88036083ffd70003cc8012080010d0522d880261c4c54000c080970f00076c801208000e508002d7038b61004208001cd00b794801808143d7002dc480061f0d2000941f5768001208244bb000294801e08000a715a338808cb07d400016137a24007a088062f00002081bc0805d550006e88186dbc2ec00820800025125cb880060b2e5401320e72e801c20c56ac002a2c511000322881f4006405ac0c003817287c001e08004c7014e5880480627280022080b8a500026480620800e5d628fa08010080022d00d740802008001cdd82980805a0811cf9003aac8070080276b0b9d9c808c08000ad0e57748010061d4c001467956400de6b7a10003a529b2401b808082cf0004048006423020001cadc1a8007e08105430011048518081426300020c803a1c0368000806624800b848fb8801f2080022d011b5c80f0,
  0x8000f146c7cc809a0879061000030800c705288002a119754005008008f9032554811a09ed67300001080940801af301f4588050080328d008248800a080094f00b97c801e0d0788006008003b9004608832c139c0003ea186004001c0808e5100030c802c0808491000c74801085c80c001e0801ebb002940802615b4bc000401e9b4001e08004e1074730805a4b20c4006c01ed5c009e0800a3d00ee58810e4a3ce4000a02cf5800540800c2f5fcd30801208057b500b2d4805a048a080062832b5c0066080d44b0001b8807287a4fc003008001c9ab952c807e0a4378001e08006650a2fec803408001d3080023902ad8d004808046cf00b9c4800c2823240024087ce40072378030008a0a3fc8300000c818e080004303674080160802a5f0037d4829a080026900efa0806e62fdec0082080ab5b00108080ae1349c4015e01aee800b40de10000e4,
  0x800c7307eec4809c0515dc003608063d901ff38801a54d2a4000603ae08002a0802e0100b08480060801ec700f41880660462bc00a038960401562781f002fa026c04023a08027550059e881b23a2b14015a08001d30d4a9080061cc08c0032080006702d50080180821da50003b080367dc144002a01f45000180800065080013d027fa100180802b6f00463080640803cdf049128802053d748000c0802b6d004670801c080030122567880020801021014f5c8058080383301cb248044090ef1f00003480f4031eb40120080cac3001824804e60bdd8004808019ed0702d8864eac725c003008003fbb7903c8032080024101049880e2080052f5ad83c806eb8bcc80084080043f03ebc080300801ec111c9e0803608003356d1434806623f5d8000a12659400260802c9f00cea880300256e8001e914c54001e08dd14f00005080c00809caf0037d080580e6dc0000e,
  0x157094000a2d2cb80024080013900d140807a08010f344f0fc802a0801459009ea8800c3da2a0004208001cf058c3c805808077e100cdec81a601fae001206c53600070080ec0b004ec081da08001a508670c8102080123100103881a60d47ac00121090580076042cfc000e0810cb70038b080180800511011ae08046344c1c001e080305b00463880501f971800061f11ec001808027e30030c4801e080063d005b00811e211d0400060804d29020508806eb0633c007603af5000204120d0007c021be8001e080085900324c807801eb340332081e77f0001e8812008000ad0acbe882da080015d00f99c802a83c220002a09d2f3f00000c806c08006fb0101ac8092081de81000250801608016e50c858c80a2068fa0006008017b3002a6081c2094e24300000c801a063c9800067db1bc001803ffbc003006a46c00060e8900000a,
  0x660180060614d1800bc01b1300010080045d00411080502ce4f000820a1689500000c81ce03b3d0021c08006fb0044e880c608017e11f95cc804a874468000c0800da35dbb40804e080024164f7cc801208000650fde8080460801dc5008d54808c0805b0f00058c80340804b3101518c80780af19400b6080aa59004d6880d0080644f0141788150024738000208003d708004cd0071d50090081d8a900014c80405806d4001e0800c910358f8803224e6d4001e0800c0b0287388060080038f0045c886463edf3c0018033a5c000e01a740001880f290001601cddc000e038e88008e3634a4011a2123580098152ac800240802417006680804ece5dfc0004a0c8cc006c01bfe4003006ba9c001a080341b00d810807808002c5816b80809ab392ec000e3029f000604980500022047d84003c080036d86ce44808c,
  0xa12d28011608002bdc47c1480360826239000170804001d310000e0afc64002a0913515000020801c126af800200801f99030e788108080dd87000a588004087efbb000090805c080628d0041a883e2080c0130003e480ea080014b860e8080d80b5bf00200080a805000550801808026ad0f97a080280408f0008008383b70001f080be08002cf0164c48024d22b44000c0800e093a785c803211189000483122800058080105101bb7080020809f3b00717480601fcbf400a608070c700ad4080300800119b0bb6081dc5aaf1803b80abd380158080b22d005ba8802e092004026049c0c40064487ddc003ecc0628005408813c5000080804e7e5ecc004c088fc1b00009c8054080636d0039b48026080e383000118800c4814c0001cb4b0b8001e080059900a8fc80482bb1ec00a208000c5358848818e08caac01780805213010f5c809808003fd0172b4803a,
  0x93c04004c08010933e9acc800e020728002208000d303054c801e081fe5b00019880d204c5fc00de0800fef02cf88803623d8ac00a8080003d08000c51e28750014bfc56405c805afcc006e0801d8701511880062abccc00a0ddf88c003808106eb0009a4804005bfd4005c8eae54000a08000f1145b90800e080024100764c800a0876be90000c0804a0fca24000a290bc8007a08005b3004204807008025f7055b8480120800b2317b560804e08000b502b74c8018072d5c0048080f781000aa481c8d21af4006208002c5058eb0800c080502900cb48801e186424008a11e49800dc080008308004250686d103ec4f6e0800e4a5bef002440806d250164b8807a0d081c000c08005bf030ecc802e0a794000183cc270007e080007104a574800c082bcfd0002c48032123f08001252498c00720806647003590804c08f4a8000c08004550049e0803c,
  0x895b8000a08054c500045c807a080babf00191080180800851005800802e080fe270007a480083d4f8400640828e1300008480780800b5d00b214809e080074f9e02a0805a03587c00361e9c80000a01ff5c00060800dab0010e080327d09740030b77a74000c264f1c002a0806d73000310801c9276d80002085b26d0002cc801008002230b09948002173090006c3767c8000c027a6000721e7fdc003a0800a3d708c7880240441c000023fb45c001e0800853868d008036080b4e300021480ba08540a70000a0800c0800cbb0046b880240856d3100004080820800a9f0354cc803c06ac14011a08fd90010408936b90001188138080be8d0028d8829a32096c0160080049d01ea8c807a080353308a970810208022f7008ad4801e0800209008b1081723473940068080035f00551c801029b47c000838f0fc002202d0d8007808c37b5000018803e,
  0x812c53000258801839f318008c376c300022080a597002b8c8092081827b00234880460576e4001208002cfb675e8808c08001a508008f5009141000c04c5c8001c096f30008a08131e7000f3c814cab42c40006084ea3f000068801e0800dcd001474802e0800f0b003360816808005030235b081dc0dbc680208083bc7b00007883f2080ec290001cc808e0802fc30005b8800c1bcf300018080031d3daac0800608001c91042a48030392c4c002a080049d0264008014080077367d9f8805413b490000a080142100a314800208047ed014398801c080006b080017b035ee1000208002514d3794801806e48c0030080543b004d2c80340810cc002408001afa5e5748026080062f341b30800c08029750009888018803498005e57039c00ba08007ed03cbe8805608002b30207ec80b42081cc017208009850135608108080023b09081086f008022a3001b308020080235100bd50800a06317400262e0630000c,
  0x25b9c0001e08000ad13ce9c805a08011a50208b0804e0970d4005a01c800008a0b54dc00d41dac94005a238df0000cd1bfb8006a03aa3400020801421001e2080a60803a130009b4808408001190310ec80a20801a690009a88228080016108003a1036169000808fb78008208001b7a7c49c809e11ab4803460804dd70097bc8128080142f00c7cc804208003fd4def18800408002ab2f7000801e321024000e1801e8004c54dfb000ba083f93d00003c804e08002d701470080500809fc1000a60806a9bcfdc0012152da80002438ed400a80841bb5000164800608117710000f880c404a580008c0899ea100005881441b4060009008666c7000040808841a930021e0514dc00e82c544c02d2563f0000cc081aa73000958804c2e3c50003008007f7005310808a08005ad7cc0a4803c11952c003c8055fc000808000e30436cc8052,
  0x7640fc032251e1f000180893eed0000c0805603a1bc004e0804f49002438800a080004f0ea8f4806c0843ef500030c80b6080122b0076a0804e08012d100175c800407979400e0080483d00057480400801b311c5e04801a61e2f800344c8420004a01fb7c036064b09401c829d064002201f1b800360801b65000dbc80c60cfa80008005ba800082088daf30000248006080034700ca50807408296db00057880521491cc0104111c7c00a2279d7800820802a6d0d107c806c08008278a9dbc800208015cd0a90a8805801a2c80012080004908000bf08019d001e1b8208005a0800b15001eb480b608001c1081c3880d00803d2d015c48804e0803bcb000aa4803c0802ea300db84801e01b8e80020080783500674880f406def000380800503008200821a0800dc91ddc3c8212036508007c067ef0002608011f517e9f4803403884400620801af30ed9b8807c,
  0x81e6a1000a3c8096080184d1ed8688022080ee7b00027c80380814c1d0000dc801e080058101e488802a083b1c700055c80120800fd3007e40804808007cd0195d0803c08017a5000ba880300821b4b0000c8839c0805a95000560804008000e56808e080020800a930092548046081bc610000f080360a9c0b900000c8008080125f0043cc8076080128f214d288134081076300544083ea08005bf36061481120420d800300802cad001278801e080002b296f34801408223150007dc800c08004430bf51c8004080240b029c648002cc196000160c453c0048080bc230012e4803208053ab0029c0800a8ecd34004a0b2309b000008808266c4440092080cedd0002f084962942ac0020067d540046085990b000168801822c9f8001e08006790acdac801e080afd50066908024080d7830007f88008080b7cb0019d88004090cf09000030801296d0d4002c080084100478480120801c19001790800c07952800d00804eaf003b588024026370000e,
  0x18000070800025915259002a08011470097448012080049d008d90801e08007cf002ae480b605c908004c022a70000c08003054f42c8802608024af10a6ec800c5da264002206f6f00032054cac0006911e00004e08003df0800641006045000a0b2950004802bd400036b8cf5c00120809f730017d08002080b82d00043c800a0702780042288534000c0800ad9017694801408004cf21572c802e08039af008e388090080094f00d668804e02450400a20800251007458800c08a2155000060805a0b1da4001e6db750001a0800f434cc354801608056d50058b0809c0818d45000c4882a00800265604ed885ee03a8fc00060d9410001208000d3080015b19c6ed001a08018c7000f08802e0809a6100cec4802677ce700058054d80000809b4bef0000108018178e40000608009a300658c801e08007cf6c0a8880ca080038b05a12c8030033f840014021d24002a0800ec3009218805a,
  0x8002ab7c4dfc80420f79c8001e08011a702ca3c801a1f0388000a08143e10000b4806c080023b03387c80f208145f90001b8828008000b50a87c8805ab5890c003e08ba5ab0000588094080118101b300800c09bda8003e083556f0001248046074b2000120802bcd00b67c801a0801f9d009c58800c0b54f001ae080060d04b21c84880802acd00439480127b6460001008012b90069c0800e1b097400180800c070116a4804c080102b004d6480c2081124f000358801008023510094c880ec08042d30010608004080496902ce3880380b40f09000008802e14ea4c02e8072264001e0800035bb2780801a0801e890a742c80400801c2700c81c80240800f950236048020080015b03e8f4804208447350001c0802877fdf0003c081e2650016c880249d7af0000e7cc6ac002a080015d372940805ecef19c0038080e97b0017fc815608000c1062108802403ed200408080007f03697084bc08001a500b5288058,
  0x800acf00fe6c80423296b000461297d4000c080022305a5dc80080806d25009ab4801e08011c502338080822c0d3c005c2edc54003c0800e8f01c19c80180640ac0036080062b057d708022081e0f100162c80428e97280054086f4150000c08014034168001c0800083089ee080aa095db7f00001480dc0800397009024808602c4380226080577d00599480feb8898000ea765b54042a0808fef000f1880561cc2c4003a14b7b800620802405005a8c80520800e17002550801208002a51dccac8012025cc80006080042704ae74800809c134000608176000240822a2f000278804008002ef02e5a8806808002ab1b38d8806c48c470005a785e9c010c1edc4400c2c11b600060ae08e000346364380062072d0400ba08002955f09c080102f8aa00002551d5c0076080008b08001070294f1005a15ce1c0014081d3e7000244801c,
  0x801a8000608b50c00060e7360004e09928ef00000c80560808c4700468880600800ae701619883f008010f305da2880400408d800620a11bc000a108f60004a08082430005d48040a62984007e080429d000f30801e0800089025eb4804a08004bd00a340806a081c83500009c806808001bb19135c800673bad0001008043000cc080018511ad0883500800301082ef8801c080010108001333def01004408056ad0007b880220801b6b0034ec802a2d7320005008009894a06c08348080008b03f85080c4080254300106880143ba10000120415fc002e081b9dd000a808170426fe0009632428c008401d954000408059ed00333c801e0818ac7000be8803623c2bc002a08001757b9b88800e8c0ddc00242dd2ac0010084c5a100003c8078080006b107034803e0800a97030a2881cc080083f010ce0815c127cf802ac01eed003241f6038001408010034517e08036,
  0x6cea8000280800dff2652f0800c08001f7908a188044a27790001c0800599bcb6f8804277742c00780906e9d0000548302080011525ab60803c0812fa30002488018081aa11000f88807057118800f25fb7ec01920812839001490803a098185f00000c80800805f110118b480160800b7b1dc25080120803c890637a4802c09febc006a08001eb4531208108080473902af90808c02fca8001209880c000a073e0000429490140066080067f017d90805408019450062b88006080095f3f348c80269056b001600806065023af082de08003fb016424815c08017bf07096c804207ffb80006080645d000ecc80c4080146f07e1448018092dccd00000c803c04fb240018080010d080017f010efd0038ced89c005808ebf9300006c80060dc7a0002a552684006e0a091001a4080399b0034a881363e2fec00720b0e6800181d63b8000e02c2dc0010164c94005a,
  0x8001a5008fb880b64389ac00127e4fe8048a03a8e400c6080021d0074888012047004002008005a715517c804c0968f4002408164e900024c802c0408ac0018056ef4001c0800833009e34800e1cbce80036061b7c002404f54400280800c5f011d54801a0800d3d0115d0801c0348a8008c5c7e60009c080f7550005a8802e0858cc000e081c09f0003b0805e080025904350c81f402fdac005a0802501000ec8801e08067e5007f7c80520360d800ae08001d300a374818e0f878003b808004bd9e319081860800f2515063c80540801e6d01e15c80140edebc002408032e90039a4804c05b374008a08096d30006c0801a061ebc0018081f9db00011c805208021af000bb88002108f5c006008006f1016b4480780800b6fbb20dc80162217a80008055108000606422c004e082e5bf0006a081d20255b4001406bdac002a,
  0xbf78800a20756f4000408007cd09d9d4803e0274700054080061103ff58805801c6c80006080baa30004d4803e277f90005a1123e4000a0a3728001e080006508001514972454026081f83b0014c08010080023b29eda080540810505001ae8806008054f7000af880060fa974002a24d66800a80827d9700043880260800fa11f95c482be521840028c20cfb801f408005930034c0804c081bf79000138800c08008ad01a8b080307ad2700072081539100069c8008082d0e9000104803a0800e7d012018801401b52000a0709da000b60803ed70009ec80a21858f0001c0801a4d1612c880140819345000550801c35c268003e08000f101192c8018080227500388c801008024170a7cc480a80f4734006608011a7007170802a0c26340014080297500162481720800083094e90827202217400220800ceb0114d88008080394d01ed48800403b73000620a07ec000a,
  0x82e4200084d3162803d208042610008ac84dc080023b015fec8028080019106593480260228e0000a082839f0001bc802a08000c5091f3880624d256400a80800449003fd48078702434001e0800c7305d4a8801e080156b00fc44808a083154d0002988034081f5af0012c080080801d9f01015080400800097080061701a2b100266cd70c001c99e55c0018c90534002a10fed800080961a8000a08a65400387b0f1c00e20807825003c9080440800305318428800a021774003e080ce65005f388010126b28007a250124007e0851aaf000058871e2cc5a4001208055b7000e5880540871e79000060800c08003a902e788800e30489400180804807001444801008005f300264c80244c8354004e0a46e80092080036d01426480163ab768006c08025e10c7a70805c0804a5702951880ccb21bc00102084617b0000748076080457f019f50803213612c011a,
  0x8002d700a2b8806a0801aa7009e64804408013df00764c804e08006df00eb008040081d94500018080e6080a469001f6c802e2cc298003214b2d4003c046834001e08004cf0058c0805214f1e4005601c8d00018080062b0a5ac08048057cd00130209af0000208019fd0023b480166d3020000c080280d0665b8803808013871c946880363ddb94000403a83c006608001d31c3248800808001cf051de8804808008e97439988480424da8030c9ca4e0001608276f10000fc8036248b38003208001cd0d6544800a021ab0000208005b300bf54803a26ede8001801c128002008018df004a488078c3bc680022c4b5c40020172fdc00a008003b90e41ec802a0800a7f0397e08002086da9500020c807608011f50aa790803c080006b080038f04b049011406d6b00018080006d1be8e0803008002b314a000808c080aa5d0002f880120800fb300aacc80240800445016eec802e,
  0x80355103a2f083c0080f87b0000f080360800be1002f04800808000e50800493013425000c2e3aa4003029992c004608001af080049d00f151001a08103450020b4800609ee9000a60804207013d1c80140bc9bc003008008530177a480180282f4001008009f7059a3c800208649a90001b8803c0800c0b176c90804e0a8754008208018d7000990802c20bf78000cb48ba00030080187f1b7700822824409001a208013070701dc804402784400120801f85007040800c12a1d8004808006ad041fd8801e06c8b400060852ba30001f080167c034400140cc344003a0964c23000018800c0746d000503390500192024904000a080018d16e9a8804e080276d004164804409cb1400c4057e4c03c6084fe950001e0832c150548001008026c900085880780800c4104edf880420ef3dc000e064658000405c9d0003008001990af050803c080015d7426388080,
  0x20e38027007de6804e208013d9002d4c803c08088cf00913480160800edb010a70800608a221b0000b4800c0835479000084801a10af08010816128800960a28a4002a0802c41080d88802208089b90001bc80fc0808cb1000e4c801817ce2c00440802443002524801c0788ac003e369aa000c008007e103cf20800608001012e28cc80400e3fac001e08055b102422880380295b8000a158c7c0008082589d000074800a0824faf000150803c08721f7000108805a080044937c554807408051c1003bd4807c1fe90c052834a6f4037e12187800300801ea10cd57881620805d410155348008c4cb94007ec65858001001e4c8000608cab4000826006c000c08008ad01e104800c6a445c006c6eddcc00280939cc00321206b00028080038f0929a0804a02b3ac004ec87730000608022310015ec808408015f701543c8046,
  0x804ed7001dac801a0800ed5342880807028c7a0001e0c1374009e08046d30004d88028080009505467880189b39e80072080011bc8cc3480200805cf9000d0c802a09786b100001080be15ba0c00aa0807381009820808a080115900664484ec083525b00008c800499d674001a042fb8000a12f444010408152b70002e48028080988700657c800c4cf2b4004208001d30086708002080061127a8bc80280807ebb00e844802c15659c004608b7edd0000a8804ac5461400220800f0d0074a0803c0938880030080008b0278588018080038b022f68808c08006fd015800800a0e3b14008a02a108021c080004708e1a0800c08012530867a88012899b5c00a2056760001e08c6ce500008480260bd398003c0c5720001e01fa44002a08d7d000240800517017ae8800c169390000608a9019000034805408c4ba700002c802a080103d004ec8809c0cf530001c,
  0x8c2b6f000094800402cd0c001e0801537191ac0805c1eb9c8001c086c21700003080742765980018570b7800060855da500004c80460800b9b00b460803008001150800281048fc10056080057702644c802a1e1f40001e38dc2c0004807aa401980802ea50051e4815e3624d002220539a40024080044f01624480300801d63001984801608ab0110000a880b40809df10009f0808c081216d0008c8802208006111889dc80ae080078b046d8880385e6bc800160801ec5009ccc802c4faecc00900a47940016055668005c080222b005b60802a05bbc400c4080013d2aa134800e08001cfb3d208801e080122b0f08cc80106cbb14000208015650577b8806a09fc6c700000c80ec5b004c0414080cea700038c837eb83c4800460802b99003b7c801a080386f001378801808037a90048e8804c08008330a1550800c3413b8002a08000a302e14c8012080c64f0005a0801e083c73d0002948018,
  0x8633d100012c815c080007188a76c81fa01d54000a68c463c000805cad4006a080082100e0d080420800c956a188c806e080d42f00037080400300f0015c5218c803181c8a38001a080010d731af4809601b3c8004e5fe12c0004080011908003d7013b85008c0e713c006008ec9400520801a7d00ade880020800dbd18916c801008161a500105c80ae0807de90016c8801e0800ec300eebc8002080006d024ed8800403210000021d513c004e08012970023e081da5d9fa400820804483008a1881dc0b323000c401a6e8000808001e706ae58806a1f8aa4005a08b2a41000030803c0834e550001f8801e085cfd10000e4807a0804e1d03d1088036080340107de84800408019fd00e604803e032348005808001bbc5f74880ce08009fd002114803c08011e706793c80104e3b94005a29df6000de0801d7b013854806e08150c1000188826801dfb8000c08001e708a2a0800e,
  0x507f24001a7a09e0015608004e103110c810608003b90e68f8847c080245f0635308028b1b0a0001a0850543000034800c049174003c2e7a5c003608665bd0001d08010080f06b0020d0803c0800a8136d0f8806c08003131fcec0806e080875b000344802a092450001608113bd003dd480300800bb700d2b4808c329704008e465630005a978a1401d40850a5b00021c802aa72aa0000c0817a1d000e58809208003050ddd4c80120857f2900004080060a4bcc003024bdac001c083a8f10005648026080092b27c97080340800f4d18a218804a0800115093de480060800d79031448801646679400740802d89016fb4807884e04400542a91dc003009d24c033c080135d000f4c80b4080249b001b7c814208002810273a880e002e4180042081f471000604803608046250212188028061f6800080800355027d1880100806fe9000918802408062fb001ce0801a080526101886c80a0,
  0xb3fa0003eabab94005208548390000c08174076758025e13d72400cc08029e301d1e48032080931f0012e08060421b20005208004251382648006080470f00099080900800337010470800208022b70073cc80060278800070080028d0f19e0800803d6d0001e0803b5f003b9c802a047c00001e09334c003a08307bd0002d0801803cde0005608021730830a4809a0803a5b00c0c0802c082bd750000e880f634d91400f008014d501bd0c822e080c1e1000740824008000890a88c082d408009a300cca880120801c271b7fec800c0802b1300eea4806e01fe8000760800277036f2480cc0806241014a0c80240805d4f003d2c80082ad7b4006008069e3006f64800a08003b3062910801a3de8d4000a419cb80018080214f04c4b8804e4ad2ac0026080001d0f6c70800408022e5141a38801408e5495000040800a0800713005e14815c08063d900036c804208025cd029970806e0324a40100,
  0x80f4c3001bbc80280ab1440048080070900e3f480060800713348090800c084a08000c0c6060002acdab440006080005309fd80805c0800fa701431883ae0801a7b0014cc8024584a94001c0803ad500db0c80360801b551a8c8080240800f2500a1e8801e2a6d74000ed371a00016114cb4002c12c3bc000a080026b00a6c8801e985d340018d98bdc0012087f7800020245d40012083248f00005080d208002efa2a77480ac08137d500162c805609ac8800d608016e106975c837a0801f0111b738818c16e610000402a1c80044082cc150000a0800a0801e3d04f3bc80145ab7ac007808001f39fc644807008018ad174aa4803c080107305456480e408071c901253480202d84c40238080008908000970750e5016808000fbcf53dc803e058eb8002e139b3c005a4dad980002087df53000104801892205400360801b730b96d8801e0800125080018500e5cd0046,
  0x17d720004a21e26400f019354401e4080065b00414c8176bfacc800a83fa2c8001c0809bcb00063080140c37880018080044506071880760800d0100a80c80500802c6900060480660821f7d0011c0801c60c40800180800151080023300c2e900360240b400060701a000420800a99075d1480440800581008a4c809a0804c610209a080080811fab0023508148662e800278080151f029f9081da0635b4016602a870005068b7f0007e082650d0001e4801608001852cc65880503d36780022080a5290059f48090080013d0a758c825a08000e53c8750801836c2e0001008016d31dd6c080120800137239154800c091d31700003c800e0800287009248801e1d821c000a9ac66800a4080357d00c9d0806a080035f012fb480320447e80028081116d002e088024081d8000180804bcb00999080380816e410015e0806408001fd07f96880b62012ec0186080026b069ee083d2,
  0x87fa650000cc80ce0804e37002920810008607eb000120801a080204d08e0e4800a55345800140806a370007308028080316d00096080180800a7f248610800808003a9084fe0804e080074548fae48076356d78002408000471a511080a408060e9000a1880dc0813b2b00327080a20808ac700819c820a080f1e7002a1884740803a8701d850802404f188000e08063ef000f44802a0805fc50008a880060800d55001144803c0801b370076ac80b20800cf7034650802a0329c4000e08007c91297c0805e080283d001674803c08006470041ac801e08000d3012030800213af74006601b680000c095968005433f34000240218080006dcf6f400c00801a51070dec801e026db0006c0806601010838801c5879a0000e021bb4002402fce40010086772100009c8126080009d080017b01deb1002408007cf02b6f880b43e48a0007208001e742002480b407080c003202ce10006a0800bfb006d44807e,
  0x80cb05000478800408001f7056850806655284c0012080033d0193808060117fc00060080002f080009514580100bc080025102d1288006080028d1d39d4802808993fd000084807848f4d400062b4b5000240801c8b0018d880140d5ac0000408012b3000c7880365d2b74003e08b1f00046339dd40062086511d00008080b8084fad1000030811408008f90a6458802c0300d000880804a2302d48080381a2630000a1000d69005184800615ced000020804c210007248048080033501eb3c80d60800ad90030f0816e0800d8105fc4c80f608608806382b7f18007e49a39c004024d4c4000208095ad00350880040805d95003810807e08687400866c9a88004827cb0800f00803167010e28800a08006fd00495c8014080b0fb007f1c80160a06b0003808b67bb000020804808002d700569080280811f4b0003c08030080e177000360803208342e900010c802a1b7bc80016,
  0x16c554002401b72c0164081a2a3000314825e08006415f9b008016080016737fcd4808408005d505af9c80425a0348000808002ab233b288054032990008803d380002089684001988dab500048080283f001180800c089128b000098802813dd18003cb3ece000300515400012056cc4004a0802851019be8801c02e5900002367a5c05ec080594d00cf8480ae08019930058f8801a801cc40040080229101d0ac803e07826800061af0540034087cd4100006c800608a2c17000018808403a7a00030807900000208034190015a4805a0f8458006c25d75000281133a0011a1cf41c0026055ca000646bd22800020805b4b005744803c080003b08002590df1ed00160800bc30090f081a6d2b96c0012080061f010b408024782ee8001805b50800640803577000480808c6858c805760e851c0102,
  0x8005fb5f10908030d64970001e0fee7400240802fb3001b848308305c1401bc080323500ca0480100819db90000b48104080876b000ba4801208000290d3538803454e2500014080006b47ca98803a08004d5007944801e086b50f0001088060080279d004ff88044081bc5f000a3080100809073000450802a0800bb900369c8032080d7a1000398812a047b14012208014590b8c0081380700d0004608ab1d300003c81920800a674973a0831e18809400360f7ba8001408082f9000bf0805808004450faf2080ec080052901a188806403f9c0000e3decf4002823abdc00440229ac000c02d34c000c2bd1ec007e080149f092860801e08007cd03df7c80820803637011b2081c208006c541f1cc81dad677a800440800043080032908a6e1003c0828907000308807e081325b001a3c8028804f84000e0da9c0002a809ac4003a082619d0005b8801a021fa400162930880066,
  0x23d9f00092d6a74400240c15340136080006506583880b68aa75c009c087847f00004c8034088a29300003c80d2d508b8001208024f50028d480380800ed501e454858201dd70003a7bba3c004801ee0400a80803f790080dc806ed8e5c0000a0fb6dc00260804fdb002c60803008001fd24c88080220800f0b005784806208005270f3458800a08009e35f409c81220f3ca00054030fb8003a080051b245b14800c0964e5d00000c8008080777100020c8052080274d009e88803808032f90154788094080103f036ae0801e080472f0008c4807e0a6b78014008096ef00e9a88042080078d09e23c81900809e230004ec806e0c95680094080238301bcc0814097cdc00108080094935d4308082080153d00ea6c81820801ecb00dcb880460800cf189df6c802a4b124800443fff4001500c84e000b4080158f0adca880220800a310075fc80020804db100b09080460454d4005a,
  0x16de7c000c5aefec0084080bed9000274801608000290610b080180c3de0001409d029900000880604ed0d80036083463d0005fc806604ed4000fa080142f1813d48108148fa4034208020630279d880240805c050028b080140bf0c8005a0804031001d2c800608009250322a88054080077900446080360800a130c2c3c803468174400300800f5b018a8c80f054c06c00e605c900017805de1000a408249970000f880b408549b90001a0801e01da14000c0802a9d002684801c0811f2d00086480064ba278002603a954006a080258d001ae8805603b3b400640a8294006c0824e710000fc83c8080014b080015b00ca1d02c808066290164ac80200809c490033748088c9a64400680850dfb00002c803608034f1004cf080340800e1704a088801e3b38140012170bc800200800709003ae88004080003d08001672c92e1001208080e10159cc806e080249b0e0de080520845a750000548036,
  0x13257c003c01e6540036080060707f57880080800c8902105880700801df5154d28804e08001eb097ca480080804b77026b9c805a3b15c8000411acc000140815e99000cc8807e04a95c001e0822b830000a08018080993d001f10807e06d45c000c0e0c0c0282d13cc801660669fc012208000df08000e916ac19003408001c90800641008d6100a4850b6801f003e86800e0b9dc68000608005570082048030085ab6900004c800a8b7e08003808007574889688060020a68004c0802903031dd080964ccd7c005408012b9084114801803621c000c15d8e400ae0800283015e5882060802aeb0017b4819001f5b4006c086685100003c813425910c00a2098af8001e1ae6f400b427fb1400be08039e5020aa8831e0800a93008724801e08000ad6639f0800608000d301196480262d4eb80010080223102cc58800e3b1d9c000c08000b508003fb0629a50054,
  0x80e8310022d48098080038f10aa048672080004908001a50975e10058080666100e130802408025e10014588054080015b080016f1cab8100360803cd1009534800cbdd884002404cbe4001e058368002604f724005408001b709bad48052080013708002cf017761006e08006f1041ecc802808f7fc004a13072000ae09a7840028080026900afec803002a33c0072080029320187080360808df500a4f4800e775bb80024080097701592080be0800b2d00144c80360801f0d0086e880140800313007b10808295c484006c84222c007808000b3080010d094585003e0805bb10074a88010080ba29000138807814cb68001e0806c8f01635c801e7f8d80008c02243805fe080094302b11c803208031270005f88052082f9e700069c805608001eb110198801e511ae40076080139f1c8c90802a0502bc000c080ca730001448066080576d0269888054094b90000208ce8f3000014801c498b04003c080062300f02480c0,
  0x239a800180332c8000c024860004808007cf280db0806cc58438001608009a300405c800608075eb000240804a08243b300016c80d00800a3136c2ac801e08036af007cb0806662274c01642bc9340004d56fb401e60802f11035e9880020806cf50036ec802221e0a00068080003d080080f05987100182d14e000dc0c15d801860800529039c5484520f0958009a72fbc4002608015112192d8801208008e1289e2c800c08002e300d084804e08001d3080026b04cfa100ac080044308004bd00ebc900320800755062944800c08027af00771480340800b51001974800801d60c000613d758001008296a1000498801208000a7586f8c8042080003d1b4bc0812206fc1c00660800167012bb0800c519568001c0800269009ba0800e0815ae1001484804e12e1f8001c0801039196ef0810e775074001e1ec0a8002019bf880052035964006c080cbd700077480140838c0300077c8100,
  0x38e85401449171b4005c08068e1004e34803c1868fc005208202670006c0808c1c7df800640205e0000c18ef88001e484bfc0014036cac000a2411100008080006505f0c0803a5b95b40026080006708001754cf701001601fd4c00a408005950092b480b2046f08010408085fd000da082500803325001c8080aa40402c03820806fcd018bb8804208012cd0603cc80240ec2a4001a04de1800c602c39c005201bcd800180acea800061a8524005002a01c006402763c00e408033f107421480a2080df37006c48800e0408d4001e08006537e719080100ac35000500822e17000230800c08021af006758804e56b6ac001208003e5019d78801008010e700262880b0080004704a038805a0800a670040c4807208008150ce9c085b0898e6000140801247182f6880a0082bdc30000788054080834d0002708008292f40000c,
  0x1bc6dc008a04be200010080019114bec080360b1fb40024026fdc00060800d87330180802c08046450023d880061dd47c000c01d684001208056d5015c20804e7e82b400041050e4003e4001c000f60800f67007e7c8046080089b5ffc5880080593980126d5dd2c021a6a07e8006e083abef00017c85b2080012500d25880180659180006080189d000e2c80785b1b3c00347e29940012d244400018080018d018930802a0800683002cac804e080127908a4208042080d5b9000444800c08002510273e4801208006f75f472080dec8f5140050080f59900319c8034035094001a059e18001605b7ac02fc08004fd005b9c805e0801139003768803c081355900021080200800f6b00271080040801073045318801e08001670788f4806008096fd0001a480620812515000a48801808687f7000088808208045af039b0480d2080003b316b3080622d251c01a8,
  0x80011951a4dc80080457ac002abce1480096081ea1f00008c801c01d58c005402316c003e13cf00003c080388f06291880060802b8d002d8c807003e6940044080489b00178481d4080a17500205c80523f06d8049a1b532c02b81795ac007c08040b700039c800e080045d07a410804c080069d32479880247a45d000180801e170a5c00801403cd580004083f54500009080fc2d4068004a048e7400240b73140010d402ec004e080044547d6c0800c0fa0c80012080018506441c805008001f300abbc8010080083f01a79c80ce088799b000028801e08079b100125c800c2a4c24001c0666840020080030199335c82080861d0b000084803c085e2670000e486660800dab00a39880860800f4f00151c800a0800ae7292f6880720f38dc000203c280000a080049d00cfe4801408f2173000014803608068ed00122880280800c9105d0a880b425d5200056,
  0x800029080013d525c410030083f5830000a084e003c1a00018080037700ba508010080296f00b7308020734ab0005e235bb400740803b23000c1c804e0803c85002090802e080e81b001e848012a1b1d00038078f20004c0800265064c9880ae080075100ddc4803c031b6c004205c910004208051f500317480320902d3700002880b40800ae703b1a080400801633004fe0807214a5c4010803939c00240803023003c54801808001370339cc808c0801d87000afc8058082702300038480789b77ec00b408010b10ce784808c0b4d3400be080009d02fd0080d2080005308005f30657fd003c08002416ab7ec800e08002e7034df8805a8fbf6c004608000fb63ec588062173794015a03b310028a1b235c01e4290cf4032a089313f000060802001eca00072080f87b000f04800c0800655028fb480040ddcdc003608547df000030800c01f608003008031610012a880322f6e7c0034,
  0x889f70006c0802ce301b398801001d928002a081b6400546883a40018108a2c0014085702f000034800a08004551c7c70800c43b408002a08020b112252c805c08ddcfb00003484c208034970119c8801608119890002c48036082b5830003308042080018d08002a103a08d0044059b9c004608000df0c42188006361e3c001408303bf0000ac8004080259d0ed7bc800c0806c3501530c801e05f0e800180801d350265f88098080921500b6a8803c080366102ac10802a15a4ec01cc850a4c02100800683009ccc808a08006177fd0d0800e1a6a640016080011b08003770172990006080013301f6bc804a0c68080010080ba410039a8800e17da2400940801d990372b4801e08e077900001880200800ffd0087b88012175edc00120811069000fa08034318f1800120800e9b0b50a4805408a66c010ec179d00074a19708006408006df2c3b2082580800df300a9b08002080035f01388c8276,
  0x8150df0006c88018080306709fe1880240800463033170800608006bb10bb9c803c209a140036b5bbe000220810edd00228c815caa544c002a08013070019b0804e033504005c081b6350001248006080166d000ad0805a0c692c002a6d26f800460800923002634800203f878002a0c1575700000480180800257006b148006068a58000a0800dfd0cdf44801a08003050b0a40800c0800509ad2598808402eb20007e8dcb9c003a6ddf700024c1d5080038080089f0f462880fa02097c0098081b00b0005bc800a0800af1002040802008025190021808054bd449800825b1c1c04341ea91c01b408022310842c480aa0800a7f0475908070066e7000dab6ecac019e08005a70034a0803a080549d00707480060437a0000e12fdc4001c080047f3b202c803e0800e3b023210804c0801c8d073188808c01f120002206b73c00562596700060,
  0x801ae3053a0c801808004810523748056100000d08000897139010066081643900061c8006080094f032ee880b408000c1053a40809003fee000340805c51003ac8800808014e300285882a6083a5e9000104810e080844f0008c080ca0753240012c3ab1800e008407e700029880c608059b30074748238080028d063eac803e0802d1d082970806a1515cc00740801229041b4c806408042dd02f12480120801709001a588120080161b061878801808020e3001638805a081448500018c808c0c40005000004807608008e909e40080a2020694004408025f9001e9480060848f43000128801008032150078488032080159b0047ec801c9b1f9c008a568218001808025cd02b8d88120086bdc70000a8820408005811780208060080683b00f3608050081d43d000080804207ef7c000a08116b3002508805c0803335081fd0802a086483d00007c80cc0805e9f0028cc817e080004704e13883900800ce50c17b88014080251301df0080780fde100012081bb950006f48012,
  0x8586b8001c08051f702f9d0815c08001a5009948800c5bc08000060800aa90536f48092080c655007250803032dc10000a0d67dc001408602c90000748042080081500917080241fd10800180804bb5001468805a080002f37a1bc80240800ffb00106c816c0800f2500b12480421204e0028e02c87400ec082fec300010c8024224e94000c08d3c9f000044806003602c019c09026af00003c815c0801d7100089480f009ab35b00000c81920804a890045d8801808041e7001bd88056080035f02f9cc80220800d03001d288032081b4690004b4800608002f50050c8803c054fb0001608030010022d4805008011a1005bfc8142080008b41df00824004e48001c4020e580006a52b24007e084650003c0804e9100a738800408021f501e930805c0801d4b002f0880c608000e901e7c482084b13d40182cee55800041e2d30004808001190ff7808050080143b04a1a0804608006796fabe4803c,
  0x81556f00093080aa08560c02e606eeb000200801343001330803c080004f0432e88046080059315cef4803008001a305904c803639da40004403854800940800ed500285080780320a000500800047080013d04b281001c0800509004b48800e080025900604480a80809da900e54c84ae5fad80001e08098f9001764804a08082430001d080300809d5b0065908016080bafd0003e4800808033f100588480540810ccd0027dc80405c219400360801231001c80801208002e301c32c801408048cd008ffc80220801c2700b97080686a02e000240d1e58002808012fd2b1e0880c8449d6801620801c2d05e51c80180800e3502dfc4801c037adc002c08b06690000bc801c08000c7016434800c080018d03fd74800e08038470060e88022087313900009c807a08004930233b0801c08001c1025f68823c08000c104796080c4881b98006c08005d1017dc080780808bd90048908462b2de8c0078300bc400260801da5000a308024,
  0x82c11f000110802e0802629003d448024081de1900054c818c0801ad500e40c82de01c07802204eb7a8002c03808000605996c0002a080019901d77c8076080a5f7000180800608002d7005fac808a0800f170335a0805008001c12d64c0803a0804f7b000384803086322c008ca14b14020e08029a701342880360869dc0020080011b61addc80540800c070a72fc80b808069bb01e324802c080f3190019f4801608000710226b0801a0800c8308cc448046080037305a4b080020800313078a4c8084080021d00721c819013b53401080b73fc000e0803a4b0036688012081a32d00008c803464d754002a8b9698003c03f00000c8516eb0009408009f759b15884260ee4dc005a080003d0470588026080058106580c8028080020b08002dd01bffd002007fa24005419154c00280805e1300066c802008000f102a0bc812624c8780036080613901c83480280803d190131c4800208007130800989001fb9001c,
  0x45058c000a0233400090141a20007e94e5c4000608012bf001b78805608068d7000334801608017410507c0800654ad34002a080019108001a30943e1009601f46400120801da707a010807a0229fc008e0801fff0baf008024080062b0154388042080003b0830dc80360803f790190388056c63494003615bd1002bc0800b6f0a26a881f4080239508bf9081c201d48c002408002830c625c805a02c6b0004008050b700acb0802a093b9c100003c801e0648c00048080075702d09080fc080103d225e5880449c7bd000160800a8140848c804207800000480856aa3000030803e0802c5900155c80582870ac000c08023c901463480382e5964002808004630050dc807808bf55b00003c814401eb6400060800407023988812e082d5630002ec80ca080127900e41880323b437400360824b6f000c3880061cf45c002408030590029cc802255b2100032080346d003efc804e,
  0x8079b100f150808a084207d00036c800c93f29400f008001f702327480086fe734002a0800fd9005540804c0431e8013e03932402e814c1e405640c64d4002a08a54f70000c080188c36d0000e085717b0000ac8024180cd4004c0903f4f000024805408000df1a8014806608006b90023a08096080c93700099c800e080a3c7002078803ccbf5a0001208008dd1aae5c801e5000002756d8ac02ac0890c00181566dc003c850d8c00040800b114b825c800808007b574659480125ff21800603cd3d8004627b7cc001263f708008405d3f000146b38a800600801e89003728801633caa400500806d3100272c8364080036d01af04812208020e700113080dea591c4008a080079d84a1c080a82b58f001320b8467f00000480cc4f97ec004c0875cd70000248126ca3ef0002a0832ea900012c801e3d0e00008c08bd307000028808a,
  0x9076b00014080079f03ed388006080475d005a5c80d8080037700490c811808004a90257c485580800a610a9374802008000e501714c803a0804ec10059b880a2266934000808261110008bc8024080169f007ec4801c080055d00752480600800dc700438c800203b560001e083e2f90001f48078244dfc00120800829006dd080060a65d4000a08b9ebb000030803208175e5002b3c800a1f708801a001bd7800ac024ba0003808004e101d6b0802404340800120e33fc002a0802221000e5081aa084dfed0002e4800a08007c90046c8853008000c11bbac88034080045da97f4080120806c65005ea4807824fe340036082969b0000c0802608005110b064480cc0800d0f7a94ac80e20803f6702b188800c080175d159d80808a080077301020c803c080ef2f0006cc804408002ef209074800608000e9acd06080280b45d00030080285b072b1080120b322c00020803c89007028801c08000432827b0805c088a3c50000688034,
  0x8019a905267c80e80bf664034408036b900184c8018dad064003003c0ac0010114a140066080009715fbd080026b97dc00ac07b474000608000df35f59880a80289c80032080013301416480180808ac7004e8c808a080059f6747b080722af524001c080034708005570089f500840545ac00780883c05000024803c76c32c005a080434f002f70804a0804997006d54804c412e3c016e17a5e800fe080014bc708dc8012034f18000c0800a610b689080220d1634001425067c00180c688c008273a4900140080100f0574f084ec0806c35004e88803408003f132c7f080180803cd10006608066080218508a35480c80800b1117ea44806c049c1c00040808ebd00231c806e080bbdb001c18806008005b300ac48802e79ccbc005096e1a40010080011b0753b48014080d7db00193c80640803541003804800c08005510090fc823a4a7ab0000608012fd010d94805a,
  0x6ddddc002a094b2ad00001080c40800fad08d9a880566328940010109bcc002008027c50713d483b408984110000648396032f48000c0ca210003a085083d000054801a08000e508001eb014999010009e77800181272180032030e140040080166d06998480ba0258c00024119838008408e0b0300003080c008003e504e8108018074ac0001e08043a9000534803e2d1e2800c0080dd53000268800a35f5ec004812693c003c080050b1556dc801e08196bb0003908018080048108dc00807e020cac001208008cb4abf20800cc5c32800123b2a64002464589400929d8e08006c0800f4d03b360806c0800ac11b375882d01c4008022e0800a7b013bbc805e0823a0b000510803c05f74800480800b1100826880188302f8000c11f580003020d7200014080038b08008ef0054e9006a5b5ce400240808da7004164803002922c002c,
  0xbb67470000048036286e7001180af98001dc08006cd313c48806008105230036e8800a083a2170002648032080024b1807f080a608038a7001464804e080017508001eb03175902b8091c6800f60800bb7005a3c804808002510328448020060394006008025930d3cac808a065b28000c080055d0c017080120800cf1082024804808642a90000dc802808005cb002e2c8014027484001c02979c006604f92000200800265080031d0199a1004809ae50015c08adee10000b88064081091b004e9080a23212dc022e0804ce10286b0805c080025f00c2f880900a84b800fc08023b111d6e0800a08012bf002db483ae0e72d00020091390005a210e24006a0801a2f007ff8802608005db00821c804c08002bd230f9481980807bef0004a48008083ed1f000064804e080fbc50004b88006753fec0010080002b080009529d1150098ca432c001608004fd00b8e08038baf130005451f5a8000a08b565100006c8038,
  0x80008b080018d0ecf89005a01ba8c000e04494800120501f400281398cc00140800653039f44805e0804fcf000300805a080aea70002dc802c40372c016c02ef14030008016f701d9ac8012030fa8002ca9f5a000242179480010080000b88ca28802c0800eef00176080240807ba900086880240800a7b00cdf0801810000293bb8e0801216b54400302fa92c011808000ad0e6d848090080042501c5cc827608003373c52e080c6080c88d000804800208000e9021050803608006ad005eac801804df84004809fa0400e248b520007a08003477a8864802e081630000e03ef9c00c44894a40002080c577001b0880467c6c4400aa080130d001388800c029a7000783b980000122516ec00ee08000e50426008246080c719000fb4803258e0d00016135054003e080025901f898806c08c54d3000070803a08004c78712fc8044080102501b644803c,
  0x3897b802f4034d2000a208000892dbb6c803c5361640066086b5800120800a7f259e8c81680800dff002d64801293ed8000520800301011184802608000e50175f080401260f0008c0a40e8d000008802e08016db0062dc801808188270000cc800c12a1dc0036080078d00bb98803c069750001808012fd0132c0807e0800427176f648020080eec900161c802208007eb018cc080084b3fb000780406c0001c08000c10a930880ae216f84001808772c00b408010c12df05480720801e13005d9084b22b479402a603050000a0308c4000080800a210115308012b4ebe400240802ff50142b480642a513c001208f0fa3000018802a041fac00420802b4b00078080a4037f88004e081962b00018480300841ddf0001cc801e59fb00003a0806cf500314480240219cc000608a9a8003c080101f00ce4080320800b6f0059748030082202d0001c481ea,
  0x30c57c002a5aaf80005008018351395a080104a844000125a79bc002421d79400900bb41c00ce510e9800044dc7f000600800eb101e27080242ca3a8003608001010800191016df500546f3294002a080085902616080da08002e37d3b5481f608008051ba08080783059d00062565b8c002aa0b65800b80211080030082c6b70003d8801a0803cdd0003ec80340808d7900cb34808628a900025c08002810b44c8816807ef7801ee0807cd500244c80de080325d0048a080828055cc000e0802fcf022840800c069fc800460810b61004bb480320e832800160a9827d00000c805a02770800120800ce300155480480800aa9026d9c8002080032900bc60801e08046b1009c34804c0802b3102ddd48084081877500009c8014081d1850002b480060800067080013308d5310082080094900a3ec8018082a45100008480600fbb140050080067f1bb5cc810e0ed4a002ac,
  0x80743f0059b880082d91780022309bf4001808000a70386dc81040800a8b02772482460800d79064a0080900806b87005720801c080972b001e18800c0802ce1038df08044068468002a08006d31e9d7c803a0800fbb00144080c80801981001870801c0800955001ba8800c2784600048080062b00399080540881f25000048800e0207ac00dc0800f95003ce480d2080033700d95083c8070760002208003d10112d48014081863d001f0c800408000ef045144808408002690651e4804a080085f002e30806a0c71dc0066af077001405921f0015408012970ca9c881e81e0c5800180c77d800a008000f108006110195190008038438004e03e0e4001c0806943000b6480069fe5c8009c0ae06000440808563003d28804203abd401683903d4004e080026b486338807847f3f8021c080e39f004fc080520800827005f3480260800d210050b0803487b8c80038080b5ff0005c88052,
  0x5a0c5800f4369bd0004a0378bc01fe43b76002260801583006eac81ee264d48000c0579a0000a026bd4001208106c90010f880060800233008574802a0803275001ba880142bd720001c08015cd1456c8807408003e5008080801204b944001e0802b970b25a0804c467f280174080019904db20837408000c54cdbe8806c13ad20001c08008bd0324d880260809e230034f4802808013f90a5bc48038483bbc0196080010108002b300e7910062080302909a71482acb92a8400c452b45c002008039e5009844802808001e7653f4c802a10005170664c88014080ac2700184080340c28680012080215f0082d480f208157a50003108022080008b51998480240901561000054801a02aad0001640fcbc005c61f4bc0216080358f00a580825008081b30005a0800e08041ab00770c8022bef680011a080015d02a594802a0801c8b0bcf588074107470003436f2b80048,
  0x621318001215addc002a800730003c0803b5f0061c88044020a7000fa68e86c002003ec2c001008001eb08003a902bd7d003c080016105ee0c803003dee4000c08016130024cc8008080387d06e95480180aac14000a0803b81018018806608019490069fc806e0930c9700001080a6091f8c010204cb60001808003a14f5810801403f848034008ec465000018803808001af03c0c8801e0810c4f00015480160801d391636b08038119c800018049c700424156f78003e022264004008001c101611c800616980000bc2e2a8800460fe3f4002601b530000408045f5042ac88012080042d06addc801a627df0000408013570dd44880260dbd9400640800185129e04801408002832b1e8480700801a11007794800802ce0c0036080276b002dd08094081a66b00097880840800b2900858081fa1e66940126080010f080025f028941004608069830141e480ce,
  0x805e69000a5080ae045774000808000ad01907c804e4edfb800b2080f6df00089480140bfee2d000004804002b2fc000608012cd042e7081320800cb3493d64801208044ab0008b880145a86000006973fb4000a080019100c720800208023f300094c801e086254f0000a0800c1acd8800c04bd4d80210b7647802b8080010f08002ef010379018639aa74010e080015b020cf0807228cf34000c0807fcd00aacc8028044754009c1c758c0032082a0d30000c8801e08003010434cc80ac0938b4100000c80301b8b2c00321904b0000c080c1db004b388082346adc0032080147501b5f080dc08000c7300fd880420800a9301dbec8006ccbbc8002408000972b9800802a20c43c000c08004a300528c8380080040f08695c84860d019800602b5d48007c0800cb50ddfd0802017147000721cad34000a080c06d004c38800692528400680800329c29ddc800a,
  0x8086b300573080ccdafbf8001e08002950e50d480440d954c00245ac86c0028085689d0002ac8018565974001e08006df081570804e448af40014087d9e100017c80a235def80064080008b25b900804ebefcbc00d221444000622467dc00460bbe30002008724a900005080040f4158001e0801543000c3c80188b785c000e482260016008000b51213e0820c760e680426080071f0077ec813608010b10b04f0800808014d522cf00802e798ad4000e4ff8c80018081e911000658808a064fb4003a080010f030f908098080708d005aa080fa0807e41011a6c8018080258d012e04801407c60c000416a85c00380803a4b00046c803c080118d002aac8028309c84001808001330c3954804224c120001203021c003e040f40007e13039400522e7ee001d40809c6700c28885f05f80e80048080042d34f4f8801c,
  0x80d09f0059bc8042080061f0209c880100800595004db880620800a75002efc805a023060001c0800ab5002c88813808004930a5be8838a0800c111d679c8002080009d08003130cec210048083450b000850804c082fe0f0001c880203b7838009a0791ac02c0743b9400ac09c054003e100001762611082a40800f29263958800c08000bf0a4d3080b602d164002a193e70001e23c87c001002dc6c002602d808004009dd5800087be378003408010bb1e98708014a43c9800e8092a9ed00001881dc353e00007208010a3001a4480040831c8700066c8038091ef4001203b18000be08002231fba14801e080d2f1002388809e08025f9001144849c07317c0068085994b00004c801c080b08d003dec80240805e750071648006081c343000228806c04f4a0003e0240740094031b2401340807e71000dfc80ae027ba8000a080a129000a2c809015f6fc002a,
  0x800071020d78804e08006550053f482ae01d720003c0802b6f006698805a08004bd093dc4802812c5c40006080560f01a47880482292a8004e1b6da4005c082f2a500040c82e60406f8018e2ecdd400e80ace6c005603395001601a091000960800409bb398c8006442a88000c51f180000208007eb00444480060803dcf025e70803c17ada8003c019e800034080d523003048805c0d9ea0009602fccc00763aeaf8001401fd6000a80278b0005a08e0c4d000044819208ad20300002883b40444b000282cba4000180801087003a508030080078b002fd08062080718301a9e480ba0808da700095880e40b5e100082080013d047d6c8006921420002014212000465c13cc00620800c7704fa30802a0830f1300026c804e080205f00e9e0800a0805f6300bab4800cb9dd2c002006ea5c001c080772d00657c8020,
  0x8001a500a90080dc05b81800140802a9d0446e080341377480002080d8e90007ac80fc061a3c005a19f86800a8059d98001608024c50025ec8102080079d00a06880800805e49018f88802a13f144003a08022670120c0800e08133d300016c800408032cf003c6c807a0802ea500ed588126080376101069c807e200000546b1a0842c080064150e1188034081f25b000d20801e08000c7080011921c03d006c43b024002c05e42c001e10001158152e880466240cc002408005c9173cf480185a0cb4005c08074e10198bc801e15dc0000a8084807900017082c40800e1d004d08801636d17c004408009f5001bbc80280806a87003cb480720204c000240802f4d00052880cc02a660001e080103906876c803c183f54000604e2a0000cac5d9800060805e39001e54805c16501c001c9db03c0048080008908000ad4f71e500180802ccb0255b48024080048103906c801408040250053d48082,
  0x84415300004084980814b87003110802a08000df080010f436a6d001612621000080800a6f030d00801c22c068003e0804511000f44805808002c5018b64802a0801cc9019b788020085c18003a8bfeb40012080f93b0002d0805a08003470af7948096080050300429080ae080052f00516c803601c00800489e1948003e0c9b0c00100800f4d00228c801a13dde8002e0f76d4007a0ca928004203887c0022081700b000570803c0802fed0082388026ce36b400280800191044fac813e08001c102b2c0811c02f8b80364080909500a8c0828e01fb0c0038080067f01d254808a08013431f3360802414c31800240810edd0020308084080098900413880a218113c000424ff6c00025b9528003c08005091e67c0801c0800d2b0c3e288020080b1d30078c8803cd84730002a08053fb004d848046081825100051081c20803a5100d1f4808408125f5003dd4819e080006d08002a50af9c90014,
  0x95e0500026280ae40064080010d0b079c815258d88803ae0807c19000484801c22f95c0050080003b08001990ab11d00360800301724d98802408a9d000280800017080013719e601002c3d90e8000a3378e4000e080594d0005d88048106558005a0805e450049ac800a2167e00084075f78003008015c50019c8800e0805d5500146c8136086d775000030813a08007731f64b481c201e098000a0800be1052d048054dd577c0078082a4ed000b6480800ce324038e080433700159080080800e570c88a0811806b370001a2e13cc001c1952040014080b3e300196c804e0800761d7d7008016080552700be2c80381486e4000602af680010080052701b468804a1389ec0028084e6350002ac80187a2dc40036a3fb78007a080040911707c810008036e300164480e039e44402380a0df400801733ec00040807a590170f480720800dab1b71e88074,
  0x80032967cfa0802a4f49a4005a0804bad0238d880a00801459000af8802a08032a700b2ec809e08024cb007f18803c08017a5020db0808e080025134832480060308b800320800aed0015f480340800a9f05370c80d415e894025c1908cc00660801993000a50802008002812319d08184083e1af00007883480838a4700025880620ba51d50000048006080a8370033e8807c4732b0009008063e901e57080060801639001d7c8050080746b00829c800c081ee4d00053c8018ade81c000608000d305929080d0229dd0001a0800d55001db48054bcad24009a080978700f60082f408295f1000408809c064c200054080728f010cc880140a7fb000040800209024ca88012080059f1f3ca48080211fe4007e123a8800d808001671ff018801e08006230a274c806608002771c4c30801e0800c5b326ccc802e031ed801a008000ef08003370416c900b2353e44020a16caa0006e02259400060801bd70009888004,
  0x804b490012f88456080032b02fc14808408020ef148bec80be08103f9003a98801e08faddd00003c800e080028d080055d005fe10006c7d314003408008a50b988c806001d99400242050a4001208113330009c080260800e870018c4803c08142b1003afc803a08001c900feb880540867c8d000120801401dfc8009c080005908000f187620102f80493b000840808f2d000ac880120800b930023f4803808017e100c7f480060809103007d788016080078b068b448044b1eb1c0076091b71b000018803c0801183077850802a0800c1105dd2c80121d2668004841bc98003e080bee7002d34803c02ddc400e208003b307f7d082002d3890001608003ada37f3481f20800067080010f08d1810072ca30d400320800c83658b08804c0800d1f20e4a0806e082ea7100008c800a080004703cc30817008008f538b75080b4074dc80172180000b336ec480ea08001f7007770807a083e40b0000ac8096558f10009a0800c77008484800e084a11d0000408030,
  0x807f61004158803c08008330719708026080286704b8fc8108091539900001c80104d22cc0120080071301ab7481581463d4000c1e6d040040349ee4000e15e47000241aeee8007e01bf14000608018fd140960805aa3537c00dc12e3dc0090038d0c00c2b9f150001e594f94002ab83300003c7a0fa80256080017b0110c480aa80bdc8011e0712d4004208014b13983e880140801ac90051e080640799c80188080010f03c9b880100507d800720e27f4002a196c5002480802f0b0111e080ba0800bf502912c80b25e1ce8001e01e50400240805f9500a194807a02f210000a0800f070625d4806208055e7004058800a84c8f4002408271a3000b4c801408032ed0214cc80ba030d400048080059501a5f0803a0801f7b0015cc81da033ac8001a01a4dc004e08002870800665009e79008405401000e4,
  0x80037118fe88803c3d041000ae486dbc000608005273e3fe880600805c1d0032288054080029508006d3009c6100860807faf007f548064b30ff400604061c4001407316c004616fd88003c037f2000f808019310066b0804648cef400bc03f37c0058d23744010a1690e8007e0806c8f0036c4812608001330814a0843206d2c4004608016970063f08002080bdef000f64804e0800a1363c1108004080013300e1d880240268800024343ae80030901f68008c080a2d70020c080ca082177f0006b480b40ae954001a0800f0b014230804e087660300009480042b709400421738980084b4f96000f2080fa13000784806490afd4003851c43c000a080160f06ea90803e023e4c0012080bfa1002e70851a08c21401620808e1f00079880180801c8d1b4878803e080033b14b64c80360802e79000e8080240800c5b40eb08803c08000df01a6c0801c,
  0x87e948001802f5b8019051886801ca8d245c004805fecc001c08113e300033c810e080183501638080ce47e13c00040a557c00122a3e8800680247b800243dcca0005e080358100291c834808037a9002f348150261bdc008a436da0003208015171ca4ac800c08010bb049cdc80580805b6701b9fc803675ed18001403d3a000300820c7100028080960803d850007948012080142f0036d0800a080066514366480360809b4500279081040802b330005f8800614d1b400222a95580078080024b82951880e609fd7c007e08cb125000020825e08004070464b4803c0805bc9000704804e0dc49000760802e0306f5f4800e08004cd004d78801c085faa70001b080325108cc002a0825b13000068809408000830800335021c31050003c770001e0802ddf000e54801c753f3c001e080393d000f00804e080560b00db0c80140e41cc002a0800139019a788040,
  0x8051a1021408811a3f38ac043e08001990118388138d3231800080f87880004080567100de60802a0800c9511e1dc801a0800265034288800c0802969013700801208314030001cc800a0205f800860b8e19900000480040801349266034801408589310000a480100801445014d2480087fc5040048080012508006c501a5dd009c01f48c0028080009d08001610528b50014080013304eb248052080248511218880bc0818e7100050080160802807000684800208002090f3790803c7487c80010080012502203881d0080009531c04882347b883002980801aab03c300814c0813427002528802208eb24003808021850010ac806a16896000140813153000758801651252c007a025a78002417629000461d60dc00024c04c0001008064f1003c6080c808184510000b080ca109cbc002c0800283080029300c89d00401ca874005a080175d00243080240819c2d0006488024ab1620001208ca0c007a,
  0x8002ab05e9c880140276d000060819bdd000304802803dac4008636858800106d8ac8001e07cd4c00120be6380006082e5d900011480060801d7d01e3f0800e08018351f358c8090b9a1b4004e7906a80030a17c3800040817825001fb080120800f4f026dcc803e08ac1000780800c9507df2080de080052f008a04810208007c95b9660803a075ef4005009ed2c004008006cd1f05b4809e080d2e30082d0812a084c2400a20800283080059500d579029a07dacc02660843c1b00032880b2080098925c77c80500800e3b0021ac805a2e234000722c0cb40006812db000220d089c003601f02000600803a2b00702080060800683007314801408029e30b908c801858cea400180869a8d0000ac801032b95c00146fcba4003008066eb000b84803408010f34371cc817c080545f022fac815a1ce5d001f808038e1007920800e0aefa40016,
  0x80064d04f680800608005950037bc801a08004ff00d7c0801c0800b29029aa88002081189d0008cc800a02c7f0000e07c8740052b422b00020080d4f500047080300805fc50005f0802a08a65cb000044800a08096fd000678803008000bf08000fb0b1829002a08055f300045c808c525d9c002808016af002c9483980801bf7013b7482a4024fb4019e6280f800140d6ff0003a08261f70000b48224080034701b48480341d5ca400306aedec000c159a8c00724116f0000e11df4c0016080107906c048803e173e6c000c0801a17003fc4801808a3b8500005c802a0800119080016f00f411003c080017f06bcd88004070b90002c08595e5000278802e08006ad00669c80540880d71000024804a08636610000e0804c08064f9005e08805c08004eb0036b0800405d43800620806ebd00c1cc801008061130019bc817414319c06da0ab3b8006a0819c37000384800208a28030000708042080f04300073c800a,
  0x199fa0003403f37800362c037c001a34b998004c08000251b198080189796b0000608025130176c4802015f56c00e20e58c0006008000bf0d5a8080aa0856e4900002c86c60800fb300bce0807008035c30012c0804a0801d7b0dab3c804c080181d0a341c801815ec4c00ce080359905750880300824781000098801008020c3016158803803e0f8001c080cff7003ba0803808022670024b08004181c680090707658001a087b4c300019c800c077074003008250eb000734806a0c2d180018715008001a0832d7d000494804e080524301ee48802e0811ce900240c811a0800a9f001f68800c080025f01f920800c03769802880339d80134080015107fc1080160801693060834800c0801f39014acc802c03aa14000c0bcfd4024c08ce7c047e0802429007f98801e2c861400203cd5d400c007a8c4000608003b94b890080180801d35000a308028,
  0x8001f3080049301b8f5000e8f26f0000c0806fd701a6a880223086ac00126ef5b00008021160007602904c002402aa2c007408004fd00323c801e023ac8000c0c0c50004608008bd00401480a808008c300efc481b00803a15031d7c833c080013700ce048230d2d0340076bf8e90003c0802443022938805a17e16400140800a21044824800c21f854005a0894979000050800404f6f8006e0806c77000c64800a08005e73ffca880544d66d0002c0ac650d000008801c08001d30da8e0805c086073d0000888016080069d1ff9748054080059900780c803e080215f12b99880660819cd300036480120801db7006ba88048562948003012ba8800e410bb5005dc080089f00fb988022085d58f00018c802a3f6ea0001e07c2e400f00801625005ed4805057c1ac00126947c0010c5b7b3800d4080001f417a008046d202dc00920811d35002ab08018,
  0x80115902ea0480083d92640096080159121479080481a0c200054080074b1d4c6880461d2794002608000a3027fa080420827f91000224803c02c8cc004804063c0616252168000c28a73000260418cc00720800c91010b20802a01f0dc000a025f38003c08015d728ddc080320803b2d002534800608012970011308012064574008812c93c001e100ce000245f20f8002002b0b8001c17cbe0002008037a30015a080120bb4a400401485cc003208000e3011ed8807c14f760003239a04c002808015050048fc809637470001d6080011b048b2c82c808003e525856480aa080b1f10021708018060bc00088080010108002390ef791004a03946401b67a78f0029a66b17c001e0d34c00036081370b0031fc801c43bbc40014082237f0000dc80160801a35058e18802a18947400960320b8001e,
  0x15e004003008007e157a134800c31cd9400120800281018330808a08001f7015924800c08008bf026304803c7163940020b748f4004c0807cdb00042c80382f0344001203e900002e0800cb30ed78c801a549850007e7377ec00c6089a68000a2958fc000e08001e7045388803408002a50059d08030080094f01a5b0806201e1040028080236b00675c803e0800139010c608148080011b00d110804a1a281400420802d3b098dc8804014ba5800265d7acc00640290c4030003215402e2080119b2630a0804a09d57400b4080010f010f24802e4e11e8005008062830002d8802a082734700008c80a008001bb04248c80a208001990210f0800c087d32300010880306eb5480038051358000608004553a22d480720a866800be0807859002ab48092262778008206878400600800035080062f0770c5000e08133910032f880120a949c0094,
  0xc83b000161198bc00320800fa70b416080300a390000420a3b6401bc46924402380802cb7017b74801817547c002c0800359092204804c08003010410ac80088d7ccc0030080008b080023b21929d001c111204003808004270800665005b3500400ba714000c08b82a700003c804e0289f80050080305b002c48813c08003a91b4530806c0818ded001a2881100800de5004208838e08001a30836dc80089049640046b993a0009e0800419004114800a080120d00d4d0809e28eee40130039edc0074082a2090000c481ae080041b9ddb5080381c904000060805399003f348028209694001e088d925000078803cc7fbf0001203a4c400022ce4a800a00809ac700f078805008397800583a5168000eb0b514003008000fb01c00c804805234c001c06d7f40032478d30001c080103d0089b8803628f4ac027e0800fe94450708502,
  0x8008213d65e48078a897ec012608010c90e27d0804208013eb31d1fc805008004b10e9084807c08001df00903c80a41e15dc00b813a24400080802f51000cbc803008005db00a1e48124082ea330004ec802a08001b7066c908002034394002e080001d4bc5d0805408dd1f1000018801403f320007808fcae70000108090031a3000ca1958340090025d0402422f49f803482a20a800dc0800b23002af0805c08043bd0003b8802808003d703d8a8803203548c002808001150800151012775000608002dd0146b88030086685d0000488054080010f04134080a808068e10002d08078056400005416fba8007487c0d0002808000531177e0802c080015b080023b04be490054080017501cee0800428bf78001a08011d7246e9c802408590400426453e8011808008230bea288140080094f004628832810a50800420804fff01b624803864265c00d20ae3800004080007108006170262f90044,
  0x8000e5644b5081100825ad10001108016045bac036608066730004088054080012500c810802a080044500461480680800a93055ae4803c08490fd0001c48012080045d01d4d0806cb23b58003c0803d3301cde0802208071db01d154800e081f8610002c0808208117310024fc80de080001108000d34cb30103ae080018d04b9b480080800301245c0c80120596b0001e5757f4001608008f90641b880682dbdc8001e080080f00313480549ab31c01720804091001410832c08005f306c2c880480880b1900003880120812fe900088480163a2f48003208014210147ec800c1d371c001c08005bf00b544801a0804285015010803692d884004208001b108003df036fa100160803cc7013b3c801808aa435000054806c05556c005c08d822900002c8072927f10005e5bd124002a08002b3031680802c0818a7b00032880a65ac6e4056039362c003609493f5000010808a08000fb0616e4800a0800925029028800601d5a40048,
  0x106de000041d83f80042080c30700018c80e61cb658004608000a7080017f01745500180806ef3003c0c80207b44a4002a01d0f80034080098f0107d0804a0800b7b0397ac807202f338005a06ef5c01003f0fcc0018109dc40014020c44008a128978001e096cae3000014802a0a2a1b5000008802423f1a0000c6e9a38001c08005b3005f10807a029edc007608016db00f1b0800c08004c107c038809008001070800407011599001a01cf840004080521300042c801a08039b30297e88090080281b0569d881d40805efd014a80812c08033a10005688292080587300369c824202908000040910f800080801c4b0013d8806c08016d9004750800a02007c002a08008414ab39880080801edd002278800c080043f1dc9008046095fc4007a0e1080002a02852c002803cfe40014087f6fd00002c80180819fb10002548040081a96b0009cc803001f554005a,
  0x531f40000c480b9800c02ecac800c024c208009c7726d0012c08009eb0ec1088372be84b401c80860b1d00004c80240801ca300085480a608002f90068108020080028361f5108076050f6400180800ce500951c803608004cd02269880060814719000b648012080434f01b04880800522380040080032902d4f88030080ac3700103881460800aed004d84800a026568001e0c341400ea15c0d8002408007cd0147c080d8110f70001208020c303e5d4807e082d061000930803608195a3000114801e0800ab5038118800c08003012bb5d080380800a9901edc0801e329aec008408004a900515c8114080263b06f03480420808f15003130805405585800040800641004da0802ac2b31400f808097f700b2e480281e6ef400240804c61000d2c813a0a52eb300001085f20ec67c00320801931199598801039dc08002a01b504004211f9d000367bf5dc0002,
  0x3a1828000c08013812f9e00810e04b9740348080051508749c821c081b57d0001548030081ed9700010c801eb27080000a4b2064003603e400001e23cc34001e0800949019d2880ec080259f0a52f080de02b534000cdd915c000a0cd458000c08006470327908006080052706840c800e0800dd5003388801852afd800be080903700024c801e0806fcb013c20802a080177b183684801e057030000267c364005808009fd002f1c80180804a6b000bc48018126c9c00425a7ea80024083d6190000f08096080014b080017b02bb2500ea1d0c100630080e22b00309080c2081b2e90002548010080079f00e8a4800c080019100ea2480c2109b5000120215a4003a0c46f8001e080030118872480de0804739001200801203b754008614eb70000608c971300001480340801499015174801e08441d9000060805c1bd448001e080c09b0007fc8012526d080024,
  0x8002870300c88024056aa0027c08008e12eef68823e6a95240006d714e0000e090eb5700004c808e0804eaf0018d8807208896d500002480744047dc0184080006d23846480ae08002f503244880120801093001dc48002080174114b510802807d4c0001a0801241004ab480840801e8900f514800c0801a7d00ed8c80d208002ef02a158801008000470800107041ef900060bedc400380925f40070075a140020853b14005808886c000608004a36bfb5080b40801cb5000a98c02c08032f303cfb080d80d26a00126080a07900178c843e08004e13ad3f8802e08001eb1266548038634124000a080037700d9f8802a825d1400c6080010d02d52880a80801aab0312d881a408008bf079140801a08010e7003644801e1822d00022080014b068afc801808000df0a491c803c08033b9039444804496ee8401900e1b7c002c0826b9300016c805808000fb35649c806008003c701752c801e3f18780050,
  0xae3fa40010080009d053b1480180800167044a6c802c829bbc0160736fec010293c210026401d2f802061f1854025608006f119aaf0804a08011a54de4bc806077a2a4009a08024cd00367880801cfd48002e0801f7513b45c8078080036d03aeb480140c153f9000004802201abb00008080002510bee0801206987400540808d5f00c9d480120338b0004689790c0002677c20001e0800373004154801c0803e77001b6c8002cb0fa8003c87d69000dc01ad48003214b9e400061d4f0802345165e0011e035c3400788f9de4011a0f000002dc081bd990000d880b40801a2102bce080021009ac0064031b9c000808849ad000044801e01c0a8003008010af00bf188094080c07f0024c0801a40c03c0028083a13b0000e4805a0801bc500097880500c7018003a0800ae57622f481923717300134,
  0x803413009828802002d38800120802513039e848006080327b00cbc8801808006f100b8e8801e2e3634006a0807c73000828802a08044a10003fc808c0801cb5041e4c80a0080004704428c80020800923002038806a080008b080010f2a8e150014089ca5700004c8054173014004c09722b900002480560826b670004d08010080010d08001a303c0f1002608a092b000094802856d2c400143a4a2c0024080021d08002ef00ed2d00640674ac008c315dc400300800d0301d42c809c085c20300002c80060866e001980802903003a3082f4631c2802ca080368b0157c480c043eb840010a6089c00087455c40034081a8850014dc807a0d3b28001e71b1e4000a6e55480042078ffc00960800abd03ef8880d40846693000280801e0eb85c003408029a1007af48012080b98d00223880a8080152b01b9d8802a023b2c000c0805c7d00f054806008017b300168c801e080009746c50080180f5070001a,
  0x8b021f00005480480800e210022ec80c20de278001ecccddc003a08002d700e5988062080055701cdcc801608027a7015fd88006dd3fdc0018324b4c001a088351b000128802215923400786e6334007e080089b00a818839c080075103cb70824e080634300461c80b2080074f0147308014080017b4109d88160080037714f148817c080074b0093b08060080a3e700d6308028080026502b080800c191568000e08072fd00040c801e080179f03e1b0803a17994c001408035c00160802195143ec88050081466b00375880126ce2e4003a08006c5034ad0801415e668008a08022e1091b94801e0800f1701022881860473840024080023b00860c8022080015b03990080ce2e2244002417ed8c002a080169f015e3880461587840012080113900e538801808000e906c3d88062080006b08000837f38ed02febd44b802b8080006503fc18801808226df000df8805c0800377006310818a0800d4f003a4481f2,
  0x80007f0b7f10800c5312180036338ffc018c0915dc04cc6e40b4002a08044d701051880120801b3710419c8066080d217000ca880480875539000048805a97904400480a920c00aa0800a3902d290808808000d30319208036113b8c002c06f6a400062e56b00094144d380020083c8b70000e880120809557000844813c020c04000e6e12f000280337e0005a05154c005c08000a7184a448024080075500256c8076067a4000ba7c76dc000e08023830229f080ac08005770dbdf882461ad9e40002082d4f90001e880361324c400286265a4026c12199c03b87339440002080085d3d9ac0804e2c2cac0090597404003a0800241080030103015100a808007b5793740801e1ea0140062080181d0245c0800a284ff400543861540044165364003408007cd11b9ec807a01f42000240c488800ee,
  0x5ea8c02520803bf50047208052029c6400060805a7f02da50803008001390cfcf080206d74500028080002b08000470fb041000c0805c89000cd88030080052722d5f880141a0ea0001601d3c4000c02dd8c002c080079d02dd7c802405f1dc0012065c08003409ae3001160361cc00105a984c000e080060d0097a8803c080042d36617080122079340022087dc800240807e790005a08044080c0bb0098d88078081297300027883f415cfc0022a080253d005704804e1275d000e808005290763808030080004908003ad03a9e10044080229d04cf188004171ff00006b80d94002a0801223007d70804e09201c300003c8026071918000408002230711c0803c08038c500094880322006e4001e4d0b1801e0026698000a0ad338f00000c802a08000c7080037302400100060802e2d01d754804a08103e10001a0800a2c94240090080102b0b8d348054035eec001a,
  0xdd810c0172080051787ea4880fe1e841400761626f001d405284800023509e400220383400062080f5630001c4804e2d776000365cdb5c01480800a5711d06c802aae3390001208344f30000fc803e090d00f000010803008050fb001b70824c029d380190195168002a0654cc0012d1a060006c082a5b9000768800608068d1000a5c803c0800b990105248032aca860007802be10002408009f706696883061f50bc00f60802159000730805a068704002808000b302880c810814d33c001eb3892000a8080035503957080260800869009efc802a0813b2f002510802e18ff6c0054080062b02c90480503e5e1c004608010c121ae0080f808003f109ecf0800408072a3009708811c08006f1008b9080460dff74006608014e3003d68800ebae6e400640800b5100606c806c04fb84001a0900091000038815a083c6890001148428,
  0x8002950fa384800408008e9010c8c801e0800623356b68805608001b75a134c8238b6d954001e08012410092a080cc08303c1000198814a081ce400fc080344503150c801a01c408004608739bb00012c802a0804fcf002598801a07cbc400540800eb1010bdc8046080003b08000950d3501000c6988c8002c070af0002a0801633001acc805803d5b4005a08005fb4b7a28802c125080000cd0e9580096081806700019c80060802d0700b81080540807051002168801e0817c63001b04805a080227f02e318872a0800ac112378c8006080289700c858801e080058f007914801a080201d0010b88012080e5cf000124802408008bd02194c80c42a24fc00e4360774002008028d50904848040083069d0005ac800e081f10f00179080601db3100010083f1850000f080143716a8007608001c903765c803e0812e87001040808a0801d710a307c803408001af030ffc80b6080123700a8688058080568f0009d8809e080022d080036d006b9d0078,
  0xc51f18004a0325c4002803e0ac0038038fec00120800481051c5080340359880008241a78003c055720001208007eb00701c805208044f9002a48801a1715d4000405afe4001401f2bc005a394300009c01f05801080801aab001ee8804e0800eef0332fc800403c36c0006110148008c0205d0003683726c003c08005270eabfc80f4080812f0037d480ea08016b51e90f081c433fb4801ae08016550cbf7c801a080545f0050c88016023bd4000876073c00a201c738000a081d1e30004d48012024180001e080a07500e7cc82d213c3a0021a04ec3c000e048b90001e0297140022680490002c7e0088004642f0b401280f9d5400ba169eb8000a4de7c4003824f11c001e080cf3b000a28801e08002cf008f8480360682c0001240b4e40030,
  0x80009705c46080500800af30ac7c0807e080121d00bc74804cca96a4006208963eb0000b88640085cb130001c88038080022d018928804208db8400ae0801f670008d8800c082508d000280801c080afd50004c8800e1645ac001c5ebc6c0072376e9000740488c800289ef2c800300800b89005a48808408002a10069f0803c08003137e13c88066080136d097ecc80d8133bcc007e080033b6b838080140305f8003a081f381000c9c80b608026ef00d538823a01e02c0114a3541c00280b10e4004808001c127e5bc802a082a307000be8803c7103d0043e043044000201fd3000a8080337f0145a0801e08032f900132480304c9a6c00540fe9bc001254d148005a080002f080017f059115005221de60000c082428007e080024b04176c80d4080103f019a0c800a0800119080065b01fad10002081aa07000094801e080110b002c3080820803055004794809c08006d9378f0c8306,
  0x81c7a0003c082cb330004288088080007f159ca880c808047bf0007a8803a08343a90000cc802a080bcf3000b408048697e30000c08005271de158801202796c00780803ee1007bb480440ea1b4000c0bfef6b000004801608356350005588018241de8001e08001cd140f34801e0a0e30002a0462e4019e080112d353a0085ae0805815000b848042080030503506080189716b0007c904e48006608047e100e61c8024080348b009d44801408064c7011e54801e080010f0f0c80805808051b90014d0807a08c056f00001480160804bbf01ccb0801e165a14001a08139310001c080189e2bd000ca0800853001c148026083c353000170802e60b2d4004837835400020804a5d000440800c080958100ddd8803a0800581029cc48008087cbc00ae080063d0026f88024180000d2cd800800a08000a35b8eac8032076e5800760888b40056c55ff000cc03e2e800241366100058,
  0x1a35b000362dae54005008c0ef500001c800406726c0038087035b00009480720801fa5001318800408002c52ccfa0804208090df000ffc800608043a50214b0807e080002908007c908bb3d00c21b5ed000a8080c857000bc0823208019b50bb23c8128ab25fc02dc080175d173f248010223dac00a208005e7011a308014083d3800b201c35c001e081428b0032e8810802f2c8010aa2ef0c000c08085b70019b4801206e2b8000a1437840006aea8d80012080098504c08c80b01119c40006080199323c498800a101d0c01140802135005ab480120369d8003c059340019a0d0a3c01260800137080019900d3c1049e08008ad0c4eec803c0f33ec005e0801349045e10800c0a59d8000c4a2ce0000c08002a10cdc688060080ac57000168806e1d315c001605e4400024190368000226aafc008e080015d00b778802607e43c0036,
  0xcf696c0270a2b16c00560800dd54690d8824c14a22002c830a6b00008122ec0001008000c70821a0809e0f6f1c001e08009d9025318803008044bf0179a8801e17f1ec003408062dd004b9c803e080504501aa0880c4037aa0005408063d90021a8803c01cc8000260805c4b00a8a480280801af3001e8483bc0479a40016081a5a50012c08036080314b08b3748008198d84002a0800e2f113bf080c40800029080083f05a1690104039ee0000c080177701c46880160802b2702025c801e0f9d2000080800eef484f1080060296fc00a0080ae710023f4815e03bae8029808000a704dec880507ca1580012080365900062c805201cb90000c08014450076c88014be387001180800685006840804208035990015cc806ecaa26001ce0801a0521f4cc8010080e9a1000d4480b0080c953000a4c80965fcf38002804b138001e091b9c00429917b8003c,
  0x73e1e4003c03b324003608078e50009b880f608052db0002ec805455519400e2080260b0115b084341ab798001e081355300016480120811cb300393883ca0a33d40044080184d02321c80282941a4000e08074150002e0809c08003cb354f08805e0805125002514803007feb4000c08064f9013104801e08009892d3858802608001c900e7dc8010588e3400060800c6d2dbac0801202fcdc000c08000a30800481016b2500aa0802653002290806408005fb0052c8802610beec001e08095350029208150080008b0c1b4083840805d190112b881ec080006504d26080ea2ed3b4001e0800c6103bed0801008001f717151080540818afd000378806041c508007a080078d5c0a8c802e8303b800960802f4d0017f480020800cb3002be880b808057230024d8804e30cc540008216b14000402dccc000603cd98004e23cf4c00243873b4000e08000f120888880103200e800ba,
  0x803229009830802a068e540024082b7770003448018083703f00064480120768e000160800d2b07e5ac803e0821e930004188004064a700020080005956b210800c9dc5b800100cf2e8003603e55c0044a21cb4001208005110111a0801008013f30148808032036aac000689e9f0008408006fb01d1f880d208cc3c00ba0806367000490808209cf0db00000c80320803cd1041e28800602377c000a08001c99f1698809e0802db503a18c80280a8294900000c802a02899800540802c4100de6083c215151c02f80cc4d4000c08006650126848038647b3c002a070c10007c08017230ebe18803008003ad027e58807e082a7e10001ec803803b7640118080568d0159fc8060091cbc000c05460c00209c4214002e080193100322880260b2a2400040824463000264800208f052f000010801e2c2804000a08005ab085680803808096fd0001908012,
  0xb1ef0001c3c9a38006cba91200002998194000c0800bcb0c2e048024080136d002384803c080015ba09d3c8066022c180028243b2800a8057c18002c080010103194080421501dc00ac064a64014a18975002700269700564023ce800c8080334700240880220b6b74002a0805c0f000780804a88bb9c000608009e30397608036072c44007c080094900fb64802c46703c00060821cfd000d2880181734e8000a08005d1016df4805c080518f005cd4801e723a600012080470f0005d4801e0800095aaa680801e080136900598480067f6418007c7b414000260825a650000dc800a080003510000490af321003208022870009c4803a08033f102e2a8807816171803726ababc03a2082e2710000f080200804f7502ef1080420801525045c5c8066082be0008e182db4028253b5c0000808150a3000530802e08028f700decc8002,
  0x800e3b1312808002080258101fe94804208008f9008e488054460f9000240802605005188802e081426300018c800808000c1080017b0ae5e5002408002a5121b4c80360814ddd000ef8806c080e67500041080120c8a0f1000004804053592c009208068bd008eb8802a080502902e4b48022080a4230005d08080080078bbd6070801608004bd0fa5e48030a7b98c0050050e0400640801d7100f2f481989efdcc014008024a104fb14822608020e7010a4081ce08011a100126c800806acfc002208a75e50000308038080009504ff60804e2b2a0c009601d90800180807edf00027881f00808c9f00d3c8801e2f3bbc003811393c00ae080247d06998080340800409006018802c0569c0007e2fbfac004004ab44001e0801c090287b8804408b17450000808142080310900d20c8308080061701084c8022081ad310014b8808623ee04006408030e50007ec808c0ce92c005e0800107097200806c1ea0c8005c,
  0x80266900bfe08030060d4000480eb4b000d03a7010003815f8200040080137b0062a0800e0851f4100003480300f2cec001e694088001e20bd2c001e080563902a530808408003c737e3e8829a080686b017794813208088a5001df0809a123c2401220b58b8042609fcb3b000014800a08058150007f88014080021d2497308076366eac00186d7f64002a0cb9a0004208012373b4da4802608044510052f08052166a34004e0822a1b0003908048080078d1d6dc0800e09b89c00b4080233300478c80280263ac0018aa24dc0006050e50004e242de400bc08353e3000064801606645000b608227e3000764800a0875d2100003081140802c57002e688030024d980050080025700749880341690e001f41763a80004a774b000180801c4f0b3340807e10b1ec03f0d339ec01c85fbaac000e080007f3ba418801c,
  0x8006a3080072700277d001e081c50d0009c8801e16b7ac000a0814dcb002958804a174cdc000c06340c004e08010b1001190818c08200e100168885b201af3c001e0802ac5002668804c1995c0003809ea500094023bf8004e08001e7136adc803c0803f3b04266c803603ca98002cc0565000640801f49001638809c085f87b0000308030081adef000570805c080c203000788804c081d15b0001e0804e08000a3080059901c195006608006170cb0e880720803b45000f0c801208002bd01ff50802a0804577001f44803208038a7000518801e069b140010023c94003c08010c1053cdc80320224c0009407141800140801843006e3080ac0362b8069c180120002a16f7ac000608116b90025808086090014d00001c801c080d3c9002cf4806208146e9000118801e0800de513f4848016080067f015b70800808000d3314200801c502a28005015ad7800060801a89004a6c801c08058270067ec8062,
  0x34b774000608017b902ef50803609b6f8500000c806e2597c80064081e0cb000180801a0cc23c00900800257106c3c8016513600006e640a3c007201ebc0002e080326b014f6480de0818341002a188380246ec800be2968ec002a0800bcf5e0c68820c08136270005c080420802573001d9c828208085e10051c8803003bc6800d208008831c811c803c0810a4b00015480760802e0305c4f08006accc8c000e04f478000608204d9000afc801008003590855fc800856c164004608005cf00b8e0807e2a7d4c00240800595ae5fc4800c08039cd00041480b6081a5af00017880ee08132e900390c80de0803217023100807e080015b0da6c4859a0800347022f50802c138cf80016087521b0000b4804808003df02c5bc803c248dfc00020a6e400018085420b000170800c09d6e800480804b3b027c98802e080142101e42c803602ee600042084a1bf00005481800842da300006c805c,
  0x800449da13808022a6d094001e0832ab5000300804e082c5c00620e0060005a0ad3cc0022080042d021f7880e0080013700c548816c0800d1f0844b08024080d433000288800cb4c5d000fe060e4402f408009557cefd4808406f12401d8080060d6c6b1c805408026c30006e480060802a1d0c7da080240800089092a18803004d38800205f56b800720800bcf04d854c04091c28400b008008150033148010172d34000c02eb2400121b5c880044bf9e900046080440b000a7480380513d4003a0b8fe000440842bab0000c881ae18720c03240803bd7000d2c82b80800f07323cdc804a0bc4b0004e0da08c00060831b8f00014880106571f8001808087350004c8800ecb849c006096d454013808022e104261c8036586b80007c04e37800b6080005902a6ac80fc08070390015c48076259f680008080100f0229a88046,
  0x80427300042c801eb6eed8007225ce6c003e14a9c800300801a2106ab9880060c1873900000480240a084400063f2a2800120e5fb40060080026b0d4ce480120816c2d000ce0801008005fb11fe8080020807e0100026c800c0800a7b002f9c801e080a3fd001088818c08001e77b38f0816008003f5008070812ed0e02c01fc0800bc302a774817603d5d0011897cce0007414679800ac100000b080002fc74e21000203da5c00d213b00800e4137ff0002e08004c12ef35c800208001bb1213308016081d3870015b4802408005770079bc8048080079d004c2c801e080856d00de30804808040f9026d00809e08007cd00ca1c80480800151080022308593500520803a1302f9d0804ab0992c040c0800a75001c8c824e0800f470026c8812008250010000b88010080c4d3000d68805a0770dc000c08002237bf174805008006f10896d48082080074f0236b8804408da67500007080c008000490a4c908046080283d04dae48032,
  0xdaa138002c080013d015bc0812089d70000120cb2b400701201bc006c081e76100083480481bd2fc00085b35c40580080521900612c803821e12c01e60800c07005668800c080015d0800209011f91005808001eb080029302d7810054094668004e03f15c005a533b98001e08018c115bc348002081fb8004c080014b0960f0801e0801a7b1f101c80200800859001ae48228298e74000605787800167497b4000808046d302c3e480161845f000020737740042080065366c538800a0808c5d00666c8026080013d08ae688028045af800025d32d4001c8ca00c00027931c8000a12f9e4006e08240f7000398802a0d4b9c0082081fd770008d0822e080221b03e094823a0803c1f0058208054080048b0d33c8806c080c8dd0029a083480800edb011730811445919800240800f25002520805408021850019f88020224b88001e0800bb90072c4801c,
  0x800cb30dbf3c802a080050900ecb8803608142370005f48026080227f003b8080300801afb0f55a0807613218c002c20981c00486c89740018080110520956c80ae096ac0010c08009a3029568819a274e1c0012084abd500007081a408000c701c9d880b80816b7d0002288182c406b4006408192830002c4803e043030000c08014a11d925880162122ec003002d7d4000804e55c00160251d000bc0800a99003188802204805400380800377045de480520800503006ba0800253459c00e208002c5475f6880b621cf7c000a080e017001458810243119c022e0800f5900109880ec0800761ba04608046d238340488080326f006c648006080020b0a3868802213be94009e8881b800640807e43008670804e13725c0002190030007e0a5ff40004046ee401103c173c0006364ca00052023a9c000208000c70800a210132290010,
  0x8004c7162a0480280800bcb001c2c83fe080011b0800137248901001e41033c002434caec001e08005d50148c0800c1e39680006080ea7d0007348018034d740010080b449009bf480025ab6f800160800b1b062d3c806c080cee70006cc805a08005c91059f0805c080161500d838803008034370034a880280806b89002418806e065914002a08483ad00033880c46bc910009c08001c101cd58812209b4a40358080004717988c8008021cc40016cd0a28001408008591203e0807c0284b8001a08006d303faac800c08036cd019c3c800a198af8003808b6d1d00006880840803bad001bd080347440d8002a231114002c080025100c4c4802a0801237209a688012087642d000044804808178af0001cc817e12ead803c2080150b00ea448154080904f0002dc800e584fb000400805bb10079b080260800d6900143c803a01c710009c07444800260803209000bb4819c0e313c0054,
  0x80016171f13480acb794a400200822c550004ac81d208012b90057488272153a340466db3eb800661b9a5c004401a28400361cf888001c9aafa00020062ba0001c2c7288000c0800a9f1222b0802c08005ad003e388006081fff30002cc8004081a593000edc80a208018430c576080f0100004f21e1c080080802c170006b080f40353e8002a0801f49000c54801a11bac00096c18af401300414b401280800c9188f57c82d008395c30002e480e80802f6f000d44828a0801885000a60801203140c001c05f8bc001a081a8d90001f0803a0803cc704425c806c93c9fc006c0a5e64008c08048e501b89c80180807bfd003a1c80280800049046134801a8ec160006408001a36dfb18801808011a7000d6880e408002ef0961e080c62db0340182dd255000300801df9055210802a36cae4013c20f79c00962cfcb8004ea579440068,
  0x24f5e0010208005b30e682480160801ac900735080368f5374001e0e01d8003006e148001e2a7284002a05ac48001e0800ed10807cc804a080335f00224881060800607003c3c815e4d74c0004812b410003008621f50001908004bf0da80038085943b00011880ee0800e2f0054fc800e132da0000a03a71c001e249330032068039002ec08000f1755328801205250c00141b53fc007c711cb4002008521e90002b4804003c6b4000c04a1b40080100fac000407233c00e45b665c003c08016e500f384801208033ad073bf0801808055c90033c080801b5bc0003c08c6401000028806408002a5296580800801db300070080091d3fea30800c09cc1bf000018807808087b300f108801a03dc1c004208155b1000d1080d80800eef00172080dc2870580054112a40008c026f38003a08564fb0001d48038,
  0x8004e100f458807e376a44004c159ffc000e095248000426f880000663d71c000c22653c004404223c00ac08001750129e48032080130704e27880340807e2f003f9080840800833595cc880740a76c0004008024f50c00c0826c0800b7b00d468816c0805747029190802a1937dc0044080051b04723c8010080073700381c806e080179b0f0bc880a80842c6d000178808201f2b40074080070930e564803c0802141002074812c6ccd9402ca08000c5080010118e66900100801bc5000fd8802a1994340078054894005c16e8e4001c05dda4003009d1f40006080023346978880500bdff8001c080458f02bf80800201ad64001e4f94c0013c0bd858025a1f6b2c0366022b6800060863eab00016480460806c5901a5b080a4052678004652e09c000808062a5003b24804047217c0018032e14000608014751bc8108038,
  0x8001c1157df4803e080279d085cc08030081de790000a081ae0800ef900756c80720803df3043c2080d808002cf244d7080a808019810049e0801a87f344001847f62400600800e9b00829c805808015d701ac94808c08032590348f4801c0802eb7001a048008084af7b0002548006080044904b5e0805e04470c005a11d1500126080031d0059f480ce11a338015008015cd005ba8831e0d7d1401360366c000ce24664c000c14b1440046080014b0d5c008008080b0690007f080f40801cb7000af8807a04369c00043b2344005002aafc000a08d2b800e04b73b8006a080008b08000e94c7a9d000208455bd000140801c0eec38000c6670b00026080b8c700056c801608007ed1de098801e08029470013ec81683480b40066080078b4b402080560811e3d00091c80d83d743405c40805aa30084bc81a208011c5001308801801db68000242e23400300805ae500c70c8096,
  0x88e00700002880d00800dd500dc3880388523c8001e7c3784009a0278e800020800d1304b6f48030089afa900007480242700bc001e605dd00042575f4400166d3140025e7c7484019e0804f910003788224291d00000a45f18c00800863cd3000044805e0800293008f1080200803d210114b0801e4153f400467a73d80044080fcc5001f60806a0804d2f03006c80d408002590b138c807608004b10081a880c82108d80070081f2d7000ac881a646181c005208086090027788012173fdc0002081e8bf00029080a80393e003d2080345703839c8058100008902ac6c805a0800c5f30f3a88002037b7c00160800e1700ad2880a8080243d0246a88030080227f009fa88014be04f000dc080006b04f09880020a15f400181fb52c002e080621d004f38800c080159b017370816a167cec002408002d70a3fac80520805227001a7080b42f1f1800c6,
  0x5039c800ac0800f7f005fa080080800761620050801630d4640012883800005607cd5c0046081a701000198801a0825e1f000e74801e,
]

theorem S0 : RSFrame.seg 52999980000000 52999980997856 0x410400000110500114000114100000414410014410145554401051151555555415554111555455411455555555545555455514415550515554555514515555455515551554555515554555545515555555551555555555515551515555555555555555555555555555454555554555554515515555555555515555555555555515555554555515555555555555555555555555555555555555555555555555555555555515555555555515555555555555555555555555555555555555555555555555555555555515555515555555555555555555515551555555555555555555555555555555555555515555554555555555554515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999979991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52999980000000 52999981000000 52999980997856 0x410400000110500114000114100000414410014410145554401051151555555415554111555455411455555555545555455514415550515554555514515555455515551554555515554555545515555555551555555555515551515555555555555555555555555555454555554555554515515555555555515555555555555515555554555515555555555555555555555555555555555555555555555555555555555515555555555515555555555555555555555555555555555555555555555555555555555515555515555555555555555555515551555555555555555555555555555555555555515555554555555555554515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999980 * 1000000 ≤ n → n < 52999981 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999980000000 52999979991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999980 <= b) (hhi : b < 52999981) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999980 52999981 RSData.cov b hb hlo hhi
