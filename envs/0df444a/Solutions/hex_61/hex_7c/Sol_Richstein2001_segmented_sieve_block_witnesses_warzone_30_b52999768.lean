-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999768
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:21.128643+00:00
-- url     : https://prove2.me/submissions/b92c84eb-6758-4416-be52-e3f5cc1fb548

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999768. Every even n in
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
  0x1a2774003032f3fc00780800b5100161c8046caaa30020a08011ab18ba848596ad99f00060303f1000ea1a2564002408001e700ef54801644e9680008083ba590000b8806049e028001006c22800f807fbf8001808226b1000248801623a5940006080011b080064901fe010008208c900046080018d66fa5c8096075ca80002080b2bd000514801e5c31680094080003d080015b5929b1015008019790cb3108164087089700002881ae37a42404d0080064d002b7c8042080013d1636a88070080080f014c588030080664700037880561589a4002e0800755086e20800237b934001e3a2f20002a080813b003a4c801e2c21b0006c08002f50069b88082080033b0a818c8002021f10001c080055d47e9f88042080008308001c1045955000c0809e2d007b84800c1543a4006601c2d800185a5e0800020800565003c64804808016eb1a16c4802a080091d25bce09614,
  0x5c19c004808007e11df0c480262fb3d0001e080101f04f3c4807e0801499003ad880060a1b3830000148012022dc8007e08164fb00167c8024dd25d4000a08008050020d08014080042d2926d88058080069d1b9228800202abd4001e080708d006388805a29953c003c080199900fa3c803c08000471c251480a0080002f066b34801208001f7339c90803c0c12480014081cdf30000d0800a08018e5015b34803208004092871f8802a0800a2100a94c8046080096b0968e880e068be5803c63e536403ca0800a9fb83968802c0c9b60009a0801229019d948096083ef45000180802c08005ad21cae88046209fc40038727d8c007e0817afd002290801e080039796abac8004080856d0005048036080144d0442808024080013908004bd0244690066c5b2b4002a08001eb011d48804e08119cb000d5c802c33e204001008017630a116c803e041b7800340800745008fa08008bca23000a208006b9010e5c8030,
  0x578e5801fc080332b002df0809608131e30005648032d65a60004e045a9400d87509ac007e0fc008001c5122200002a5a67c00120800a7b0035c880420809c3500142c800a08009f535382080500804c610013c0801c0814c23000108803e18050c004001b054008c952f84004008049690111cc816802e3d4051e83ff48001008007c9004bd8803e53ce24002215b77800080802e85000518801e080079f008eac80c008003cb121d8c8094080586d02f03480d808008ef44937c8002080f865001720803009c880005a08077e90007ac806408008710ebf448014080325906d78c802a0294c8003001fe88000a08090c5000f0c801e08141290008888092080685d002834802208001c10629708084080005302c8f88018445308002c080092f049d20805e02c01c024c70ec84046208009a9011988800247b964002808008410a059c802c2500f40028,
  0x844f5d000114800e0830a79000160806a08017b901c284800c3aa304028408009230075dc8022080463d0283f880140804159000740806a08015f7001c2c801408011ef000f5c800a080011b1f0bf08042080a5cb001b6c80120805053001098801a0803ea10005ec80540800a9908d6d48006080004908000a72c1021003a083af9900008480020809851000188803c084fb0004c08018eb01687880080989f8009a0801181000e9480ec08064270061b482bc2af45c01be081c4fb00153881180804c79004e1880180810b890014888020080dc27000e38803c0800dc96c04d080468c24f4028a5f4b5000fc083b7bb000088800624405400400c753c00500800065038fb4801606ba00008c267e08004c2c3c10001408006d351f068804e53360c009a0800b9323c3b8812e16387c004c01f5cc00a208009230d3ce08044033e780012080fdb7000634809a1da0c0004204a82c02ac080106901e7a4815e,
  0x8052130006b8801e08000b508002b310d11500340800a1300548480123c942000546ff4f800060369fc000e080252700089080043c625800020800269080041900d8a5013e08001b1014318805210000e30ede7c80140800b650037dc802a6c4b0800641de86000202651e0001008004a3016800800c0801237008c88802a0800e951f37dc80420800e7102931084a0081794b001030825208046cf00037c80600815b0b0010dc80a80820d2b00048480c69d76f0000408030910042d8801e4e711c00300936e1700000c804808003b90a443c804e080034700ccc080a80e7bd00018080166d001bc08018080213500099080240800c5b00295880382dd6d800040810fa3001fb08008080020b08002ab034c4100700800517004b60802c0802ea5002098800c080013d00c4908058472a4000780803cdf023a30803e6c607400482c4b5c00a804d1d40172080434f000e1084e208007eb05d7b480c008021a10009348082080033b01a8988006,
  0x8003fb024268804c080019900a5c0800671649c008608007cf25391882c80802e790056b88018033e880012080102100114c805001f394004e0800233020788802808001cd06ed48806608009d901a55c808a0827013000348802ac773dc0006593e38000e0800049080032b0b7e55007608006830188d08044053518010e080061f032864805e080003b1e3870829c080ae80078081928900011880340800239006c00809c4d69e80014080083f0147e080220846b17000114801e08021e900f72080d808033cb002f10811a0802089000d5c801808026830018cc80320800265080049d014a09001208080a50089ec80483d12cc0018055d9c001e1b70b8000c340b70002212839400500800ae73bfc24807c08037f7002ff48492080028702097081b80807217014600807808006a10b0c5080780801105068f2080d80578300036935fd400160801efd03040880680800e4b004ec88040080045d1c7e0880b00800d217ebd888060,
  0xb0c39c0028081933f000204801e08014b71a7a68802c908470002e0871c99000024802a2ef8600110028880002e1ce8f4007e08336050004c883c608156770010a480660800191009210848e080019929026c80400800a630847d4805a080027700a38080565e5ecc00240802d07000a6c802e08007cd2627d08012080004f065544800208030e5002198806408053630012c0801412f36800340bbf50004409e45800360800a21001654815401b03c00140800463559cfc800402258400980800e6b581e0c803008e20f700004480040801df508139c80122f90b80002388c64003c951f040066080babf0001a083240800d3d001c1885e8080300d007a08801e03daa4000a0800089245658800ca780e0000802daf0001c01c8d800180800bb705c448802404c260000608114d30049bc803608000e9037a88802c080098f002db0801c0b93e8000c68f5800014,
  0x80928d00071c803a7ffdd0004808003ad518100806e080df1300026c81440807d63000b6c832e0802a97001d40820008064f90094c0807ca4f9b8000e0800347a51804807e080051b15d2108004081b42500013880660800aa90bc4e4803009b09400384d4994001c080258d014d54801e3b93e8003008056ad00430880200358e80114084ed670000b080060803f0b05a23c800404083c001e079800000c084a57f0000788020080440900bee8806a1000043362844803c4cd0ac00de080002f0e9160800c080c1010007388014080049d0036a0807808003a9469ed08100080074b002310812e080da71000c1c814e799e18001e04b06c033c0801a9300b6c4815207ce200220080c595001ce08014023c9800060c5314003c0805d7901ba1c80580801073000f2480540800df315b75480200856f9300022c80963467300094080078d4f7868803808011e7009f0880341576b000022e5ba4009c,
  0x800af300dcd48066080109d366618801408052c90022608004863f28002c08000c50225408082960e64027008008332481fc8426080028d080071f006211008608016e500211c80041dc04c00200803653002cbc800608018df0045b0800493fc7800cc08001a3012e10803e0805e75000b2c80480800eb1002a648058080018538d1148162080003d0800049340f51013a06dec40016056c7000261cae0c00520800017941100805a084af0300003c802020ac7c00060800665009200809c7c9c58003a0c0fcc005c08006fb0275e482e29858f8019808f703300002880d208001f700c29c8004080015d0146acc0c6080060700bb50803207303400160801a512270a0808a102b7c00c0083c73100063c80423422b8007a0804dd7007fcc803425e29400c8023734001c4781f400bc08005ab23bd7480d608004074a7780809e210d84006a080017b540bd0802c0292780010133668007a,
  0x1000017bbe38480121a3460000c0215b80050080222b082748801c08008e10051f08066047514002405085c00b6238c30013e08421750004c4812a080025702df6080a43dde88037008000c7024198802a08bb7450000248026ca00b8001c08013f90dcaa0800c0801c27043c0880601ce798015e080035f080050b00e74500d66c402000840805387001b78813e0800b5d004f2c800c01fa4c000e080028102cdb8802a08014cb00dc64803608002570351f8801208f1bc0078028034007603eaa800f8081878d0000f8802208076b700066c807e1e81a802c6091b3d300001c80c40800161013df4809c0878f0b00012c80e008020fb000fbc801e9ef3f000600800ae508615080940801849158d7880fe0844ad10000ec80280a631e300000c80d8ba06b4001a08004090b93d8804c67f5c0021e080144d00273480d208027ef0005e0801208165bf000d848034204ffc000210c010005e,
  0x8139db00049c808a08029a7003da8804c0800241075ed0801202dc540008080ab01003a8480180800a85c5807c80040b12ac007208021f100a200803c08029690051788030080047f080052f0036d900360863c4003c34d3040006080110b0958f88012ae3114000e1baac8002a080017b03f9ac8004085b33f0000fc805408016c303d224802008927bf0000ac8028080999500f96c805402b3140042080008b0800167027c7900cc167460029a080032901b8ac804a08064010069888046084937f000204800c08023c901307480723aa55001640800f250070588184081467b0001808032942fbc000a026d480032b1651400e208005d10775e0800e01e4cc002e08d5e8001457fa4000b808000c5080012504aa31000608d3e4005608340330002f880280e66b80020338cf8006c0e9cf000182ef780000a0800ac1073404801e58c8300030100005321369080120805f47000b7c8054,
  0x9c480007a084164007c01d0940002080253109ee3080400dc0b000ea080119b01b26480ce08003b931b02081b60801b550033dc81b60801d5d003ef880780d7ac8003c080158f04a5608018082d1f7000070801c08003d1078b5880380389d8010609106fb00003c807808001a33853ec80d40c72187000004806053a484007e9fae68025234f91c001046647c0060995cdc000e09e6cc100000880040800623412c80805a2fea34003c081ae8d000534804808003a900b1e4803c080127903dc5c802019c8a4002a0801093007e5880401d8608001e080528100093c80360800ffb003870801426ef48033408000830bbb00803008005ad1f176083b6100001d55b374801c0800d0f0286ec800c9caf2c002005f584005208002cf006000807808001510ff57080360829e2100057c80561c21a8003626554c0006020d80000408016e1001668800c037e600032,
  0x85a3fd00018c808a982a100008083b2c90003408022080007f08001b110758d003808000710f5b1c8024080e59300069480be080009708002650a7839006e0802a89033094816e08004c733793081ce080071f00334480e44e3f2c012635216000e40571580490a5a668001208130cf00081c80184205c4000c0800151028b0c803004bf240012080cd81000ca8803c080024b00ed308012080774b00024c80561829c000181e2750001e08017f50c7544804c08028bd003bf4803201c8f8000408004bd0237f0802a0800ceb0030fc80500800f47001324804808017bf04a9bc80fa08051a1008fb880ce081ce190003dc8072080224b06e40880c60800f5b38200c82e80801b59047924822c0818e1d00092481ac0802eb104b40480e8080079f14fd0c80180800ef944f04c8074080fa99001acc80042ddf140026082a755000070802802ff40001207c5240002112438004c08045d901938080c06db000003c0802abb001f688084,
  0x8002dd088bb0806a0812f05002214800601f590001e1ad89400264b2bb8002e080042d9f9e64817022f44403fa08008ad003138812608319db00005480381d67bc001e2dfdc000dc081551100025880200807d8d008008800a023e5c00320802429001b1080581d73600002080609d008dac800c84ac0c003a246e7000840575e8006008473800a8080887b00f5e8806e08030370281ec801011526c003808100b10028dc801cb150c4000e135908001608002410d5294804e406ef000420801bf708103c816a080050b01e20880220bb7ac006e080118d078bf8829a026c1400e40801039000fa4809c080230b03ade4814408017c90039ac80fa0824b810001c8818c082183f0007b08042080015b235f8c807850b0a4003c080013900c9cc803cb7f00c00720990d69000018800e05de8400708e3adc00120804d83014a48803e080468d00274c8034,
  0x801fe700400880300800e8f0441d8804e041acc005a43cc98009008305c30000a8803e0caa9c01f20800c253f837883780804a0f0004888070253008003008615770000788032080119b00175c80220652b0001e103b0c0042080dd9b003cf0801e055f14000c08064c90004a4800602b0b000ba08009ef037f2c801a080028108002b300b4c900a01fc9f8000208016f703380c8028081f5dd0000cc80923363d000ea1876cc00a60804dd7008b50802023e150005e0b298c0072080002f08000890b82f1000c08005d50091c8804808017f5000d08800603a59c001e306960006008030b900b760802c0806b5700fb7880fc02f9900234080085900293880249de86000220800665003bdc80125805a8001e080010d04af94806e5949a001c023a1e000e615b9cc00400811f7d000a2c801808487c003807306c00066f7d18005e0879133000084800e,
  0x1cc68028202fb8c002c0e253400240800a9f004594801808000d30ee67c803422fac4009ea3bee0000ad508dc00380815f9b0022cc804e08011e700d180800608022b70a168c802a0800751019460807208174fb00043480367afdb0002887a380010a3c3d1c003c08096fb00e9cc8036080003b19c9d880281bf9a800200802363001478800c0809241011a20800cc4eab8005e08002a147ab7c803e0835113000050803a0801b25075f3c82a20a997cd000008809647a49400100817c1700123c80240800419037ca4803c08007370619d4802686b880011808002bd08c0d0814651463c000a3000003b98650c04a0807d1d0004ac804e080004905f7808004080411100cd6881d0b32a080036080b91b00047c8102080079f18cfb8800c0819859000b30800a08044a10088d48042b73f48003e080095f1b1f0c81da0bcee800044db3800002080019901642c801c530bbc0036,
  0x8003cb36616c80220839d6d000048803808002e7009ba88024031a00005a080aa17000a0c803a22f6f8003e11c75c05f80807d8f00aaf4803070560c0026080566b00b840807008000e3025da0809e081230b002da4802208066b5003ae0801a025754009a08040eb012e28800208022030057ec802208012cd003630800e0802681034edc8016089e38006e4ed17400120224680042277abc01420800043216ba080e023ace0001204cfac002e0800f0b0d73a0802408000ad0164e8804aafedc40046080007f1d60e8807408001250160108172088ccbf00002481860805461001aa083780801241330ed080420802275014cac803e0818d8b000370803a08000b5072c0c80c802de440072080413f0078688006081564d0006dc8010080007f09be8c80740579f4007210fcd0001e1600b40018696a240072878e40005a080a0b50003ec806a389d18005471cf70003c,
  0x18ba580042123dc400040802cff01ed14803608000c5080014b0409b1000c02e24800aa094240f000014805e0479e8013a024d7c001008029e300a5cc81ca035f600012055eec0096082eb00078080027702f9e0806401b828010408010f10a6e5080a002f0d0004496b5a800c4080059f69c480800e0803ba70078f48042036ee000360891dc000ca4a95c005e0800985008220818e01bd5400280aa418100000c80385b8bec000c08002ef005b54802808058f1002a6c8072080148d0438d880ba08004691851b4802a048f9003540800df3095148819e080033b56310c82460800c611494c0806c080181d006d98800e1060040066080877700e4808054080d96d0034d88042196de40012027fd000640c9a08000808001990748d880ee080004f080007f0446f5001a080010d038bd88076081efc100168c800803311c00460806ac10030c0802008000c704b6808042,
  0x2935f4000c08a5fc008e08013f30060008038080496d000a90807c02de280042080106900897c809c08001f300884480380ca6fc00780807e29000a3c800a0800f4709616880a408010bb014ae081c8385e50026a5e1a5c00720453880012350ee4001808009250907dc8082080205f005580800e08005d1010a9c80360824c530009c88028d3e4f8002a0802b27001944800e08008f900b408801008004430cfb88803c08004270c156080900fdc80001801b9f000240feaa8002a08011c302c9ac832a080013d17c0a0808a0805a4d021e4c800608024d901dac080fe0803c85008f6c804c040e6c006808069e5000664802808003d1019b24805608002ef0cf4a080d612eafc036c0801bbf0034d4802c0803379000c048036311a080060081bd0d0000f88024046b500024337ef8001ca49f1000140800e87610348802a23c42c0030094bdb300002c80040806317000abc8002,
  0x1a64401441d876c00046f87e40032080018d097160800a0801afb00138c801813ebdc001e61c3e00060080267b088f20805008006fd042d00809c74e928022e0784b401740809f530026a4802e337ae80018059e08007e043044003008002d700672c802a01c638008aa551b40420b49fcc00ec01a48c001808012af0a7c3c80e40bd55c000c08029d5000f04801008003f531509c80121bdba8002c431a10001c091fc8006808040430038d88132d36274016c0800269009fe480060813b8f0001e08050080001308005d50fde8100640800d5506db7880aa080094910b8b4803408014e7001e5480b00800d2d2ed0848034080013900d41c800808028bd0ccdb4804808007cf001cac80586c0d8c006003eb1400aa1b67d002f2080a7d7004a7c805608008c30653c0821601e11c00220801a4d1f33b080668381f400060800c252c2c988062,
  0x80019106130881320801bd10892748242080a31f0003108214299e38000208001f301933c80120800ad90636a080040800959122cb880aa08001c101134480a6054678005c08000ad035780811a05eebc000a08a742f0000d880088640880034088840b0000c0803008014a10025208030080153d08d90080800aea0000ae0801d53003644803c08480d90000d480460885883000060801a2bd7f40046080009503a920802c09c7d80010ba5d1804980809a9100466881140804729034e90804a608f2c003a081ba25000138824c0267f0024c080517102260880182f3aa800080822acf0004888030083a459000058803c085696b0000408042080028d0883fc80360808dad001030802a0804cfd000a64800c0804d1b00585480587861440044080990d000e54800c08006f7023974800401c83c006018036c008c0c5bac021408019b50011648110080abdd00400c803608115f10006808084086cd6700002880d2,
  0x21c6000ba02943c0066a2f72000d80806a370021f08456080d45f00159c816803feac00200900c4004e050f680034080047f569eb08192080919d003a748014082d775000094801e08809930000b8802441dd60001e08c28400420ad5a0000a62de4c0026ba7c40002a88e77c00f6147f800040081c8fd000900801e1f4e8c006e08059ff000328807e077f9c001e038270009608a674003c2735bc004608000fb08b380800e0802a6501581480760800517002c58801211d30c026c08016bd066db4830a1b0c18000e08002a5b8df548058080099b0931d4800eaa1380004208006a3032e4c806671fd1000100807151008a308018083d237000120800c08001fd00e7a880180804bb5000b8880020219bc00041b83f4000e080006d6e723080a608019ed07de5c800ec16738001e05c1bc002403ebe40136,
  0x800185dbddf080040865c1d000048809e0800c9100223c803a0800edb001ab88020080258d0086488006080017f09415c806a08023b11170488014100002b713530800408009350122e8802c040bd0001006c6f00074080096bd171e880a0089f51d0000488050281128003a085e9a5000054814c0833e1b00025482880800e09004d8c826a11da7800040851c5300003080ae0801a7b007adc800c2dcc9c0030ba618c006e0802ddf033e60809a08014bd0bb80c80141bb5cc00343f58d400240801cc9021ad480960370c800360800f470013bc801aa48f5800a8059378000c080236b00bc2082580810583000550803017abf000220800cf71b7014801208000616e3e0880267840e4002e080836f011100801235a14400600806703000c84800c020b5c003e080f2410011688030d475d800040801565007aa080620802773088e4c8010080678500195c80c0193e6c007a080158f001be88034,
  0x4197c0006b292d800020801a2f0008bc804c241d4c000c04716c000e02748800ba0801bc5000a64801208079c900076080181ec7d0005a08010f300622c81ce09b457100002085641dea3800100787f8006c08065ff000360802c080018508005cf01dd890076080003b080006106f66d00c808080e7003c8c817e0803e09007f50800c13c3f8006e066c640004080020901491c801808006df0051e480120800265041a0080140800869cc4ef88004085aedb0000908030080351701cbf0802a4fe924001846fa1c004a1278580048b2424800c608019a900159480060259f0003c080fdc90001d880b8054a08003008002b300dcc8812210e79400a201f8e0038ac77f5c019608005990586208018057f9000140805957000a58802a08007eb03a96c80220800e57001d708018b2e90000c81188b000340dcde8032c01cbd000100804b1f0006308020,
  0x83eaaf0000a4805201f3b0017008d91f9000070804814f7800586045d7400420801cf900753080860d7a7c002e0e8e18003e78979400661940c000060800b4784da8c801225aed00004080173304f398805c080247d00e3f0807c08011a111b69880140805f5d000b30807c0800115080026b05deb9004811e7880006081018700218480020801cb5000998801208001010800119044cb5002a08058f1001c608142bbe9cc00320800dd30021f8803c080002f081640809a0812f79002514800608006d900768080a40800b2901a9188004080081502c43080444deec8000c08083ed000d10801c05827800020802d1d0049cc8084026e34001e783cd001fe6ed63400f4025cd401ce0cc510004818de0000240ea888006e08026f500160c80dc08003b91246bc8194081bd3f00109c80de08006ad00274080220800bcf57d74c8072080078b64b5e8800c2493000060080004317afc08036,
  0x8003710054308038080268100abe0801231d54c0048080019163419c8048b3d84400343bdb04000e218528007001c72800a40802273016310805a02b844001008ff34007a067f18003408003970e0b80801e04e474001e081d4ad00127880240cbac002ee88b4a40026cd3e3800721c192400780806ac10021a48106080654b014da8818c08151db0001e0801210c82400500807d3f0035e48024c1dbac01900aa8ec019a080003d25d5c08010080035567b060803e50a9bc00480806fbb000e84804e0800f25002848806a0800c5b0158dc803876dc3c00425fb310001c0801af3171f78803c1eae00000e69e67400060800f590033c88096080375d00048480180a7474009c553ed4008208002a100bac080b40804879018f1880860802d1f01a5fc801c1938cc005a8f48a0000e40e7940004080035b1528748014,
  0x11f00800040800a21005520806e080235900a1b4845c080016120c59c81e0080027708ad7c80b2089ddf30000a8801a051614003a0805cc3002f4080300800335007da08032080580f0285dc8154080975d001d4c8078035bec000e8bc7d8004e05423c001c080024b00bb44804e053cb8000e06860c000a04f638007e0808c890060fc80860800617003820802a080007f08001a305cf8500180801999161d5c802aa2da78008208000a7080011937ae75001808001a5055ddc805a100001132e7a080240800a490e161880665b00ec0042649fc8003c0800151524b508002080118d001c34800abdae48004e02b0a4005a08011fb0f8898800e080392f0012bc84eaaa5b180018080062f010ed8807e76670400aa080a58b0011a882ce080153d136d4c802a0800061080023921301900780f66a800620806283001f848004056514000c1ed74c001a080b7130002808082080003b2dc06c801811931c001e,
  0x8020b1000b58802a024c8400120241b0002c11e538008434c49002e00e6af002dc237f48025808753710000a880a80800b9b0109c8804408001cf042af080060802ed3000a0480060801d4b0008988084067990003c2b16a8004e05aadc001e080026b08003f50073a100121bf57400040e8ca40012338d30009008012d10b5e3080d8080391d043f8080020815c1f00079c8076031bf0002c055108001814b048003608072fd00021480060b9990000c0800b5d5061f8800c0803335000860800a1e0bc4001a55850801ce01b79c007608040f900039080b008065f3003fb081f0100770002a081ad070002dc80080800053080010102be1d0018081fa40030070f84002413c024002808014e3002b74800e08003cb04df688076160314011c23755c003a080d4e100033080f008041ab047970802602f9cc0012080011508001670f79c1000c,
  0x808ff9002be88054080040fb01e608078099675f000010800608045ef00add48030080028701d914804008003cb01e53480120800b231d466080e6052b5c00126ed130003471275800b60753c4000a174c4800200820d6700009880be0ffffc00360800755003960801e059f7c000608013d515d4b88050530248003c08001a301c400804c492438003634d3c400cc080015b00f7d480143a1d2c001657b0700002080068587effc803406df4400360b458800e008001cf06a37885ee080138701e7e483164f67d00020085ab350002f0800c01b4d80004b27250000e3e117c0006885908002e0a4004006808119a50018f4802e0805a13001e60809002e440001e080036d01155c805c20707400160802e3f003ba080260800283013dbc801808051c10069bc800408020b904d40c80180813bd10004a480060fc060000c080010d38b7888030,
  0x8652fd000244800c04849c00660dc090007c021b58002002573800640800b7b009ab0801408050e30013d88082080a0330008348050080217d001f5481bc1000011845e0c80d81a1404064e073ca000362ae44400100c26c4001858326c002a080e0e3000a508012080169700306c80209ff13c00700800ec3102864801208130e1000d988048084262f0001c880060801021002c04808407281c00020867cbd000100800c8a92c80090080217301aa58800608b9c510000ac80400801f0f00323480f00805623000bdc8060080a05b00024c80960800c6101bbd0804e37fbb4009c08000c701b84c810408117df00151c802208a4149000030800c08000df0fadb88068080154902072881000825f070001f8806c080a6e700063081b6080064100a5b4846a08000e5080010d0574910022080095505cc04801a050758000a08000b357051c8008087c80b0000d480601602f4006408002ab89c0dc805603fe80003c,
  0x801069006888805a08000ef01fa0483f008294d900017481e608ee7800062383a40014054ed4000a08029ab018e7080e0a67810000608efb25000014800408108d90001bc800e02da40000c080359b0007a8802807b7c8002010a048000c084371700038080064f3cc400ae0801b3b117d18805408067c10065308048080137b2bdea0803a080173327681c801e0804d2f007b30800608002f50487a48008046e7c006c18e1740028080095f001b6c8068138d3401b402e02c054002bfbc03001c6404001e081101d00031880140800313010d50801204da94002a021b48002405e4b0007021e850005411b398003808047ed03b2b8801808184fd0000f880400800a8b044f28801a08d49c0060094cb40030790954001608004b1005e3880129577a40020080123743501c800c02b4ec000a0801ad5005a48803808000b305baf8802a,
  0x80654d001a7c80500803853000adc80301a72ec00d652b0780012b5e7bc004438f3d400100804fff01956c80240800427019884801808295210000e4802c0804f1900039480240808a190004fc80240800cbb006874802208005d5598de880060800e4b0023dc803203e0a80016080085100f324801a035c08008edcd3040062347d28004808001eb03b498801e79b9040028ae77ac012e08002570b98a0803c2d8428028204430c027c13040c02be08136850020f080fc0827c25000098802403115000540f48c80022098419f00000c806e200588000ab9813400480804e8500210c8002085dd570002c080a00801a8703a80080245b0e480072080277f00ad7c803046d214001e0f3d68005a0817ae90019148014080061702ee8c803a04d658005a080224f010fd4801809e97c0050083fe0b0000bc807608000ad08001510540d9027604fd1c005a,
  0x382a4004a311e90002e08017d506dfbc8042087abbd0000908054099b58001e080079dd31c3480020800bb903bd088004350a0000081192f0006ab47b54000c0800bdd062c64803008016ed00b67c8024a1a3cc00065145f00018083d00700012080a8080f8d70006f0800c0b6718002608bfc0500001c80340800259162c0c80905e47e40048080b2f9000924802008005b3003a7c80660801e0714e6a8804c082ceeb0000f0804e77e61400200808d850002bc8022085c4d700003080080822645000380801c38d1c80030080022d02ab88800c080038f0b103080186f7da00006410f64001403bfec00160804973004a40801208011a7019cbc801802ace400543dc914004a0ee19000580800067027600803c01a838005a08024c5000fb4806c80f5140092081f4bd00062880b80800455a99b78811c98ad70048402c2f8027c047f700006,
  0x80008308002d70980f5001a02d5a8003a08002770069cc8038080036d023d7c80280800209008064808408df540096080371b001b3080de0818c65001f148030a1403c005a08108f50003c0815c080017b009798800e3fbf14000c034e5c008a080038f02e1c084f61aa9e40030036aec00140807a2d00f49c80ca08007cd022ea880b008008dd005a988046080156b0012cc8002d198b8005a08062e90005b4801608086d100fa38807a13a02c000a0801e8f025320802c086c0d300003880ded48d5c004857a8940012080850d0001b880a208001eb5044c4804c08001b1029eec803e1b29c00018360610002e4e2c1c008002096c002410f5c4008808296db0003848012086c8dd000048802438dcf0003c08007d3012348800816ca78002a482d34004e22523800580e2428009008001eb0800823007ab9001402020006e40825c430001d881e00803067000c88800a,
  0x2438a4006627ce4800ae4dd8bc000ab5426800ae6bdc84021239de2801860815aab0030048028080081500b60480140df3b4001c08077ef001dc4800c07af7c025aa45450003a03e31c000c0a1e87b00000c800e08973f7000068804865f248001c081c80b00018081680807d8d003db080d4080295d047f6880482752d80042080e0270001dc800608002c552eda8805e080074b00363c81380802a8b011b5c81049fa7cc007c4b01bc00e0d6e33400400800c6d48ab3c806617d7b0002c0a06d80022081bec3000d2c8038080017b080028d00db05015a080ef950016508384084678000613b21c00080801c4f022ec48018080632f015364805a1df01800b2080543b000474802608236ed00068880cc090627d000020800c427a7800281ec07800861088a40126038420003001bf800106080452b00570c801a04b440000a,
  0x80827b0003588046b21dcc00a8080305901f68c80c60800e6b3e6e8080323304b4019c3a2864017c02f09c00580801a7b01ea1480260855a15000070807e1f32ac002e7ea068006c0800059080016145aa41003e08087c01620800b3f66898080d847a6d0023208ae66d000024802a0509e80026079f24000608397e5000440802e080acbd003684802c08003134789648004082657b000144804e083415100007880200800b1b0dc918801008055b1000a68803c08003d7006b108006c7f9ec00e40558cc00baab676801ee0800c310210a4810001b6b4015e08820b70000708150080ec69000310803608014b100248c8006188608002808002ef856e18800e08011810c4264806a08024a1001968802c06dc0000522704d40020082214700040c800608052610002f0802a08018a700be3c805e0807c93013e00802485a95802347d78d000c80800209065fc0801c0bbb1800aa,
  0x800a7b00be68800c0800295007440802c0834c6d0003088072080382102089c800457f3fc0026080018d00d9d0800410bc48009e08017c9258614805801b0e4005c048ab4011e0800a49098da8808c080657d001250804c0800989008028803808010f3020af880d2077a4c0022084deb70000c0801a1b407c007208058f9002018806a08001e7053e448050092e3c00e4085bb290000ac802e285570000e1cb92c005409213db00001c8010080015d011f4c802027322400dc0820f6b000d5c81b00800043094d3480620800481009fb0801c08000f10d14d882f0081005100110880be0822855000294802c37be9c000642b0f8002a0800db70028048046165b5802300d9f28028c080a60d0015c08024054b28000e0803f7d00d334800405a63c005a0800449092b20801425854800361a6a8c008a5f20a800b42ebe90001608012b30025748002080d427004960803c,
  0x80085f047498804c0802a55000e40801808002410063f0803c08001f312bd4880383d9678000a0374940006080240b046668804808005d50105d880960815cd700015c801208008690c5e68809008009f7363df880507197f8009a23ee5400183cbf34001e081f697000a98800c0803fad01c050802c08034f100080880240db6b00006080103901f6e4802208021e504fd408018072ed000480800e57001680804e06a70400926bd040002e0800a391780a480a293fea0002a0800133048d2c80060800281066e4080360808209001254806ca1820c000208007c30619e880281f17a8001876add800420aae2c007808000ad1081448212067fa0004c4d06e80014080253d000aa08018080127903e9508022080b52d0013bc8006080f6070061e0802608028db005b1c802e080434f010c38800c08005c90952e0802a0800713004464806e0800cb31e2a5080281634a002b40800b510017388310,
  0x80121f2ea178816a15e524000ad2aec000380802ff503331080160b6484000208028f7033e20802e3bb6a4004807251c01aa11e6e005ac08000c7018d08801808001d34b5bf8802c0801273072c808006080832100b9ec809a08000df0134408078055e900020080366d01a090802a62a6f4006c26bcf40066adfbb800d20f2a5c003a1d7900003208003fb004a2480580803b110027cc800e08005cf1982308012410b7c000c08004090229cc80480806e750028fc80040800955252a2c80182a19a400500801b6b04a0d480487b75bc004e080120d16010080520a61ceb00000c802c08047870077bc82822837000594029ea8000602e81c00040805d790020f4803c080103f1c86b4802008010690019b4800c080064712bc748010057cb4000c01a9dc00f2033508004608009431fd94c80b4080a49300db8480621000029081e208022081245b0009e480c2,
  0x6cac80054080a97f00d4408042854334003608003a101155080060807f130009cc80060461b800540805449003150800819a0800078380c500046981384006c03080400300800a7500447c800c080063d04313480180e3154001a080015b035ed080ae060334019e052408001008013490011b880a808004b10941b8802a080007f3402fc803c0802a970524ac80180805701001404801e7b8970005c08001cf08002bd0519c9002a3b4dc4002e02a34800420805a0d00777c805a08cd300042078bf40036268f800054080083f016338807e14d2f4006c13c41c021008003b9029784802c08206d100010c83f03a72f4004e8c537000220817f3500033c800e0800d01002bf0800c08061f1012458801c0800d870a476080780800b6f003630805c08277930003e8804e60a1ec01180804c67012c5480240800fb3095ae4801a08009d9008c50808404449800a0,
  0x83be7c004e026528000c12002000900c82c00064057f1800540800017080021d2caf31005a27a5cc007a086435500002880dc080030101509080d208096fb0005dc8008132bb4002e0663600026169bac008e080217300dff880085f0b88002a083f1550000a48330080166914d91c819e0800df30027b881de0807aed007a3481880801021007d5c80120801271007048802e080146f04dde4801408001b10588748016080049d034b488012080ec7b006864806803d73c00060804c61002e8880282432e80072080fa7b00015c802408004a300735c800ed556c0004601fe54003c0c77ac001e080006d05388080126ac5fc003208010fd300b38808a1aaa4c06060848ce50001188046080045502fae4800e8a7f70000408001c90195d8800c080064d00c3f081347919c800ea0801597226c9c81020807d3b007d50808e0848a7500026480060803c350003d880240752a0003c,
  0x80069d008920804208007cd02cac48058081a8f700089480060802923000ae0804208002ef1122cc800c038574002a080eb0000697101c00a80809665000bdc8002080002f0ac2b08046080b3030016bc80146e8e9400c0080d8bf000524800a0802507017538802a094f1fb00000c80aa080016f165c2081b408040f701cea880c816aa08006403dfe00068081dd6100013080d604f65c00380a037c007c080249b0167f4815012f2040260080098f750cdc806a08000290c9d6880fe0802291001c9c8058081cbd90004748008040634000a13a4180018067e78002008d6181000088811e0802a8904bdd480861184000004023a48002cb70d60008a0802dc7003dcc807030dd1c003c080ebfd000a44810247b17004fa080c8b700109c8004080061f0848ac80060800295008cb8801a08340570006a480220800283007c508038080028774cfc08066080746b001c1c802e0808ba90001988002,
  0x9d8d6f00000c83c8080341b01f0cc807639efa0003e0bb094001c13391400320a381f90000088064080782b007e0080020800aa900eca48004062d6c0036080151702f028803808349e1000058806024abf8001e08073e70016e48036080b051001fd0800a080265900347480320801d9f001e088108163cb8001e080111500379480520812779000528825808657c700016881b67db95c0032080010108001a316b93900900802051008be8800a05aaa4002025589c0018080086901e4dc812608112990003b8834e02e97c00040800115d28bd480020397d0006a0dc01400300800ac100bc4c805a12e028005a080b6590005c4802c0810217000124819008003d71cfecc8020370b34001803d1cc00040807a9f000d148030c97944001e0801f750007f880d401a5a000167ce4d4003c1547c4015e1a990000cc081a747000d2880f008025cf00aec8818018ca480354,
  0x801acf002dc882587bb85802644cd75000663f626c00460801a2300739880f00800e8f0faea8801419f490004c3ec718000c0d0ec0004296ab0c001a0e8ac80012080005307e47c80608aa2ac00540800cf7012604802808052db0206648026133760004606363c000c1335fc00240803bb905dcfc804a080d0850066a0806a1175dc00cc0abb04002a054de000364865f40138080082750894483b4ba4fa4009c0802d0700ef04817608007d3024a78811e0800557036b4c806c08014210015e4806e05e3d800120800f070012ac80481f0ea4003c27611c003006c584000c08007b5001ebc801208000890640008052080060d02d984804e08005fb03d2c081e2082341d0006dc801608808a50000908006a50f3c002024ca1c01180af73401b012fd14002c0806ff700db948034319854009e08002936a7038814e,
  0x80014b00bdb480060800be107e858802408105e30000f080bc0aac1800540801f5104c03080060804d8303c7fc8066080284900e99880220800d2b002f3480120a59900078080e84f0001208030080279b000f00817008001e7080022d061a61006a0f410400f8087507d000044819208e2ac9000058802e93ebbc003218b07800a22bb0bc005a49a78002e2082a0410003d4803a08005930146e8804803c5280030080d7db000198807e1b0324003c52f344002c3327ec00900801a35089c6c8028028be400da022da8003a106af4003607cc38003c49ca70013408000ef08001c903b30900fa0801387235b54818001de2c00320800049080013716d3b10046053db400186d602c00140800b99014f2c8018174c44000c08000e301003c802e30a458002c080a3e100a030814a08003f500e7dc808253e90801020801ebb000d8c816a085dce300020080100803c43017520808c,
  0x29a0bc0148080be2500972c806810ed3c0522080038f08005ab008b2900820574d4001e0800d4f00c9d8804a01e73c00ba4733500016080049d00d9bc81089ebc8c002c6eb934005208047dd0263b8802018b4e8000a5729040024cb99dc003e5000002a97e82c0b8d87e90006862aa40000a41684400061a3ee000540801c4f0009a880140807a0f0150d080283223800066080020b040434800e08482750004488088020e68004a7bbaa4002808004d5004f2c80080d3a9c004c080253101347c80020a2b48001208413fb0002ec8016080004308003d1059e990002c1d9d400161ddf48001202846400ce082d9850006c8808408034630778d0835408089c3003e38809608059570006ac802e03b280000c080028d15c228806c08020c3011430815e060d9402e608033c10594488054363d20003244410400180755740064,
  0x837bb90000fc81321dfb50034a08ab19f00001c80a80803db5000dac80363c75a0001c08028bb0140b8805c08007bb36b570804208122750007948028080004f0f945c802c080a00100dc84807201d02000a03f1860002a080013308004070210fd003208011150011088016080020908004c100a13500060800191019110801e0800ffb01c4c4803829ee34009a03fdb000240800551010098802c09ea699000010806421fca800b008e348003a080026908003fb01043500e4725a9c02ee0803b1b0004b08072d5990c00ea14ddc804141550d00002076de400543d472c000c08002690bcc3c80340805cf90034d4803c0801c2d0089dc801a0a91fe3000008800c08bba0003c0d5ea8001819dff8003001f4f800301003d80022080338302ccdc8014080c4910021bc804e0801ca5166e7080fc190da800300803299000e48801c2092200048080006102e890809c080008b13a238800e,
  0x8016c307ef5c801208001af080021d030d41017a075334029412bd2c0052080002506db00802008001a304ff40800a08006c50025ec803008099fb000d5c8044762b0c002e31f72800620808a5b0020fc80300727040022064800003608095bd00024c8096468858004208080770031bc8014224f9c0064080006105c58c809224e2d00408c1f3c000520800f5b00c3e48150080006d08a53480120800a57005f8880560803ca700917c801c03dddc0060080064102157c82ac0c36fc0002080220900b1c88036082746f0000bc804208730b10001288060080029543b95880840808c0b0003e0805246e78c001e06f8400008078a300042082200900007c8022080db3b00055880c80800b110c4238803a0802485009d44802c0ddcb403ca0803a4b000468802c4a7b6000b4080195b01bf28801008000c18378e8804a080050b0045dc800c15672400ca0855d3f000048805a08024cb00cb7c8048,
  0x80007f080013d0b822100a00820171001020801808d703b00003080565365b40054080144500edd480f6080a00d0002f0802e15de84000c049074003008a0b8f00003c80080804273005144802208003b900c52880a20572dc00180800a810995048084080011501c5fc80620800035080091d04d33900043792000024b7be080050080815f00164884b4025b3000800801763002030821a16101c0014053cec00720800935008290801e080474d047b04801c01a5a400140808c3b003764807608009591027388006084ac57000084809608004490210f0809601bd5c003208005d1006ee080c6080048107990c8196080030535c8f880c008030670052f8808c080045d00a730805e08dfe2f000024801e080026500e118801a080f3c10010048004086d3c00240858b7300030c801202db1000fc084883f00034880aa0f93940124192eac02f608051c10005f0801c0800d2b178728800e0a0c54001e0810c330002e0801e,
  0x80cdd300011c801603b1780020080150b002fd880702722c8005a09f35400184a340c0006077988001808726130000a8801460aa80000a09a04c500000c8056080033503acc0806a0809517006fcc8002201488004608004250c1bcc8026029db000220800e7d442b6c80121bed18000c08017f5000f9080060805029003bc4800e0800209080059f00d529002e02a5940054605b74007e08004a9d172e8819826fbf8011c23e30000ac87cd98005a08001bb03d68c806e25112800b209679d5000024801e08002931f9338806e088632300007c806c0800641007cc4801208008ef00ff2085c4383878000408000c7066b1080240810123000dc8801808b6f8005c0821e0000c101368000c08007c9008d508028080bbb1000c60800e41fa44001606fe28000c0800301021f008006ca350c0066081460300034880aa080085900283c80d208015290177508108,
  0x80606b000834801408002230068ec80d604174800fe08013df000b8c801e080040901b430800408003f1233a78800c080b5df001170801a0f8b9c009a080973900d2a880620e993c02be0f36580028080036d0233b880540801a6900db30801a0cca8400640800107011dcc8050080215b01342c8004c8433c000c081378d0006cc80360f4668002c080112723287080ba097684031c01d04c001e10cea800720802f4b01769480360807e7901711880cc0801efd093f0080021fc21c0024030304002208032e90038d080ba08008150c9c84802c03ae14007c06c744003c0801df5002d6c8050080013319513480900901a1300003480520800b6507bb70801a0cee640004083232700036c800e02ff18008408000a708001fd05f87103f00804c4b0003b0843e0802a6d0031dc800416f3a4000ed26f10007e080cbb9006b0c80640800bdd06d1ac8002080f7d3005cf88064080109d0067208026,
  0x4583400720804955002fe8802a07ab2c0044094d74003a080018501add8803e0c95103000004802e194130000e026d74003a5121600020260f60008802fc70000e0202dc00160800e2f0712f8801856e99800240800d130058b08042080455502fdb480124f6c68002c080637d005530801c0801ebb0039a8804a0866dd300004c800a2200500012081c00300020480260801f01000c80804808013f30019d08046083e59700059480260800cf1169a6880caa48c14004e0800883038a18800e034fdc008808053db01935c800c4ca2a4001408033470047d4801001a31c0048091e9c01ca01bde804a801f068019a0de74c003a06e1c0001808040b1006510804803f780001a080024b064ba48022cd6458001a09f484000ac1e6c0000e109db4000408010a30052a480380805803004c248030086ddc50000f48058,
  0x4add4008808008f5004e84800c06be440044028474006403816c0014a85f8400822000003c5fe4080687171f0001e0ef3840532080076d00567082ca935b14009c8ea7cc000e2012d8000a080fcb50002648002924910007017c670001a0f60c4002a0801237002918806426fca00018174570001a0828d63000794804608003c715a59080c80a2760002a080032b0098b48012080022d12329880180803bb7003a18803608193970014e4802808000fb047c94805c17852c002a080378d04aa50802408001cd0800425014e790006080322900460480240808483012d54806c0ce084b000004801804ab9c000a0801d390fc4c880240903f0000e08d525900005c804c080043f0053f480ce080023b006ce08064d4962800263649ac001e4932d00012080c77f00849481b674918000f6080050b048b6c86f01e4b14000c0800c5b4b46f48010,
  0x13811c00302bf46c002803d7ac000e080083f2a5680807c0d8d980054a32660023008104450003808046631ee40048080cb0300225c80ce0805cf90002f880ee8bd70c015e0800e8735e6108006546d4c0046080051b09efb88050023d58012a0805dc7002cac826a080003b2be3f08032080004908000b39d47ad005806ae0c001a082255f000098803631843c0036454eb0002e180e7c007a088b71b0000a08052080123111130c821e08001eb00c880804e473534005806acd400ea0802fab008b20804a08007370034cc80a23fdd38005a0813e3700058c8054080033b0058c4806a0241f8003c080006ba738208026bf6434026e080026910d6288050080013308001c900fa79003ad2570c005c0e95ac002a080101f012d7882bca744e0003008049e702184080080801813000a70807e080009506e7a480762c59680008036f88001c5f568000ce,
  0x80111508d0a0805a195e5400280806ac90005f4800e08001f3010dc080a00931800078080075700a89080184af76000ec02fb2800be0837b890003b4877a0801039314148810e08f0a9f00002480120806377000ca880123fe94c002008d2199000014800c08001f303f8fc801e1f2220006c0800779024068800c05bcf0001c081212b00061880a2080062b04cdf48020028664005404876c000402e3440026021bd8003c4ee300000a8700b400503974fc00960442a000400800c731a1ae08050080018503680083a808017c9288c50812c08011ab001d3880a0080031d0cb688801e08000fb01296c80b47d02bc000c080238300a7ac8062080264b009178805401f5d0008808001b708004430169e1004a081a17700119c80220416e800785582880038aaff9800420801b2300222480be080163d027858800c04b21000de08001910800a1f0093fd004208005cb005cd08002,
  0x8001bb070e1c80ca0800b2301885880623d21e4002e0810f1b00112880182b807801dc0803cf7024bc0819669236401e208471650000b082da08005512732648020c5f99c001808003f528168c802e02ac30000635fa0c00680809bb1000e14802408005950060a4802208191dd001de8807208222df00051c80540bdd8c00140816e410018f4801c0801e8f0015cc800e986c6001300828c07000180800e629af400120871059000140801c0708d8001e45fb1c005c33e29400220715b000740801efd0010b8800c080079d00a5d0800a299ae4000289fd88004e0800b9917482480a823e39401c608187b70000c0846408002abd59818805208029a7020184826cba3fec002231f24800bc0807d390187c0801e08001990ed0f4800c0808dad00c1cc800a08001df010668808008019a913fb08801e12305c0058080206901557c806623f760000202a13c001e,
  0x7bafb0002a090dd1300003c800e57faa0003608069df01b8e480100800c07002154801246821000440244780030620c48011808001990369d8800205a85c002a03a640002e0800709229b3c8066a6984800b60801aad00c70480421c1ab800040830bc5000060803c044808000205dbbc0010080127900189c809e0808f5300143880de081a0b9000cbc84e617bf400180270940000a0800de700405c801e080082174af308006080bb5b00015c803808038d7003c1480280800097047c3480a845a8b400020807d3f0086b080760409bc00060828acb000b588030080314b028f08803008006cda4bfc8805408000c102d570804e0810edd0001148110080fbe90001c4804001cc740018081893d00036c805a0e6010000601c07400a2080002f080004f21c00100140826f870000c88046159e4c00021bc0f8001c08035ef0004b0802a08015bb01410c809e0800c312df2808012,
  0x3bfdc01b004754400260a7690001e1038dc00301fad4c00e4080568d00d54c80be0800f0d3e1210808c080017f04ec88812405433000c80801c7300500080526271bc00240831e590007a4801a17492000c40800251080025f0160f90002022c8401cc0a0bb4024e6f0e20019008000b3026a0080bc088fedb00002880f098ba4800180813843002b588006080425b0003ac80040808a49002b448014049bdc004c08037c00d20800191012c00801e4e0cb4005a08002f5775830803e0582ec0016874248001208011fb0018b480321fb86000480801993007f9080244a2b08021407a4600042080663b000e648020696f2c005a58c8e80078082bef10003988108088ad850000e883dc08071830034b0803023ae10001808061b5024960803c0b4ee8008a06726c01ec84cf0c00260806c9b0090d08006368ac4000a,
  0x8000c7080028d02bcc500280815161000804818808009c700283c8156118978018608000e5018ff48492083ca51000068806a090fcc00360bb338000c08022e104e810801a08089fb0077248036080108500d6f0801c080338300e41880206ab7e8001c03012000062f0d6c0086b3d6c80010cef62800b4ce5980002a0805435004d1c802a061fc8001a08503ef000124800605a868000a08008ad204bc4803801f8c4005a0687e0004608173ff000bf4802ac1f380006608019fd01f08c802408003df0d1d6c800e09a9f0001e080d9d3000254805a08001b7895e2081120800fd1344ae4848e14d620011808006d90026d0810a0808293001fcc810e231a400030891aa0001608056ff009f24802ab87a60004808000ef019b3080320804d1b003844804c0803ff1000384800208008f9249a90801e0288bc0006190408004023dd3801321a5adc0054,
  0x804f2501118880900800e270bc7b8812408000e308000fb1b7b01001e080014b4f40ac81862a631803c23b3f3c017e08000c5176d78806861dea800401c4478006c0bcd9001223b996c005248b3580014305000000a0802615001224803e080075700ee3080040801e17111d38800208016f705977c800a080700f0006908014375d48000c080031d078d10804602e0bc00500ec764005816a18400c2080133709b530809c08280010001b882fa09370402b0463c8c013a2b5a3000540807087003a1881803c8668003408073c9000ae080420922d1700003c802a08003f500532880080be988004008001cf08002cf0082f9002415a3b0001e08001d3b4f6548018098efd100000c804e080003b08000b30935290048080166d08c6e880180596580002093a7e9000014809a08001b1008d30800e098b2400601a7bbc004e08024bb04c3e88034080036d3411f08036d61a0c0050,
  0x37500000c50671800140800f5b0be540807891b43000dc0805e85002e988038080014b145fa882a0080ef1b000118823208016190b8284801e080adc30001c8804408036bb010040800a08039cd00297c801e54501000360803dc90005f4804a0463d001da6931540172089bb87000018805c0878aab0000e0807e2913dc0136080467b03fe588018030c180060080016f080018d0ca8790008080e6ab003d8880240747100046080137b1c3e84815e08002f9074cd88010083c0950003488068080198115e3d88036080044f01252481360858b070000608006080021d0071f48030142b240024069804000c08048e501593c806608001010282788014077260022e1271cc03fc0537140186427ac000120803ee700068c8006080227f1021f0801c08003ad00ffa8809208108ad00034c806008000c1192694800a082083100012080120801e6d00207c800608008533081f08078080009708000b311a84100720810b5f00282c807a,
  0x80094f508130805208000b304ac1c80362db8e0000c08000c527a6c880d457eba0003c080032948f98880600bd748002808001856df72880fc080064901626080fe4f9dd4024c08006796a10a482b2364f7800940800de5260ac0801208001cd08002bd008c0500320804a8f00189880161da2f4003608003050052e0802c0804133002d988018080024b3e94e8800c48000029b2a98c0121a473c00c4500964001828c35c001e03db480042080036d08003a900b13d00b006f71c00040808fc9002b8c81820b0b831000008806a0b4f3c000201cd20002e080a7ed006b7c80420800607002f4080ae0805da300048c80184840d40012080043f057030803c0801343036858801e0800dcd04941c80da057a280016080017b0c9e648018080a0f300f2ac801e08031450008108078bddfe0004e0860f5f0000548056699c38000c1f2340001c7a1b2800540800151025e6080120569dc001e,
  0x5f97800280801b9100145880a80800355080061100ac99003c09c570000808050fb008de08078083588d0000508022080c63500845480360849ba7000240801e426bdc000c0809809000e4c804e03f7b00078084ea00054080142f02c47880023d968400120803d2d0263b08048253400001c089fa0700001880a20800c4164f56c8018397c44005a0801327000c6080240800071154038808c080261507354081c80825a29000550812c14999800ea0d9484000a08066e3000330804208b23790000b4801208012cd1692d88090080062f0a37e88092080768b000374807c08006a30050048006080016102d180819a08017410f28c48004819384009c080031d079b3c828a08388b70001788018093fed1000038801e1a9a2c0052080049303c01880e408001af07d2208110080032b00920083585446b00008a26ec0000408004b196c25880320802c87000fc48010080599f00225c807a02fbc0003a0800fd3071544800e,
  0x80079d003138800e3e294c000a08001f35111588074080188500b5908070126930002a87f144003c080bc8f0039548044080082300f11c8058040ca400268196e0006607f7740034080116301c464808a08000ef080010d19c00901d408004550050d0847a0808861000c9c832a219e5800502a6c980030581e88001e080417700c6c4802e080aee90021908018743d600032081156300016c80300802fed011b0c8028d9b624001402eb4400161a5278000208b0b750000bc81204055cc006408002dd176454801e08015910e7ab0801e0328740012080107b01491080860246d4001801a6840006080016708006df00f6c900180800b930079a880405ac2e800420351fc000e0808eab009d18808802ba58019a0825a450008b4800c767f3c0054080e39f00249480f609666800ae0852bcd00004c80543237ec03ea0621b001ce080214901a14c8066,
  0x800713018ab8803a08002650de32480146195ec00065a5c5000480800287026a20800a080083342d95c803608001610f11a0801451b7c800180800bf500ec08809c3a709001bc1d11e8043c0800425c04f2080020801da506289480220800d8b002c28802c08019c7061ac0800c01b758001e0800ce50041bc800a260478015e0bd3ac0100080002f078474809e097d217000020807c0efdd8000221d6dc004ecc12b80070067b78007287f53400720380a0003c0805903000a08803c0503d000080812b230006e080b8904b90004a8ed52400ca11c358011c0801ab9000970838e080061105c61c801a05aa00005e080026b008c1c811408001a50d203c8014080149f00436c801c0801fd300a914809808315c700008c80c00771ec02402461c400ba0297b80012080201d0c9424804c20657400540801e070190ec805608009ef0027288070,
  0xa97b8002c04aa2000048c93e8002408000b3057930806c27d0380014021f1000660c48997000004800a7bcdb0003008000df01b630801e21153c00209e13f4018427cf3c0212032db8005808006fb12121880a401dd100258080375d000d4082ce78b91c00600803761005f34802c032a9400460803f0d000a80800c0800b99003be8807e08036af000bf4803e07949000300581b00004080029500dd28804246b5f400267e9188002e4a0a5400560840e5b00037080580801c81145e00801e0d0dac000601b5880038080076d00746881f208004090d589c8246094f521000028800c0806c91001fc08160080d0130006008056264bd401c6080269f02e5d880a824df08001426c3b000280801b730cd8008048080edfb001ad080241ed188003e078efc0030424c9400ee08014e701f7d080780a8d800074,
  0x800aed1b3e048024080ad81001cd4808a080c2bd000ba0802a0836f5f00021c801e407e5000080800151632b408010080a3c7000a2080b403157800540543f000680773c0003401cb780044a4743000702d567000f807d18001de0804307000b0480324d4fe002140800b6500ce28805a08346e700006c801a19c2d0003c721dd8004c08005293c684080140c0c580024131a500028078780003608085d5003dd48026027578001608007b50e48dc80180819ee9001f5c80b4080022d069a2c80d440b9ec001608121570001b0802008001b712ac90804c0800347080046300a48901c4081b4e7000130810e97468403d228e830035a08022250006dc800a1643280024c55b00000e0800b9b0018a48024080b8850013cc801084141c006c0806da50089c48054083c88300006c809e0283c00004d78c68000eb1fa34003404068c001e,
  0x80187d04bc10801008099910001b0800202b0840090075524007c110ed4000e082588f000ae88088080a4ad00c0788014080292300950080160b0a54002a0800751c33d8080326a88ec0030cf9914017a08060110115788234031a20052e0b5fb4007008003f5065e148014955754005e045e400042080045d003f0c805c0801bbf00b60c802808010794d30348060080061700900c801e1aaeb8000205db7400224e5490000608000c104025480d4080d9f10057c4800c8ac96400721297c0005e078ef4000651e238003c0801229046980802008077810008c0800a0800a3d2472b4800e0810a7b000950805a34c3fc009408933400300802831007f44801229ff100060080356f0017d0801a26384c018408165bf00108c80e0c544e400580841d9b00003c8062713f800082080452b02c94c808c03128c035408000470356248040,
  0x82296d0004a480140ee204007807199c002808003479ddfc481640826621000944807e04fab002ac1ac84800960707b400460800151027a80809c08002516e47688008080650b005df880a0083c1eb0000d8801a08006cd01fc1c8064116b5c001a08001670120e8801608e8fc002408003970098f480840800e95004b3c838c0801d39001624802ac7d8a0003c05f9d80012334dec0004556a94000608005ab08006d3002e51005a468c6c025208007730077588210121c6800140800d1373b13080161e83ac007e08001d3009e28801ec4c68c001a0800049080006717dde90060080094302a2388052050cac003e0801543001778801e0803ff102d4dc807c080085d005f948032089d8f7000080801801a510001208059e3000974800408007371e66248012080034732ca00802a080e6d500311480369a92c0002abf5be4000820d0ac001842317c008a0801843001d388084,
  0x4fdaec0024080020900d75c803408004b10071ac80c62f2140003e0800acf4db35480400aa7ee500000c80061a39e8000213ba6c00060805dfd004d1880660803e8101cc64802808001332fee3c800e69953000180804ded001240803c0800823002798800a0800f5b0480248002166cf000580e7c000038080125f00e570800a08036230049a4803c081171d0015848054080f79d00042c80480800fe9076c14815c080254b0022bc81740800eed00288c80d26af6f800840800125080037100df81041a08010a50029c4826a080e5450062e88014243dd00012080089b001f9c80060678a00018d216f00004d5fdf8002068bd080012081f2b5000c5c801208003df10b9e0804e10f5640040080067f003dbc801a0815511000c70803470fc38001208460cf0000cc805c6346c4004008007cd0037d481f40d603c02380250140042080110b167e50802a08145c700012c801408005d518239c801c,
  0x80026926a7448018081e923000e64802a08007d3050fb8800e1615dc000a047898000e0db29c00d22a83c8000c08008bd00554080280213f0001a0800a8100724c8030c1133c004608004cf09e0108020080d4c5000550804809ae8000120808c99000f6480b20cef58013a22bc740070080002f08002bd07d88d00aa0ce8f0001208004430313fc80160801d7b000c0081ac0805e2700314882fa9bd0ec0148080043f0dad248014082116d0015ec803408000df080010704e0e5001a2b1420001e8206cc00228cf8e000729b8344002a057eb80036080033703536480060801b310737d0805a080039700e31c80da0839a4b0003f880c0293498008206b88c00200fd04c00ca8e77f00090080112d0d68f080140800d01009d8880a209e71401540800bcf24aa0480128f3a48006e080dfc70005bc801e220000006a080091d031df482120632380486,
  0x801b2f0058ec801807ebdc025a0800eb70436e880cc05081001961db17c004426b2bc00b803bcac002408006a3249e7c805a0800fa31d8f5083e4855378003697f35c00060804681008a30800e05aa9c001e08001dfa70138801e089344000a8ca22800142e92e0000a4291140002080273500d7788156065d4400667cb3d0001c4afa180014094dc4d0000108028081f6cd0002a0809208024df00b1ac83184f2f04013608001cd080033b012a2100b408001f3080033d00e269006c151020000e4fc88c0030047d7400c0080028100e50c80f608045bb002368813c10920001d4080107b00691880de01dbd4001e0806fe300f06080060300fc000808008830c7f6c800c08d187f00001480a202fae8004601e0240002a241c8000a35d60c001406b36c0042084f8f50002f880220800e1d002e8c84680220d4009c,
  0x803335008dfc80a892bf14003008008e101f1948180080076100a0d481860c09c0003628bb4c000e2de738002408287fb000c5080222764a4007e116c1000ba69b55c00180800cf701182c803208007bb07f3588028080065b3e92f8802c1bdc000046080099b02c91c804208005d1b42bb0802c08002412db438804c082c56700060080c00dcc80000e04837400120887dc7000040806608098f900d56480b8080658f00807c81ee0801ce1000f58804e0802e030027ec857c08008ad01208c800a0800301301c808062b469ac004c0789e400200800dcd001b44801204edc00046091089d000054802a0802047148f20800c1702980006957d2c002c0801247009c9480467c933800241de2900050080963d005810800a9c49a4001866776400120800ed505d8b880a808002ab048b288020080487900188880461ca55c001208004d50033d880180ac8a80066,
  0x8197bf000f80821457559805540897d0000a08007ed0737f4801822d5ec001208000b3057af8803008002690088f880020802a4f0306ec805a080065bb04af080041af4a80014080206516430080240800b2301826880820817e4f001f2c804403c73c00160802a6d017700802a080353b01e66c80260800e350191e08082cc018c003008004254f320c802c104e8400d808037a90011848052080011506a59081880813927000f40813e0802b8d0327bc843808c601f00001481da0ad320001267da74001e080096b30be40801c2de268000c080014b08003b302a511000628203c00545ada4c00060660f0001808001a504a70080120801c2d009c548048278b14005028f61c001c0801ecb17e92c80126284100002b4ab040102080080f003b78803c081b97d0000d0828208002e30ad7648022081b3b3000138806c086d90006c080017f01e078801e08001af17109c801e0802063003de08072,
  0x150c8400d4abcecc00480800cbb081af4805808280150001d4800604c5d80020080058100ca5880280800dab008c288108149b68000841ec48006491f0b000b4080002508000d3070cc9001e0fc66c003207eff8006c082df79000050806608000bf94f03c80480801d89000ca48010080023b1a8e8480840899019000084801e080007106c5108002174b3c001c047a240026c4eed8010c0800b033c261080f208e405b000014808e08006790738f0801a08033b90288f484b004b9a4005a359b180028251e6800aa080881f011fec80540800eed02804c80960800773107f30802a08086c5000fa480821a1318000827306800160800449022014803c108ef4003008030d70005348050083ae7700007c80a20805b01010480801c04a8c8002a047dfc002408008f500c6848014ca187c0040a120440042080013901338080a21e41f40006080097104a2508158,
  0x81410d00078c8006080012508001f301ed21003609fe4bd00000c8026088e9e700003880a601d9c4000e08001670bff00816004b2400152039fdc001287d7780016080651100039c804801d49c0206081948f0001f0827408066290158888230086438100011880300f48e8005e0828ccd000da4801e08f3623000030801e08468a30000848084567b6400144c9d4400cc99e26400220806f53004068801a463c9c0088080580d0035dc808c0f04f400d608003f1005f40800206019400300853b4004015dd4c00780cef64006601cda000380800259574450808e6f4344016e086d48005008037c901b818800409496a100003081020800d0304fca4801e080004f393e108012077a6c001449f2c4004208000bf0fe2008258070b5001cc0ab438033e1353040024080006b080007fae446d0066080d943002348804c06255000180800f0b005ca08012,
  0x6d61400660802eeb0792908002080274d0578a480240803b7100067c803a030e7000380809ce90085a0804c08077410011588476080064100836c803a086bc80206092e69900001c805e08008bd008ee08024082762b000e588002272b94001808004d5012af4801e07ec280036511b64001023034c007208007eb002478800c03ab6000c608020650007748006080071317b8d8803c08ebf0006202e334001e01c510004c517788009601d52c00c009089400500824be1000064801e058bb0005808008230393c0801e08001c9080023901f4950020080128f12d52c80040e9eec001e0800b93001c80801e347c940008080322906e15c8052830af00062a0dd74000a080abaf000558803c08002590da7c080300802a2f06b3a0801e709f2c002a08000c70ac4d080b40edfd8003c08005770057908006080f4ed006744806059ae0400085181c40034,
  0x86f3b30000f080360800259067f4480a4081844900160c81180cd32c00a42102bc024a080059f003bd080360803ffd00090c80d214ac600024080033d10be2880201bf008004808016db00695880240800185bebd00800607726c000a043fe0001a0800ce301d09c800403369c001a0800c8300c530803c08023f903cb1885c8087aa43000078800c080625f0095d080840800a5704591881ac229db0001208021f504f9ac80480807f79002164803a08000ef15a6f880b4c103e000500240400004210b5800620800c7306662c803a080004708000bf35b38100a80969f57000030803808007d3005440806c080033bad664880a8a0aca80004080026510d8b0812c0804e9b00bc8880540800db7027bd0805008013c300b5d08018158e4000640802b8d05515881140800481021b7080e683b9c401da0a459f3000010808808283e7000540803808006cd07b050801276e2e4004e08b5799000050801615c9fc00e4,
  0x49ffec003c080024b0e6ea48012080008b4340b88020964198004c48987000ce080b66f002624804e0891bc5000038813e0828aa10005148130080357701080c81e8081c27700088c800cd15184003a082ab0b000300801a07982c00340553d40008034ad400a609c681d000018804408051a101868080420804121001894813c0f216c01dc0802359004c7c8246081a2f30001c0803a30cb7c00082a0304001608267830002d0800c25021800b4061890030e224ddc0022b77830002c0808a23012e78804e080029318d454803a0807e61001488803202023c00780dad640028080016f080026b00f805002c0822a5d0001e480105592fc000c04f16400360800f47097368801808227a5000288803e1fe76c00286a359c0020081f4930007dc802e0800061173a3084561f8d740036080017b03df38805c707e40006c08000df08000e9812a590012080065512ba4c800a,
  0x800b9b6dd3488084080047f094250805a091b91b00001480e42ef7cc0100081f20500114c804408185170000ac81d4080cee30002e484120802c870008a080382671300088a439a001200851ee7000060800608039fb01c31480140806139001a3c809c080008b0a6c9c801c0b553c001208134c300016880080801c3d005ea880220813dc5000a7480269062f8003007d3a8000435847000260809af700a5dc80520204600030080581500078080320693ac00d608184c7000150823a0f1b0c010e5c11e00026099c7c00460810567003ac8800808000b3036308802808024190513d8800c074bb0001a0bc1337000004807e1121e00006025d8c009608069e3000e3881080803bcb0014d882f208009a90f3ec4804a0800053115fa0803c291e98001c827c100080081d5d50001d0816c0738780114876f30027808001fd025d0080180871e55000070802808704ed000180804e,
  0x95678007208070a500118c812001df5c032a2ebd1000a21ad3d4002e117c9000a808003470072c0800208006110b372c80b201ab3800060618fc00380800a6118052480400811cb30010bc800608003770dbab0804e0c524400a40455fc002e04bb70002a08006cd0056f4800e02ce60004645d68c003c03eab4001e080023b18612080420810f370026ac800e085d127000040802e08020ed0006cc84040801a93000a94806a0854e800120800b6500707480060800209010188800e080049d02170c80160806e95000210814601d7f4000c080028305f64480640800db701322480420810799001da0800601f674001a0ddc2000de080d9f700428c817a08011d10018b0801c116448001e08003f1020cac80ba0800aed0049c880323cef8c009a0802a1d001ad080061f350c007e0aefd8000208028ed0006d4801c0800755a109648084737b2c0056,
  0x80172304b408803c3f30c000c01c92c0000e08005b3006434806616a2d8001c08002cf080036d004fe103021535e4000a08000b306bad8800c08004eb046230802a26b65c0050080244d00227c81ea08024f706c7088014c7460000101386600050080139f00134080b808001f33a4b508044080de830042b8801e0800337004dbc805ed42c5000bc08005030059a88166c06d2c0048080007101fb9c80620801e2b0007a881da08065ff0002a48054080adf300a3cc801008006a304e51c80060800449048d50812c080013d049098800c0a404000ba0800b890eb92c8108085e445000114814608004690c7b7081a80805e8b001f20807a2e9184006a080962f001248802a0801639001314800208031c7000740802e252e34002015b66c035e08044d700b1d8800e0800cb505129c800a0800a8b00ae18807809bfd4500001880540800af300b3a080060805a1f009f6c8066094ae80030080ce15001368801a030b2c0006,
  0xc99eac0012080061102be30802606de7c0214080033d4af4fc8422022cd8014e198d8c0008080074f19ec048018080050301733c80420800c9d002fa8806c01f5200028d1b590001e18bcf4001e081780d000b28800c08021a1061bc080e63b851c005e08002a50338e881762522bc009a0845d310004f8812e2dcefc0028080df4b0028bc80da080152b0d3dc8802a08006b90477ec800a273c300018080010f8956e080205aabe000b20800eb12ed76c84f8080025704f0ec80027741a8002e026d0c004a80d7a800162f30ac0044bafa9400781ef0440006086103d00009880340811087000780802a09c3e400240200040098080753d00079480406796ec000e0800b4711d80880103cd42800140c61d0008201ac7c003c035c0400440804d83001fdc813808041bd000f4c81e60800ae700163080a8080023b08005d10082410004,
  0x806a93001a20805808083530168f0806608001a3080074500f87d00260669b8001c08003b3013860806008000a708001eb01e2a10012080006712f0e4806208001f302028880ac0272a0007e0287dc004a080017b0112f0801601cf2c0024024c0c00d25f449800020800ce3003bd4804803ad240046026e68004a08412c900005c802829ad8c00180803263000f6c80560801b410171588064080a5a3002250801e82e80400b048e3440036083aa51000298803604b32c0042089cfa1000088821c082782f0000e0829e080c02900216c834a0819fd300023080222a81fc0030c7827c000601c56000020b8dbc001649f230002008041f3000df0801008004a9006810806e08023c5129c4c80521005f00080080001d0864708048141d00006c08002f510d03880360800e590037ac801208020ed0b121880420b98c4003408015b5036c54804808037f300255c8066124f50004e,
  0x80393d0006e0808e399024001208190fd0001e080c6566844018208178610001d081780800be10f50a08152086f92b00013c805aa29b6800243a2e00002808001613b57708024080006d03c8e880fe08528d900002c80600800b8d00184c824c0800bcb020e6481ae082dd330001f8807e0ce88c00560800dff005ff08034053748002032c4580040080b3030003188006159b64002608000bf08003290528b10016611de4001a0800f43363170808ac154ac0034a872e40044080e98f00083c80700c510c00320808c7b003a48804e7d5cdc00701631f4001e080acf7002df080960800bb92867ac80aa7396f000de0d7a1c022815c71c029208000b30800269045781034479c47800e2b62eb4001a080028d084800802808002a50103b08012080a65d00039c801e080766f001530802ac7c98c0002451b080034080705700873080c80800443004900800a0237540026,
  0x6a9d880056080e6390004c4800a08000950f1c98800204db6c0012080002b3ce38080663fc644002a08004250049a080540802c93001dc8806408022b70419d080980837c39000140800a10da9c00667be52000260814a950007948036301a6800d2080025f00914c82b8080e56700071c8144080064d0232548522080189b00cf98802e080073702ff648030797b44002403f1bc00060800347129318806808006a1002c08800a08013d9044c7c800226e7b0000c08004cf7ae6188078080071366bd38804c080091d4aaed0801e08da5c002a080002508002932387a1001208004eb0039848056080ba650001f0800a08000b308001b101afc50042c32d78002a080035b01ac64805a0800241043a70806e0805315012334820e09bfbff000018805608009591e331c8010082e21d0001a4801e4d8d70003c08016691a5248805008001c1016198803c1de16000940800dd5022fc880360800b510020dc8006080018d64c980806008014e70e67c080b0,
  0x8034d303c0a880300806d2b000558803208088fd0002d4800a080371b0012608006206cc40006080166f00eec8800621be5c00a80819ec5001c1480060806b89000ea081ca0800f5301415c82ec1d6dfc0048080003d03f4ec800c670f2c003c61866c00da081396f0008e0802a0803ae104a62c804e0a0ad97000010802808003adc754e0800c56fb380014082de1100022080223b0a540024681d8c001ab2a6600030b72d40000621dd3c005e080566b0288188086080c005000c0482a0080115f0510ac801202fd08003c080028108005090097d1015a0800515002e1481c81ae0ec04280800eef000f448028080096b36c24c803c08006f11503b4800c080079f002a6c8050ab331c000a080836f0027d8800e08003fd003ba48040026484001441b09c0034080016746e27c800c5edd54001e0800fa70ab9d8800c0b4b100032081972f00155c80360800b89b87b008024cbd0c80028,
  0x801ba701f0b0800e0804751000854800c088344f0000ac800a080077931948880267a83b4009405fc9400780800083083874800c086cd49000114805c080006b21b5ac83c69c0fb8019e08000f1011f2482ac02716c002208065e300d17080500801091001550805a08086d1013d8c806a0801f990013c88072080de7d001e84802a080032b09147080300803ebd04b7b0802a0dbec40030080296502024480660809b8d000b70806202311c002e0875c67000030803c4abd2800140560f00040080107917df3080660800da30266948012602d60000c0805d050151388024119f4000200800557223180815ad537bc00e660af0000a647922c00ea080017b00cde080a42442b800460801945017094829c08005f3044714808e04aa78002a0dd6640014082e12700064c8006080151104ed9080a2b6b09c004285e62800a64ee0ac005a08000c11d7588800e08035710039f4806a,
  0x803b1b0015b480324bd1c800280a63f800a80816da7002328808008051e3000fb8806408029e306687080180831cf3000240804e0802d9d0016bc805a0735f0000e08004cf003a7c80120800c9d25ff108052151bb400f00255cc05b818393c01aa080092b8a05b8801a08001190168dc807c0834e1f000174802c10b9140016670bd800306fbdd8000601ab5c0056080173303a16080480800a810c709080ca11d75c00360215d00002080167501511c80180804ded00773c802408017a5002bfc80180204d400120805777000340801c08004bd007b4881041d2180005e08968350000fc808a080096b475830806015e0d0023408020ef0a6cf8815e08115b1002a8c802a06ae6800ae09ba040424080253d006534800208000430c959080160aa8440074082fef10000748034a1c73c00aa0800a3d002300800c080187f03a238806402fbe000bc080baa1000488801c,
  0x9643530000288052080285101c7048084080020908005ad01611d002428431c001e04de68000c08a08830000c08030080065347f5e0800224829400460809eb3000cf0808c080015b18cc088012081c96d000104803a080240b036120802ca12a08001c03db30004e3b4d5c001e0800e090184f88036080332b0008dc8006b9de400018080008b035eb0800c867a38009e01b58400880d34ac002a08000171c4328803e0803c530023a481b608000e5109550800407837800fe080cae5000404800c4b995c002802f5440002085a80001008063ef0019e0803c2342580018080a45900508880240800f0b022d1083021e04dc029a085174f0000f8812601c06c00345fa30c003c08004a366858c801e5a1590000c080139d023e68815008079b7000ee8800e086135b0000a4801608026c3000750802c08009490032188006080020b01ce5c801c082211100009c80140992840028,
  0x28b0800280913b250000188032cde674007007001400120801a0307188080022307ec003a0802ba5004c988024080006d0cda40800204aaec00640233ac00c2d2bd7000605603b0014e080358f0060e480a4080085102c1d481ba2b9788000e08004a300bb24803608030cb0007f0802808004fd03d38080b60802beb017264835e08019ed0ff108803e0800a3d001894804001d88c0018023de40006080ac57002a60801408007c906c698802e08003730f566480fe08040a30010608064074a7800681760080046082252b0002c48152019e88000c3e18c00012dd70ac004058da6c00860800c5b026b70806a1f245c002c080ef7100349c800c0800ffb003e4480a80802d1d0004fc81aa01aff8001008b361100007880260801d5d03616c8024080035f00918480220b76f0002c080a5850003c8828008005db032e68801a01c4fc043e08034970110788150,
  0x80008b034f08800285a464004208e4b09000010800610a9e4001008003b30e129480c01fb384001e01def8009e1280a400ae021e5002bc12bce80056080004f7baa0c80460802b2704c4a0800e080259700d0cc801c7513ec00e689fb0002a009c34001e0080020b115c00802e06e0640014029324005e0800e6b002640800e2f942c0018047fbc00823e6df00008159820007008002830229808080bbe680000405e008000e056adc00280800dc920487c8072080052f00559880240e1720001e918984000e0838dc500056880123956d4005e06ebf8002455c9e002a6080451101c974800268bc3000d267d93c02d42c5f44002c0812ea7000254812608010af01fa60802e48c41401fa75ea70001c080098f87fa0881c801ef18000208031ff00071c8054278f240012,
  0x1493e8018c08002dd040260803e080271700256c80400219cc000e08d3ac300003880060802363047fec807e080124101694080360801de10124c48006080009d0800347089199004823cf38012c080048b0043a083960801efd19198c804008059f50018548014084d4530002a48036080329f0005e0804c08062d50014b8806208220af000e2c8010083bbfd0003b4800c234ccc003c076764007808004ff00c33c806608009c7008118800cc9e1c000080801fff01f990802a51706400d20803ad50079a8800401c770002c12aec801200800db739348880640800761081c90822e0801e010e6e8c82b86c192c036008096cb0002ac802a07f3500026027e74004c73764c004e4f99b0002408001af070ba8801a8a363400300adb34001eba65c8000608008213bdd94807e0823789000110806c0d5758003c080099b1e740080425d8684000609bcb00018080260b1097c08034,
  0x4cba8003201a9140012035690006a0854b350003548024160404004808005510030b484040c32e402ce08000b30cdb60801e081b4d500090c8032085db2f000040801e080b49500016c80040ae4740002026a880024080015102599080d002ef500020089896f00005080180800223265ae08006080043f0818e480fa080191b0010e0804a0816cbb000d948060090664017208012af036948803c0801ca3010d10805402a3480026039b2c0006082f647000110801e343b14003408006f73081e4802c0864639000094800a351de0003c080130d002538809c08002870a0d70801808000c7080019118288100620803a31034f5480dc6f69fc015608006bb4f54c8810a01aa2c0028080057700d3a4800e08010b1005048803c0a76e0001c08f16a500001880fc0800e95005c10806c080d40f0008888026080384100067c8016b0f6a000560831c8700010c801608000ad25429882d008003590ba1088138,
  0x4c1690041a0202b40096080ca75000d9080182861600066080ace7002a1c803c0800053117e0c80400806b2d00033c8054080ed4100390c803e0800b7b01790880340802b6d000bd08042089c75b00009c807a0802ac50033b88022080144d013d7c80360f92580006080055700ba3c80080802969006a94806a14470800fc080267b023dc0804402c75800cc080045d6c15a0804e080080f7c3ae4807008021c1012a1480c6c337c8005a138774004408152e100031c826208009550e500880840800481080085d003391003e0aaefc000a080064d68fd008030081276d00186080309443400002075cec001c0800e87157f4480360800c074ea698817a08005db2bbc54807a080fb1b00011081840895f8002c080899b001190809c080169f00cb488096bd6cbc002a0800dd500581881a48c0b7000340288d8001a7b0124001608017f3007bd8801e03fbdc0008080ab05000604803603d0d0004c,
  0x80753b00027080060804ce700236480180802a8b01949482481be77c0276080011903584882a40800061865230804208003df17ebfc804a0806ee3000ab8803a1a0814004408007515849cc802802603400120bebd800240811659000240801817cbb0005ad5aa4c001e0fa86000480800089026d90802014719000d00807ba100375080e042d310005a039cbc001811c66c002e0819b8f000270801478be8800460800e3b03240c8026ad49d00046414c2403ea08036f700045080366b2fa402e808004cf08ed1c806e08145c7001f88809648649c002a08004c10a71c8800404431000020801517003d548040080018500b0dc80621ee7f800467e024c00202c0e7c006408007276a35fc80ba08001f700d7a0804e0800e6b008bd48032051560003c080094300c308801e080838f004d2c8006a701a00004080149901b708803808477e5000268803c,
  0x801c3300792c80669b1fa8008a1e0c6c01ec0802a25001a948014400c64008a08f7547000050804e08004e112766480100801f9d0acd1c80604efe1c00e408003cb0a9f4480720801e6d0086e880b4080032b004f20801205948400a826cd2400ba0801c2b0027a88068133498000c080010f040ab0801e0805b1f0005148018082295100064480120b3300000c0800959003ec8800608002b3027ca480300801e49000d64807823ab74056808095090018fc816e0851071000120803c081c47d000108800e0807781001b5c80060802b31001ac080c40975ce7000018801a080504700ba7c807c080b9a1001b9c80e47932b40002078ac0001008025b10009608014080006717e0a8805a0a5f6400220a7880008009e180002408007ed002e888006028d7400240802ce10022c481b01684e400fc08026cb00ea8c800a1e7f680030039d980026057f44003689f5a00028,
  0x80fc3700037c8012522fb000ee08007610459b4802a080089f001fe0800e0e83ac00cc08021dd033b84802225cff800081df0d80046068a2401e2080107b014d8881000800fb505a3a88018c5b758008a04c98c00a40808eab00d6e480b297ffc8005a08042b501338c806e080184d002228800605510c00485c49dc007001fadc00620800053737cd8807808d5ee70000288144084ac0f000070805e08a62af000024800208004c1d2fd70801608011a10028bc81380806c050098648144095cc401be03373003a008005115ea3708084075fd800500bf67800540800fa30021a0806a08004c100345c804e7cb9f00032080074f0a7b6c801c081b5290000b4801411bb74000c52eadc000c626e9400061a7e300070326610000808000ad18c7c0803a92cea4003201b51800640890a000020800059a1997480c004e85c001c,
  0x176f00000c08095e3000748807208006c510081480720800d8158a0e08052080011ba7415c80744fb94c01de0801613003d9880b4080083f02f13081642174c8006c0ae950002aaa7e8c00460b79f000129644f4004e036330006e08efc47000014802a0800fa700ce0080c60715ac019208cf74300007081ead0deec003e02150000040804337006cd8802a081f4ed00012c802a03b55000061508ac00480801a890038f4805a080002f8c730080080a5d77700001080ae0800d0100f914813e4d244800540801d71004690804c0f1ba800d40801a230021b08244095a217000018806c08013bb001d108036082fc5d000054802c0b8e2c002a08209a70002a88004087b0cb000030808a0855c1900015c822406bb0c01b65620280006296dbc005e086cd5d000060800c080041b0080e881e00800059190848802a081028300044480380f8e04007e08000f108006fd015819008a,
  0x82643d00016880080844419000128800609074d90000448018080022d00ab9480160814def0020d0808008007d3013cf0807008001750199b0823a08006d30b4a148020dcfa5c00100800be901113c801a0801a9312e758822c0449d0004e11d08402ea08001191f3e40800408002c50166f8801a9a1a34002208001910aaac0801e080c5a7000d4480c20800449153e80801ca14ac800140800859218860808e1452cc004eb35b7800e60b88bc000c080167505ffa480100ca524004a103ed0006c090128001c0806e150084c08036080061126c52c80da080406d0006e080a2080097700c9c4801e0802e9d000620801e01a4d400961821e800ac049da0012250bea400d00816dbd00219c809626bb90003e66c1fc0054289cac005a080cef5007ee88028068c28001808082490091f88002080086910649c808a08063eb0009e0804603ea240084080041b2ab4548026,
  0x80008b099708802002a05800300407f800100800abd00169880620801ab100281c802866d76401e2069dd0072c0827ef500048880be0ebe24000208052190028e8801004aa18002c0801cf30098008016056994000899f8ec00121bc1a000181f4a100012243ba4004c34e894006607ca88003c080064d1c5b1080120800139080037300cfb50042308d78001e080103f2e5e7c8006080580302d780801e080087107829480200e042c00580bab9400142d5b5400a808003970d82ec8084089abc001c0807e290018fc816208066eb0004c883660800d2d04d964817c9bcf8400782f582c00520802e85002280805a0274a4002c208024000c08002650086248022080141b0288a8803c055260013e09c745500000c8002080019900e1e0806416bc480146092bbc100001480f420a41400080beafc00060b314e90000088070,
  0x85bb0700006481e407bdd401fe0c99c003780800ad9001fb080080849f4f000140800a087dd4001808380cf00006c8014080227f0020a4801c02b104008a03adb8000209dcf4004261ac80000c0806f3d000398802a117b9c0042080049d329cf0802e080385f001c14802408000e3036f248002653e8800240800d011ed3a0801040278000620804639008234807e0806475000bc08232039e04022a05d8f801ea0b271c0312080038fad29b080440bccf80022652d6400263b6ac800900802d1d002588802842cd98007208013f3001df4803876dc14000a0f8e20002c024c58001e08003770114ec8034080b9d100120c8030713c64005c080052f0055dc80700269dc0020056ecc00180371e400820800c313303488002080028304685c8018080d259000544803c871c9c00061000029140000810804d8300004,
  0x967d0100000c802c284d5c0010083528500063c8038080025f0ee1a4824a080010103e32880440803a5b004300865e080023b00999c802c0800481080049d0043dd00060800593137da080420a636400460800dff00c9f0803209d5ec003608005b3472400803c026668002a0800955001aa48016080dee30001088078aab0c800960800ffd00135c8030080263b00fbf480200881e4100007c801e13057000160800a1f0ecb2c800803656c004608010f10afab8803008006a1af2be8804464f120012c024cc800160810da7000f3c802c07714c0040080affd00059486420800b4704c680805c080e375000818800a03cc8400142786cc008e0800edb131850805608004cd0800679003f35001802cf6c001e01dea800180800239006b6880725387a400be05c358005a080037300615c8012080008392199080c021e5b0004408657e5000118807c0804bb3000c908032025a3c00be08f7900146,
  0x1b5574009c08e05c0014080035b009e8c802208c2df7000090800808369910006408016097bfe100000c80240804fcf00e91c80600800ae519785c808041989c001208004270053988066080122b00587c80640864a1b0000e4804e080030500a2a8803208001b1027a4c805e080017b2e2bb880625f9abc0082080028317ded082fabbaa3c03c644dbd0003081c9300002080095900b37480969e264000220340d4002408000e91e99fc80140808fb900b054800c318b440094af9f7400320806ac100048880540915400006632464001e543b480018081244b0020c8801e05602400645f77bc000e08f758000608e9d7300003480be08000f1080038b0181e100260800841001ba48006071518001e08015f723b13c800c08e055d00006480fa08089450106808020080067f5e4ec0800614cfd400220800a311a45108080080017f03e030800a080300d00882c8002035468006a,
  0x8003b9b08d44803a08001393c79208074080263502837880600802983005668807008004d50caa88803cd996e00014240e6800106b5a880038080052f128be882440800137080047f00fba1016e0800d69412c7484fe0800251051438809c0745b00024363a080020080202d009188803c08c7645000070801e05c494000a54edc0000807c970001215779c000608000df020180801c0d34b80012080024b00acbc802604f37800100811bf10006a880084d6fa800280803f65008238800208059170076f480b4080016108003a904e79d00e40800e6b2722dc811416b6a4034e0815e59000ce08492080a83b000a54802408001e70c65d4803a019f80007e22458c002408094450001a4806c4d54640006086a5b9000198800e088111b00007c8064080e8bd005f3480360803445000c1880120814783000924803236e48000040800da3005d188038080148d0085e8808e1dc0ac002408069e50055a48018,
  0x81ef250001e0803208110bd00060480468aa89000c808002e7181fa080180800ce3010b50801c081610b0001f88096080151f001e0c810e01ba5000bc080075771379881900e08f80096057864003045666c002c086e09f0001c4800c0889f1500002c801e05282000060800c9519468c804e5a62c803de080a2bb00139480066b38100258909500003a077ebc00fc0859a8b0001bc801a024860008e080917b00023480240f222c001818a494003c0807d1b00e604807e0800a1f038a48802c427d0000460a9d64000804450c0004080026b0ddf4c80360800209026df0802c0fb3f8002e08005570e54dc805601e0700058079da00012080001d080006d6a395d4002080652f000458800a0800761005bec800c08010850026c4804a3a49980004080149901e150807ebf16e4000608000ad080010104c1890078c759d80006080058f4a5a4c807228df88001a,
  0x80178d06d8d8801eb6fc7c007808b6b49000024817608000c108000d3017f81019c082d78700025883b608260090001f480f40807217000f9c8012080005902ecb08006080017509f96c801e1c37580050080008301f4f880406c526800328056cc0024080154903d91c805e08004cd0e7300803c0681180024080004908001f704884100ea35c664014a74ec6800020b0744002426d5a4000c39babc001e080cec90062a8800a0800bf51b9b04806619cbd800c8080396b0031488064081f1ff00120080e6020ee4012c080a79500c7ac80880800bfb02538c817a05b6c803380814129001078803c05d230001036de30001408097d9010e8880ea302af400700802d4900171c80260800503012158800a08005b396d92c801a505420004008001c10387608006024fb4007a0800167036e2081a8080642b008fd0814a2bacf400f00800649ba657c800e0de2000054134678001c,
  0x6453c002c09f19c001e08082cf017068804e080109100219480b4080434f00178c801e08005fb08cf1880700fb8c80036d5f5c4002a044ef80030080091d00a818801e0800709bdbf1c8036080187d0284a0802408033f1009e5880ba08017b903144c801a08007cd93b750808208006797efb94800e080015bc6161080a0080242902ca9080e02a76d000180800a930059e086cc08072e30011188010089dd800020eaa4c006c0c1c1c0010080222b01cbfc80720801b8304cbd8803e080016101e26c8004085f03300006c8008080329900972480b408021f113f99480a60800053b7a080800208166c10005b480640848dc004e4661e80036417ec4003c2435dc002a043c20001a06ddbc000418489c004a03b99000400807169001650800c0802a5f00e23880122c4e7c0026080011b080013706bbe9005498ebe0002204814400180806efb001404800608001b7081ea08024,
  0x236c34000e067538010c080045d96594080e40800fd90fb0b8808c080a2a90031608018d1e510003ac113c40014081d41f00023c805aaa69600010080008308006df021cc1002015e500006ca5f80800060809ac300050c803c080008b03d754802e0801ea100dbd8803c080002b66d7d08002080963d00163c8118021c5401c4085aa670000a4805e0802add08434884567181f400f20755f800b40800907022f6080a20bc65cb0000048030080019900c274803008f9d5100002c802a025d780034080163907ed20800c103e18003208045d9001bdc801c15740400c016b894002408000e386a4d480e0090168100004c801008158c30006cc800297c040003cd5f3f8000a0ebdc40026083b5800040bf76000120800b6500f24c80380aeb44005e08006f12c331084d609beff500001482880832a7900031c8100080095f0cc474801e08006d9d4a4c8802401b3f0005a,
  0x1ebda4000a08139c900013880327067e4005a0829fa10008908016081618f0008ac81a608006df027988800a08008230026c4802008000b31d28dc8054080795700524c8034080315d00738c800c586d04001a426c08001e08298ff0001dc807e080be5d002ed08018d25660001008006bb041100801e08c96a900005480600802e0300099c807808019a307a3dc808c08008590bc3cc80664cb6b0042c08005270848c8805e0832a95000324816201c2d800d20806ca100059480e6080049350bda88022052d7c003e0800c2520b7a88030080303b002398804c0809ef50033f0813816b840006e0800cc7015a54802a0804513000490801c080071f013f3880500800a990300e8801233ef6c00220f7590013e03f69c0156080066506f768807e02dd1400c81fa29403c408d7d2300005480ce595c28003c080001f2d8000c06002dbc000221ac0c4005608007db01c5d0800a2450940024,
  0x8001252eca34803e1a2270007008115b10001b080320818abb00013480546c51f4000c08054d100076c801e08078970066d0805e0802fab00da1c805a020340000e0910bf100004c829408072cd00ec8c80340804c5500e0c4800c08003730056c48008dcc684005821459c008416bad4004a080048b0057e0802808004eb4a0a90807808075fb000f6080300f4e0000300800751003de0805c08058a3000518815c0ef8d000340822133000eb88024080002b080026b21f7810042180000bd81c8c801a0800be9006388802208005290389ac81fe0374e800f02d46080036080350900045c803e0800653a26ac0801637c17c001e080074bc0379880300805a85011508807a0953140010b242bc00560800dab0463288006080121d007954803c08002690153ec8028080355105607c80d4080051702ce3c83f008083b1001414810801b8e4005a02cab800ba08020b115025c803a0800b9301bed0801adae4740090,
  0x800ae500e7c0815e03b30c0024095e28100001c80661b20b0000c08005bf1350f88042080105102c22480240805c2900214c80540805a950009dc800c0553ac007601f3200018080263f04437080ce0800a7f29f4c480e2531bd00018080055767f1a0800e0914fdf00001c803c01e56c0048080397d01c43c82d408073610046d481440445740002413858003c0804bdd005170807803e020003a0800fa106242480080807c7300fd34803a080179b000d6880ba0a4b6fb00000c80360802a97002f2880fc256110015c0b266800900c0fd800087d9b28006c08002650462b0802e08034970180e4809608046df00040880a43be780000c01df38004e0801f39007a84803c080157d001114803c025484002a081fcaf00048880160847c8d000054821808107c03a8090374002408010c10012ac80760801e89000c1880200800af12b0688800405fb2000a808000974b08108012,
  0x802a6b0866c0803c0800757023518801c08006ad015c30804203c5040038080181d006a3480720800f4708a7d884c03eef9800ae07effc000608014cb001d70801408023f901143880460800a63461214802c080170f0025fc80820804d950009c0803c0805d17001c3880380819be900233880285781d8002408008270021c0803c3be63800680807415000248801c08026dd00a74081200d098000aa2741740040092f340074227af4006605ee5800460800751002ba48030080148d02ddd48044080895100317c800c0221b4001e0848e7d00041080c06a86b0001208069290006f4807608006650e1de08138bf6a300528d115a0000e217e6400dc080269f0c8d54801a08013450210e8800c089175900004080966a6b8c0070080c22f00045c806c0591cc00020802bcd001558801c2dbee0003e15b9e40030040454001e080689f0005f88024b018c00040,
  0x8c639b0000348034086dfc700009c801a029c48006408021850b09a0804408039dd0163e8801808aab5500008883a20423ac0064080002f08001513464f50056080658f000610804028fad00066080007f08001850e40cd00b4024024001e0228c0000e0806d930015ac801008013af071c7c80240800fa35268cc804402752c0022080cdd90001b080061a64b40138da046c004a060e600060080027702d320809a08013451f9efc8036907f8001220800bcb017954803c170b9402045756ec00785dfdb4001c3a01dc0008080028308005db010a55001808088ed00fe4480c4030c3c002a0800c2521de1881d45dae3002000b75500006081ebed0000748004bbd844004e08001190800301036f6100ae0800a2100543c80f6080481d00034880c0080927500ae48802603e06c00164d0460000c04abf8003c0800397054f30810a23a94c0186d7f4b001d43a3d480024,
  0x100004f0b079080c20813409000464803a074ec8003e023eb400240806f4d0007b48046197e38001401d4e00006059cec002808012b531bbac80504a751400c43693540002031dc8002a0802ae3020d1c80421f93c000340802ed3000b5880200429b800720960c40024080092b02341c84600807ca300033c823008002ef0130f4800619c940002a26b0cc003093045400160806d250035a080ba080064d00cd2c800cacecfc001e46525800322b6a7400ee777948004208075970016ec807e08003e50d225880201114e8001008135a9000d0880f263950c0034080fdeb00026480080695b4008aacee48000c0ff9b0000a0803c970031748062080cb590052b880785d6898003408240bf0003c0805005d52001080804fbb00275080303fcdf00184798fd80266095c2f900002c801c08001190122048050,
  0x81c83500018c806c08001850104dc801208009e3009708800e08112550003bc800c0b4344004e080076d002a98806c0801f6701dd8080664b20a4000601dcd8001008031db001de8800660075c005408025f70208d480800801a8900214c80b47298bc03ae0801181007af081fe01ab7c00180805395004b3481a4080189b00217480d615c6f000500800053080058f0503b1006408009710033788024037d40000c589878001205367c001a0869a13000110802e08c85c00a4080095f0f7c0480c6080025f0a846080480ee730000a080215f0153fc80120801f0d050f58806008a47850000a8800c080077316bc00801439ef68001e3bf68c00040249cc005464616403900c975c01f2624f4800b0273638001c0ed5100014067fd8002824d5780098860c7800f6080274d000eec8166023d30001808000bf080028101ddc100ba08534410002c4801e,
  0x80bc99001fe4800a08046a9009b70807a0812e2f0006a480160800a8b56dcf080020800acf1931d4829a136c5800a226d41c0028057834000608012b9025ae88174223e900098379d0002c403572800360801ec5009e248090666044000c0838c950000dc809a082b6000180b049000c008002bd04cd10806203f92c0022043ae8000c0800d4f1c707080a8080003b127f80801208018d902a774805a0891b670000788090428ce800ae08024f5006b04805a08025130561d8800e0808c3b0002fc801206abf8000a080015d02f5bc800c37ffbc0042b964d8003608086170086f4804227745802be3fd20c029408001eb0cdb5480a208001bb03f870801a08003370062ec80220800c8300de4880260800269025094801e0800dfd009290803c080a4d5000488836a08c02d10000248042080096b090060802a0293f40032048c6800662ffcfc0006080003d0800061095bf10016,
  0x1b758025c080074f03f60080440800f4d00377880700b3388004e786aa4001e08001bb0800239008ac1003208004fd005c6c805a11ca880034080040707cbc0803c080302900193880208beaa8004e080041b00920c80480801b6b013ce4801cb04234002019edc4000a08008dd78e190800808005e700b0c0801208020ef0010cc806c086bce10001dc80d80800ab505bf94803c3eb1bc01d20800043080013d06baa900023ca1b40114080438b01051c818699c940002208002870070ec80600800a130d1f048048080109303447c81440802a2502a804805408001bb012ccc820c14650c025608000d3015d38800c080014b00e2208050c1e880001c07f5a8000e031444003008054b3000ff4803002d6040012027c98000c06ac70000a226cbc01560803e6301fd7080c608000b328125c805008002873d408c803c268acc007c0809749001a4c80080ce3a6f000004804c08bc26d00009c8104,
  0x8108f5000530814423add8015608018550264ac8022198f180230155b28029a3cb31400464892580006080003b1f32548054080de9700132c80307dabc4001e09e8c8001a08004690bffe48028080e197000a2c8006026aa8004a26ae2c00a003482400ea0800e750315f080061696ec000eaa6258001e1bebac006c521c8c000408079b7000204806e4b1c30002814058000963b8d7c03b61e86180018080259d0016e8800a0ca11c002a03c870003c0800fb3003a9880f8084195d00015883660801a0301f2c4805e06cc6000660801ab9000d8c80680bab8c011a0835b43000190801625251c003e01f418003c029530002e080337f001374800e08127c90030b88004080f0d9001a10805a0486cc00e008006df04768c803405b80c0288080035b0e5314807e799ab800b0080038f03c68881f8,
  0x74706400100839b2900039c80062e653000980453e0000608191e1001e2c812c080b0bf003c2c80040802861000bc4801a180080002413ade80054080a3c700017080160857ff700021c802a2042d000b04e0df0005a101b9c00600856263000094809408001eb0def9c809c30c42c0018080a4210096fc80202366ec003c0228c4001e977e4800240852d7b0002308070080128f01cf50801e08005fb0f84248008080387d000ba4804e06969801ec7c8e90031e08039bb00593c800a5992800002080037300805c80460802d07000ff080480f52200050082cc0003c080de29001b38801c44aed000445c83180178032d7800ea080023904b5ac827c0d98840024080184d000f3c8098300f94004c080102b001d04800c4b279c004a0d13f0001c0306a80002082b7650001e48024080c707000fdc80ac0833e5d0000cc8092,
  0x2e0b8000a4c3344000c0800af3004f148084080730d009c9c83020801c3d000830802408012234298488030091b28005a0c90b850000048052080bcb9000a50802a080448f036da4803c3f7c5c00848e089c02ae08004c101c84080700269a000200806fa30026e0804020f5e00068c30c70003408e45d5000048800e0917b4001608001250875a080180c9f30002608006fb0113cc80760800c7300b298802a3b855400380801b2f02996c806008049970068548054084f361000194819008006a1050cac83f6080006503960080a208004c1016c14800e023da00006023bc4000a043680001208015670182ac806212644800120800305080050b010bdd00180259640006193a38002811aa380014587bc0003608032e900478c8048024d8400602b30540136080006d038ec880c80813d050003988016095bb870000248080081210f00067c80220719b8000e,
  0x80015107029c80483ddb7400aa86c75000280b8fe000260805471016864806408009a30044ac806e15c7f0007c0b8a28000e081a9bf000584801e080384701546080fa081053d0021e480781a835c01040ef74c00d2030eb00144080738500068882a4a04ac0019a0828e2f0002b48022946ff8002a082475d0000cc809c08000830c2a24803208171bb0002f880780e20b8000402fd60003808e49000a02631300018080541100b88080300803e65000de080322245940058080095f003c3c82582cb6a4001e135f60000c080c4bb0001f8801208015cd03c3fc80a40834b9100040c8072080184d000a888004110e50004208003290762cc801a081076500096880040801a3f00d650800e18c604007808b85c01f2579e00005a082a1c900015480a0031434002a3427f8002409b97001b808012470e1800815a08399650000fc8092,
  0x1af8b0012c08001d3c63d38803e08005d1012b44818c3f151c020a081834d000730802801ad60003208004b16e49d480780ef59c005e08001df4313708036080013708001af027235000608017ff007ba880365b4b14001808082f100066c807e08230bf0000c080380a00f8900001082e808002e701f48081725f0004000e0805eaf001580800c1d9b5800a008001c901efd88092100000d8c349480160d8a9800202c52c8000a2d231c001208133730002a0801e2d4be4003c080f1070041948092081ce650008c8825c084d5db0001508122242f8c00160366600026080438d00d414800c0d9ffc00280801bf708913c801e139f500030080073702bd7080240f8bf8005c144650007c0801d71105168828418bf9002320800c250551f4808c14b2d40028134fac00181decbc001402bb2c009608d9aed000040804026cc4000b6080722f0049fc80a0,
  0xdb93c05a808000e30150a48018080add1004dcc801c080577700042c80240800ffb04f35c8032199520001808333bb000070801c08002090e92c880f008005cb009768800e0800c95002d04801e08003fb0068c0807608016db00276c80060f86b80032080085325ae348240154454005a9cb6f000460af0a4000e08006c502c9a8800a01b6b400020563b0000c7182f8003401bdb00006055e2400180800b5100840c80064d7fd8005406ff00005610e26c020230f03002ea080356f00c74c80520803457030f78805a677c04002009d34c004c0803e87001824808a0801a510032e881146eacf0004208003370c10d4803208016f900a708801808004a909dad88072131774002a08000ef136dc082c8081b2ed000930806e7f306c000c0358240042080286701dd0880280814227000168803008074dd009a9880386099c8007808140fb001318813c,
  0x8001f37734c080a402c9c800dc0399c0011a0800151080028100b07d01c2080c9890009d880ae080d45f0007a480a80b904c035a0821b8001e08005d1322cec803213a038005a080048b3adb6c801e113488000c080ceb7000800810e080076dc6015480480801349002ca4801e08046cf0194188004080067904a610800607242c001e2ac34800680a049df00000880660585ac001c72b43c003808007f701eac48022140ac0003204819400428cb58801e408622d300003080fe0bd4beb00000482a00806c3100167c803008002cf012c5c81c010b2c400140801c5501a41480162a2820003e05c074001819b80c007208004c712587080d002e59001440800c5b004ae8815c113df0001a59395c00160917d00008274940000a080050b2c68ec801420a49c00881a7f3c0036826b1800f221d2ac003408007e116a6dc803c,
  0x95b6c004208006a300226080341e0588004e8a2a3c0012080cac3000198801e08007f700a0a4804a1757f80156086f78b00002c8024256fac001e4eccf800160801d410009cc80446b9f2c0028080062b0968ac80aa061ee0009a0a49040054047184000c080130d0088a4801e08009c75e0bf0802a086f7c010a0801d5d001fe88484080006d080007110cc8100600800035080004755e9c1002a229d4c00240805c2f007dc480060804f87000a08802c0808eaf00034080060803ed70040b4802408001250779d4803a0817b5d0000a8803808000e90a40c8809c0e1370014a08006bb008ffc8012094336500003880460800ceb0b559c801484c4c400043a47540078080030102b11c80bc0800b15024c5c8106080fc61000648804e699204000e966470005808000490bc100800608000c508000c70298bd00ce0803d97035a688018082532b0001d8804808011fb0103d8800c022b800034080458f000c48812c,
  0x80006506edb080940dc0c8000e080138b0128bc80060823ea3000320803c08055d9000b1880220802cff003834803608010210a3f08800608002e318cda4806208011390e754880522f4e3402e80d40f400669eb6c8004a12575c0006080017504c978803408008212573a0801e35fd0c001a04b6b00004104268005a080d70b00875480800805abb000604800ac2b6e001220a2bd404f6080048b98ad5080a208001f308008f9008d9d0026080025103aa20802a1796cc0012080077904c4c880186a4248001808002bd1422288036851084001e0976600058081241b0031b080f8bb5b80002a081707100017c8130080064d005bbc8036023760003c080b2c30025688036080061f233e5c801a04c6b8000a0800c070090fc8096458d48001a0802a0102d5448118080109101448481e802c7ac018c084158100022c84320808785002c48801c9155a00078080023b0512708086,
  0x80823f000a28821c0802e0300424080520a4b9c300000c801a080229d01b3f88004080d099000120801e09c793500000c800c170a54001808ac741000054801ecda3a0001a26e174007203d9b800100801ba700100880ae04395c003208001370133b8805e111ccc00b60801da7002d8080b8080013307ce9080aa14fb34013c08007c302fff481dc08009230516bc818a08012fd01bd9882f4080006708002ab206d91001403234800784c99d80018080a27d00080880460802b7b004224804a08003370278d88034b5a7c0002602e81c00a603a6c80018080066508aeb8800e100006549a4dc8048b92ec4005e080314b01131080ec0819489000098803c0802aeb00914080dc0800e57007a88804e0801a87000b64801e0802fa5032b508038083316f00034080ae0cc0dc002e0800dd3003b5880380806ee90014988078162b48009a6183cc015e08007c3082e9882f4080064700ef30802208045770012e481ee,
  0x23fc280056080f0470005d4800aafbb880018080336704e3488060080cb05006ac8802c10f4b0006408001fd007ea880565beac4013246b47801a8080a229001f98805608001b7008df480d202ab48005edcf61400960802911017550801203084c004416b6ec008e081d3c30002b8814c7d9ed0003008008511a5150808808001612b67a0800e1b2e54001e063c58007819cd3800940b51d00018081405d0005408056b818fc003a1d8e600308080003574341080100805789007710805c01abd800a00800cc7005058803008008f905ae8881200270480036080026504cb24801e47b410006e022d3c0024195f5c0018080032b2ddc6c801e1ea160016e21061c001e08257b9000128802e02bcec005ac53aa8029c0800a6101954080d0080803f004ce0800e3fb83401d208003d1024ea0818808009594b1bb0806c,
  0x15bc8000060807a590004ac8024082db4006a084a5a9000078800c080010d08002930165c100de5889e4007408061ff027e84801c0b5a1c007857a20c0024080037133948c804e0800e7d07881080020f3a4c001208008bf1454c880c405b26001b0160080000808014d502c2d0801610000139fd65c8032080001f3d18a08280080082908008ef001fe1052a080835d00d7bc804883249c00282c007c001e6b96700080080d5f50001f0800a02c2bc002a0800419114eb8800e081ded300034c8060080016f013c348030080628d0210dc804c080030116944c800e4f934800067e2f3c005e08010a531aa30801e1441a400500b30bc00660807aa10036f88042d396f400040739d4001a080107b001fb8800408072d70028e08038080043f08f11080c0057f7004e00800443625b10802a0809185001b5c800c01af44003633da78004c0802e9d000e4080360fca5c001e,
  0x68880c0032080062b04f8b8801c080076d28b7208072083c53b00024c80127ef048004208078bf0002f480360800dcd2932088032023d2c00460800b234468c880660800a390023f4804e080151f04ca1080081e5b400004080d9ff000228806c0803db50026a0826008005159f9ca081800cf820000408033cb0722588036087ef8900009c802a03ece8007e08004456355ec80300811449002574803608008695f58f0803237f6fc0094080efe900279c800c0858f6900020480260802bf90006e0809a04740c009eafe550008a08007271f6d1481a208065390049c8814608ea275000044803a08017f50a0ff880020cf874006a08000432a7380807a1575f400120800e87038f18805e0806b5900053480300801393003cfc804803fb04005aa12b48002c074bf00082080121f107e5c807408172d500012484fe913a0800460a520e500000c80781aefbc006c080052f8975c4804a085cc4b0002208030,
  0x8104a10047ac808a0804f630002d0806e0805d470009c4809a08000650ed000802408003b373291887aa080067f1f5ad48002080097130c5608010080025f024cc0800806fb5000460f0174004801b33c00980269b4001c08007eb031704801201da78000c0800f5901ac70802c08002f5047c388030073cd800060f0f1c0010227cdc0006027d80000801a8d0001899c1c001060a798cf00000c800e054fc8002a01d6b4001608006df43c69880aa0803e2900d6cc8060068c9c005a8eb2b000181213600094080b1a9000258803210dccc009608000fb0a25a8801c94611000920a4ef4018c08001853f0b9c823435b5dc057c0804c1b0045dc80180658fc003c080048b018d84805208022850015d8801e637c44001401b5ec0004058f14001a0800829002ab8804008a7719000018800c08063eb00285080180800cb5004c208012,
  0x12b1d4000c0808f6500c6348054bab6ec0024080156b001004804e080f319005f4880340801fd30882c0809066c5a000269c634c002808093f7004aac808c0800065024f4c849008ecec01a4082028100021c80020805c05011680801c0800fef21d6088068080321d002528809c08000f1320140804608037030071348002082e8f50000d0800a073ecc0020080193300ed348040080653f00651c804a0800a9301e17880460806fd30169448026d14e30001803b840001c0bbc98032c08038b7012d30803602225c005e080103903f7388060b372b8000c080008b0a58708014080118d011008808a1a248c03a80801843000e4482c408004933ca9b4803c080017f08005bf01099d0006082f32f000548801608988c001408024f700116c806492697c0018027654008a08006bb005388802008001bb0800593009329002808000bfddf41880300803023012ac8800c0247b000560934d85000014806c08065530007ac8004,
  0x7eeb40016033a080006b6fb440014a263740016bb5fa8004e08028f704821c80860807b5f018980805808230f90000f0811608133d300370480640828eef0008c4800e08e7ed5000040806408029a1001668809c08032c90015c0804a080738d0006dc800608248390002e0802808116950003f08042898e3c005a2c9fb805040800d6909bb508002b3b064000c03635c000601f048005a0cad1e50000048070080307d036eac80540668ac00f83fe10400120800a6f008a98848a0802c87010674802008001a313558c800408288d30001748002080548f031718801608007f7c4fb3c8002c79f7800462c2b2400080659cc0076323700002002e9c0002e08007610030cc803c11c76c003e01bfd0000c0383f8004ebba33c00fa2313d800ae08087f70027e4817008b327f00005c801208003fd036b78802208028df0104f4801808045f50005348014,
  0x8000c5080028d035fa100120800565016134802a080d481005808805a080004305246480204ad524001eacb3f8006a08095210003fc801e025b4800480812491002178800c0800265080028700810100541fa4a80006039b94001e0806113000c9080300800a210064b0801a0804e79007a5c80040ec994002a080121f0017a08006085375b00029480b408006230078b4802a08006cd45112880a2027144002c1dae9c00040a1464b00000c804418d0e4003a664e18001e02217c00900805d1700069c803e0965e0000447b488005038e9e800160c8a3c002c08161030004ac801094929c005a080166d227220804e28103400aa8064b0001e080335b003874802803ce7c002a01a4f001a60b2ccc035e01b0d8009e02b754006035107c015a0317e803aa417a2400061bccf8006aa4019c002c939214000c,
  0x490a14001c03549c002609dbe80034080671300f0c080b01bf3200036081a02300019480420a0f90009c080003b080005338027900dc58ab80008c04470801c00a40e800f01bf1c804a408001b1b787c0803c033a68004408008ef0274408006049dec0030080033b00aafc801226d4f000480813873002860804e124d3c00ac08002cf09264c80201a41ac0022b77128002c6426d0002e08022ed00273c800e7ca4c8004608088cf002694808402bb0c008603ec680040be8618000c7600e0009e080020b0452fc8076080006505d9a8808c2c79a0005a0800a930053d480782c007400900654ac007808b9e4900003481bc0801ab9005534823408058d5007d8482d002a8ec000a080159700e6b8808a08011f51ca8a4800c1c10ac003808003971ff09c808830be2c0056080059395f240801e08015f70181648052,
  0x801093005be08260109de0038e799e84005a080064d00bb50817408000350a66f882000805ddd000268800a093b4d900000c80e6080fca70006f880163d8c6c00180801b23001d648020255a9400120a47c8002803cdf80098080002f12c3e8807202c84c003a08003593adcd080147dca8800303e4838001c03b550001a080098527dd2c8040023484000c0800f0b171024805408000c501f49480440803b1b0242ec8256080042d0046c882164500b4008608017f3031570814208e1b2f00003c828e1cb3f0007e0800527006054806c0800329522d5c800c080be79000a14803208292e10000a0800c080830b002e78801e0800083162eec804c6399b4007a080011b1e58c0807616ee04003e0802335003098800a080017b080047f00af8d002608130990036f880106d402800081561d80006080c6b900089c80701b0864004401c33400a20789b000181f89a0005a,
  0x91031b000014801c08002595d3a748006081ddd70019b0801e08001a50da97c8026545c78001c10b7b0003eaa9a64001208011c54b505080220931bab0000248078080db1100132c80081b4354009ccd39dc003c0801ec1000dc480700800b3f150e64802606f1f0000a04fa7c006e0871b85000080807053f160003208006b9270f4c80488ad65400062140a0008408002591d099881fe0800d8b80fad480120803cdd01d068865a1f8044001808177950003448004049f14002a0806f3d000768801e3bab1c001e080038b05c0408008105530000a41889c00060fd830001a083495500067481500804cf301d7f4800c080228700539c807e0801c27000dd8800c080017501da10801293827c00048329a4008a0800fbb00fc30806c283998003608573e900009c8084106aac00360255d8003808005290189888022081fef700020480543a800c004e,
  0x47b6800140800cb90064c0800c266df80066095be4300001c80060daa10007e08000970266e4807e020ff80018069388002806da28003648eb8c001e081bc37001110800c08053b900c738802a080013708002e704b84d00baa5435000c008011a7040fb080f21080bc001c084f3b100030c80180806295001584803201cae0005a01d4f4032e080018502919080c00801c3d01617083e60800c11018ee4811a790f90004636ba3c0002080c4cf001a008064434958003e2a75dc001e0800e9b2a8180801285372c000609e02c9000010806a08075bb00e78480080869e530000748082db5ef8005008013933ade48801e182b3c002808070750037a4800c080185526e08c800e080044f15d0a88040080cf9d0007c8807e220ecc008698bb8000d015bee0021c080085102131880085e4a28004c080023301140081502ab160057610065c0020,
  0x90e8a0000a091c8c7000024805608001d3500f20800c08016d91ba23880401ae03800061f61ac004e1054e000c20801ead00366484f20801093004e5880ca0802ba900945c801e066738001408001bb0dffc0800a08009a9c56a0c80320802a730007a880460801b55000ec4810208057d10002b880c80a9ca49000008804820f3780082080006706f1bc802caeb644009c08008532876fc804e7f1b48003434d280001808004ff011970804e055c8c001e61a2080038ba69e8005e082aba5000504803e027cb000420800935008da4801e080399b0090b0800483b608001a08087a900044c8028187fa40018025f2c00d80800d210062ac80320814e75000dc08190080af4f00186080c0080047f01242086d4037d98000c0803e1d0011208016c8a8dc00060824e0b00007880020852d8300028480340f7efc00060800515005730808603d8ac000623e7180058,
  0x24f54000e080016708001b70ae801007808004a30107f0802408076c3001b088012b5f27c010e0808249000a48803403606001a608009d9c1129c83ca10000530e3c408048092af0002c0801181000da8800c080397900b5408018080028d046150801c0802bfd01144880440800295165170800c1e3f08001e080055d0b80cc801008014e700449480ae8b1e80003e08040db0041a4800601dc18001807313800300501c8017e0540b40222080359900142880800879280016dbbab4000e1130e00042c7c694004e0800a8bbf0840802408001cf327ad88054080393d0004f0802a081cbdf000154800a080137b023e38800e08285bf00032c80960628a0001e0295ac001002225400504e6574000a02e95000080deb00007c0800b153e6c8880ec3af5d002b6080ec1b000fe480aa63fc700012080059900332c809a12b8c800920802b6d00076c802a,
  0x8010c910c098802c0619a00294091c78013e082f6170000c4800a08010690020e8803867a9c8007e04e71c00100800b5d17a69c800c080e1b500066c80121267e000660800f7f55d1548044022844002a0805e0d002cf881780800b232a106880c808007f754456880fa1986cc00ce7f2a18002e0810a0f002724819e227430021808d5e0009a04218c005a0803275001218801208010030018fc8014b20f64001239398800b401fae000be05beb400d2080004708000c7541c810044080b40d000b488024470030001c081364900010880560802bf906bd048060cae214006414f97c00f808095350002cc800c246f6400185e142c017471c5b400181682a4002e0811767000258802a69588c000608000a30800167051ca9011a0576fc017aaf629002160ee1dc004208004c7003060801e083ca4500054c80320725c00052,
  0x8006f1066d8cc0c663dd40003824055000b80800305051ba0802c08000c518194880ba08027e303d8a480ba0800907005a20801e08020291713c4801008000a308001011551e5000e081f11100014881d4247880002a02f20c006c08001b17fbc7c80a034547400120837ba10004b08018020ac000060802d43000924802ccd6a240028080195b0f80c480300743f400200807e73016324803c080501b002b3c8042084948300023080de08005ab07f8c4812408064c701a5ec80260828dd50003a0839a080699700f0e4809c1b0c9c004a0818fad001f608006080d6ed000154800c1e0d1c003c47b96c004203100000280800a3101305080020801a2307b6c4806c3bddfc027c080ee4f0049c482746638f4001acf11c00028110130006608000e304329c806c4817ac005aac26a8005c080024b01b760800a08001e7d31904810407801400045c1ef4001a1b2c680028,
  0x801c8b004b3c80320ea5600028080013d2fcd3081ce080425501880480f014f3dc002a080004f08003b907ab81001a08123cb0005b480f408015d700762c80d87ce44400ae028cc802845d3f10001009a8f000140800a570ed1b88006080864d00e024800a0873e23000078808c3c0910005408104ed000278803a0801ab101428c80140801cb7004fe48034080ac37000174805608016db001a6880fc080016f0da680803a93ce3401861b990000e6099cde900001480f4079c8c00120802395011268800608013070df89c80600802c7700060c804a08016af01a6d88048082061d0000c880e40800f4300985085200800e210022b0803c08110f5000708800c081e92f0016e0804e9013d4002007e97c0028026b2c006e8247880010080075702b30880384633d80030082528500006880060f41d4010e22e280016c41a288014008006bb1cc6d88028216ca800120371f400b4,
  0x800d7900746480020801f9d0021708018080035b036be0800a0801ca5005814803c03d56c004208221630000f0805401e7c8004a01f3f400e2180000d65ba10c012083b9bd00006c81a03615d400fa08095050001f88090080028101cd8880445ea8300016080091d00a1dc8002041ce00012080fe4100010c8010080132d00a584805c1a73a400720654800010111a2000180800301005430801a12e2c4007808023e3004b8c8022d34fb8003801a3380058088b9810000a8803c122fd000b0286eb0016e080015d0a648c839c0f3e2c02d0080007108008270285bd001c082e943000144801411a554000c17d17c00303b08fc001c08003a91fcc1480487b642c00620800059126ad8800a05c97c001208d78001320917e330000248044080089f1be68480280a5ffc001e0800bdd05a9a8805008018e5026d288034080006703a800801803aa100066,
  0x80c3d1006e3880a20f5ec40046080139d0016f8802c080206300a8d0804608225d90000cc8044080070909983c801c08004630304bc800c6eec7400060c78c00014080020908002dd016989001e0f358c001e08007c30459e08018acf81000660806e4500499c800608035b7010ce8801608266590000fc80020314d8001808001c90325e8800c0456a000a0081d18b0010e0800244d6ac00760800f070017708026023e64000c0800e3b0010cc803408001cf23001c8606080050900580881583a23b8005e0588e40024070d04001e08003130ac1288002080003b1f1bac8096457dd8024408003fb12a6b0804a08000ef080010f12eec500120816f2d0003b8803c05b3400006080d96f004bbc801608000ad05bf6880500bdf88001c08002a5634b308014080895700312880180809cbb0061b8803a08012710014dc8026078068000a0800061080007110464d00780800b510042e4813a0e1b60041a16a75c004c,
  0x2991c001e4d3df0000813e28000660800c31004ab4804c248e5c00f80813373001094800c0802c17008a5c801c020dfc005a063a98000608016d310305c8080080e243000bb4823a0338f805640800ac1d2a7608120081853b000820803689edbc004c080003d359e2c801e07d46000300802ff5041d008006249abc001e4f09680030080394102d2288066042d5c00060800c07014280800808000bf070930803c8517c800487544c8000a055a64005408007c3032e2c801a11e388010c3d2ae0007a080dea10073b4806408000a7080078b0211ed001e080020b0a2288800e08030a9000cd4800a2ec968002c081cc81000b60800436e4180030080026b080067900bce9002a038b74004e2df258005008011d70fd8b8856208010c937ac64806608056e7012e58836621348c003eb6009000060362fc003c04d39c000a080013d6610688050,
  0x80006b35cd60803008016b5004740800e08dd49700005c82f44c840c02a6080016f00c29080604774900010055d70001e07dd0c00300804d41039ccc80180378540008083a3d30001cc80a0081bfe50006cc804a08003d75287a080bebe635c0018196ee400540800a9f0031a4805064ac84009608008590050c0802a0aea0c000408474e500009c802008006df00d4e480d60f4fc8001208010e711b98c804208a63000ea08011631a4114804801d5a4001a0800c91081c68805a08004559c339480d608032f305413881a45e5b1001aa67fd0404f8080215f0038348024ab4c7400020801633165f80806c071e280018039398005a08282f7000eb480067dc048000420dbd0007e102bf400020855927000190801804bb80001c090f607000018816408015c5002380807cbc8b78006e0935d3100001c80129e35b8005a051b6c0004,
  0x9825c014c0837bcd00076c8102241cc000ac2498e8001408002ab017d40800c08038a700591880645231a0002004b0e0001e2c68f400405bf32c00de0801f1b0017e88048080286700136882be0801025006174806c56265c006c03e9f4010e08003f52152508048080d081002ac08020080083301bb80802804b8d00026227b0c001e080149f00779880060806f9d00023c80724b27e8002417a310013608097eb00171c81c20800727040980823c082663b0002088016771edc000803901c001e01f1300028902f40005c0801e070040a88028080095503931880560800269016b7c801e08047050008508018082d9af000220802e179fac029008019310bf6cc823408028bb0099c4802e21cc600008085106b000310801e1d357c003a07dfa000088b27f0004608008cb1e7d34800628ab0800143f37100054349da80004,
  0x177820010808009eb295cf080f608034450020e4812608006f7002c78805408001cf080059f008b71029a2261d400940802a55001164802a190a40000608016bd029c34804a01b32000100801069002580806604a27400480803d970020c480a8054324000c7ef6840024080089f003354805cb9ff740052080040f038868803c7ac0a0001a08003b90800757006c35001c0dbfb4007e080008308003a108b9f9001e07a25c00965250f001e808010b102290081c023118000180812079004a70803ca44d08003609e4dc300000c800608166bd0001208026080766900610480dc01e57c0026081016b000730802222dc64001208049e1006828801a08f144d00001c8010169434002c08000d310a51c805e5bb0c000c0080939700144081d0080526d03482080402d38a0015e0800c41033b1480121e76c000761a5f1400480802113011274803008002a105f79c8020080015100f8d48364,
  0x840a59000228800c0800dcd0dbc30805003c490001208006df10bbe4808802031c004a024ed8003a08022e107c8e48050c4276400ee080bf71000558813a0a7974008a08018c7261f1085b225eb0c003408005930cab84800e080a1e300aa6880b20801f4900e07c80060801a1104d028800c041a0000620800347024a94800602e2b000120801e0b00250480100906cc005c09d4ff5000014800a205da0000c08011ab11d2e880ba7dae04002a0807a1100294080360804133032ff480600945fc00c608001cd1027f8802a080883d001cd4804e0429d800182f890800386e57c8002208011d100779480240c587401560425400020081c5d100008080d259670401ce128ec00028080002b080024b095df10030088ea450000308008718b800028079ef0000c1c84f80170444ff8003007358800a603867c004439ee040012,
  0x803b1103bc048062096c88000a020c7c00a208000c109411080fe3e618c004202dd7000de081437d001904803433eafc012013e0e404f8d43fac013208019930ab1f88008696788001e12e7a400ca17b218000208001e7528a7c805a080161b0010608030080001d1388008046d56984003608006df005ad88080080048100cc58802e0803d730437ac8002ab4ac80054052700004e08007ed01ddd4804e08632bf00002880220801d5d00089481580800293572f8480ca080649f0099c08072038fdc00260818bad0003b080100801619031050800206b04400ca280ea800080802573016378805202c49c041008006c507064c800c060064001e31dc9000180c3700001e039c8c007008069a30077c4813e3767280020081b343000118801c057330001808394e10000c0803c0800869b4b7a880b40800c7703a4a080320859e1500007c800a,
  0x66214009401eabc001a0800c110055408006084f40900011c80640204e400180802f290008dc80fe08001b1133640847e086f79f00006c800c02487c0038081ed1500062c808a08002bd0eade8805e03b2740050019e64018c080538302354c8066080166d0d4f088018080011b046fe88010080008301cbd88030080a0e50001988042080028108002830424d500500800e3b29bb44818a08005f308cd0080680800265136630808a08008c30494bc804808009ef06077c800c08013930076c4801c0803127052c5c801e080119b00360080de2d5cc4003c07f1c4000e05d1f0006a080035f04560c809c080041b022524803c81decc013e0a557004b0080007103135080201e6e50008e094c2c004ed03c98003e0802861019a9c801008006d9b8335c800e064ba00024080006d0dc058800608002bd0411448036459820004202bef40010081ab1300056480080341bc00660823687000460800a,
  0x13bbdc001a285850005a0801a8909f7c4801808286af0004548022cf8748002a24aa64000e0c13d8000c080101f007c60800c0994d8006c05a370003c0801d5d01ed48803c08279d7000c80805e1b7aac01260adc8800aa0861bc0034080067f00a3d48014080118d000e24802a285d40024408002a101f788813802ea28004a082cedf000484848418000115144648032d6fb6800280800bb731a118801a07b28c003608000710800139682b29001e08023bf0320d4802e0ce040002a080011901251c80081d0e0c001202a2c8009c080015108006ad01790100300800e7d0058a0802a027cec004c085b24000808109e70004fc80040b16b40044080959b0079f4800a031b0000da0b83b400b803198c00e608012bf0063d08030080092f2e937080be08338170000b4809e0954c80118037728002abc38ec001208000e3047b50801a,
  0x8003f12eaf2c803608e28000b80800af3870ab0800c080010d088f68c0260fa814087a0801ba701117880600def48000601d7cc002008017cb0020cc802a0809985004b88800a1153d4001a7c2a90000a200364002a080149916c608800808002f5007418804e0803fdd002534801e08025e100e540800680d06400460912fd50000188014046d00002e0803a5b001284805c0803979032af4801e080538f0069b08012080062300454c803614dc20000a0baec400a804e36c005a080326f0546d88096099098100000c81340800ed106fcac800c02e94c0012084d98300011880540818fb9000850883823dea0000e025de4000a08000290b65b080444aaf3800120b313400400fed3c00080800397080058f0085350028b3def4000201d120004c100d2800020801855058a848004080b1190001748024bfa50400e4080026b08005e7011dcd0084acfddc0030,
  0x80c8dd0008dc8036030330007445825800180803a27040dc8805408068e1002ff0804608002cf00669c80ba0800f290056d080c0214e90013a0802e5702dc64801008005c900df5c8032081208b00011880360ad054002e080011b015450804408003f50dcd08804208023f90078c4805e0286c8006010eee80038130948006c0946c0004c0805bf10002e880c206640c007c08b36dd000024800cc8ce5c00ba476ee002e808007275f2890827c0800eb9031998803201dca400184f357c0018080040f2b91ec804c331704001404b584000a4b15c000181956f0023a66c834006e08003ad08003d100fbc100400803f0b00bdc0806e347e6400125781400004080277f015138804208006a34492748098037abc001608072d90014b880da881114001208392c5000280809610006f70122148004264894003207a25800220802cef001434805c,
  0xbc17fc00121c03b800304b3f68000408006a18548808012a5bc340036045d5000060801a1107173c800e080219500a048806c082577d000070803c08044ab006f08800617545c001607044000140803f410269a8804e0dcf24000c08031d500df34808e1b6af80032080273500f01c80f00801a4d001b04820413468c0196022d1000e629537c02ac1a981c00c008029e900afb4818a0fd1b80014080bacb00133080040626e80038027758001020398800660800175075da48098044924001008678cb00003c8066080475d00bd90800c2534e8003687f57c001e1dd8d00038080e9e7000340802208003f128ba44814c5f4efc004e080063d837ad88022021d44002008013df049f94800641a758005808007e108b8d8801a0894ec5000094807c51a764006617e53005846681c800640222c000a2,
  0x99c72300000c825a16cfd800160460ec001a8d71c8000a087bac00421f8c0000446a34a80028080043f024d988002080a5fb00760480640f6d1400e0080a15300034c80b408029bf0025f482083d04ac01bc086010f000114803001da9c00b4080309100a80c808c0800209007864800a054ee800120e9ed4000c08001bb045d44800e094b2000180c3530007e080247d05f56c801022f6140032080071301b2b0800c56307800e20800e35002784835422d6ac00de080aefd00039080080224200012080380500075480060812b990004908012,
]

theorem S0 : RSFrame.seg 52999768000000 52999768998106 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004504510514544144555504155150555115555555514555555515114555155554555555555545555555555555515555551554555555555504155555554555555154555555155515155554555555555555555145544555555555545555555555155545555555554545555555555555555155515555155555515155555154555555555555555554555555455555555555515545555555545515545155555555515515554555555555555555555555555555155555555555555555555155555555155555545555555555555545555555555555555155555555555545555555555555555555555555555555515555555554555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999767991808 0x0 D0 7726 = true := by decide +kernel

theorem F : RSFrame.finOK 52999768000000 52999769000000 52999768998106 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004504510514544144555504155150555115555555514555555515114555155554555555555545555555555555515555551554555555555504155555554555555154555555155515155554555555555555555145544555555555545555555555155545555555554545555555555555555155515555155555515155555154555555555555555554555555455555555555515545555555545515545155555555515515554555555555555555555555555555155555555555555555555155555555155555545555555555555545555555555555555155555555555545555555555555555555555555555555515555555554555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999768 * 1000000 ≤ n → n < 52999769 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999768000000 52999767991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999768 <= b) (hhi : b < 52999769) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999768 52999769 RSData.cov b hb hlo hhi
