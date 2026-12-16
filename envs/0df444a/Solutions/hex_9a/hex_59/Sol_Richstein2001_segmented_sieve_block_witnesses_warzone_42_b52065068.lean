-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065068
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:30.677606+00:00
-- url     : https://prove2.me/submissions/6d240257-ae6e-4f0c-aef2-9999609197bf

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065068. Every even n in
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
  0x81d1c100127c80226c2e800014080134f001d9880463701ac003c2d699c027208036cd00725080d653a9fc015ca83f540002080c1ff002c1880520d614c001455febc0018d7b95400103cfdbc0026765aa0000613da64002e0fad2800380801b4f00d5e880660836a0f0001348042024b78000a04a4b400680484fc00520800be95a2cd085b2080c92f00426c810208037c9006b5880080380c80010080006b080050903a339003c08f3623000060801e0807af9001584800831f714003c0812d7300050c804803971c0012576f08009c2140f0000c0800ce301cfe8800a0813531001824802a08000bf0800371093f91006e9ad2f400640837bf100042c8024023d3c002a080004903c4b0800e0804643001474800671a728003c141310006c95c0f8000404df70003808020ab001280807e60b7d400ae08008cb00d8889598,
  0x824ead0000a880606acc9801e8038d08058c8e1460003c08001a505dee8801a05ee6400840819b7300116c801808020ff0090ac801c699d8c000821e774002a02ab6001de08000ad08004490283d50032bab30000a006a2c00012790614000c08076b50021fc802c8402a4000a0805f3b000fd88056139d54005e027f30000e08a8bf50000c48022080832d002bb08012080015d0196a480c8488924001c9b7d2c02822034600104d269c8005208167ad0013a48104080d34b000164817215b98800020811cf900122c8028417d7400ce0801aff01cc78803664daec00460f246000ba0806d25007fbc801803b6c400083d6e8c002e0800de7001170805c08000ef018538833408283870000f08036080f03500240c80180585b4003201cbd0002a080004903974c801c080a22900063c8038bc5e0401ea0800107080023b0142e1000e,
  0x192228003002c53802a80801003058d1880640c31e0005a19fdac002c08012730152bc80280516b4000602c358008c081bc850000a08046085d6f5000294800e080160903af88802208282e5000b94800627d9980072569f4c00849e62a400180803835054e7c803c080037100498c805608019a90dadb8803a0800551421c5c80b604d9680220080157d1f2288801a4a908400162557f80092080150b001e048082080074b07284080ceb3997403780809e0b00061c825808cad400f0c26f4400280803f7d0008dc80301e3bc40026080041900780880100801f0d0030d8804e5eed8c00123b8788001208bf60500006c803808008dd11a6dc804c18d1ac001e07d820001ed19fac00480830ce50000cc8080080058f00dcb4801211ed50007208001bb01de3c80061517000006228f2c0004080061701e15c80060800b9900e82080cc,
  0x81880b0009e480021bb4f80022080079d0032048068080204d001fc4805a08000e30800515015fa1004608000838f80bc81740aa9c403148b988c0208077afc0132080067f00ccf080ce097f0400160808ddf0003a88020082b951000518801c0802773000b108002daca04004e08039ef0394708046080033b1952dc801a0801bbf00409080180802a25082d0080060be07c003408005150035ac800e08042890020b080100801c190022b0803e080bfe10002fc804e01f4c80034080009d90987080023b056c00780800199333cac80f4710394009836c20c000c080085301bd24807608005c9003840800e56fdd4007608163f9000468817008019c700eb2880de0528ac036c0f183400f6080260b083908801e081186d000994800408003f10a9bcc8054080024b27b4cc80420e7b8800b604d224001ea6e8c00022967194005a21169800c612759c0024103f1400ae,
  0x340e00210080006d080010f0470410002080068503350c802404e194003c05852c0060040ebc00041ba8540054080bb2d00a74c80441448bc000c080079f0022048048c0feec0024083be870002448054073f7c0024113384001e1f362800120237f40040080268f007644800c1009bc00c21eebe8002810ac5800029487ac001cb1d704006e09d0c0008e08001390b877c802c10d66c004208134bf0016a8803a08032cb05d5f4803622a5f8001a080403f000584807e0802a8b00ab38801808026ad001318802a07afbc01b6081e04900029880e808001250800277044fe9007a08000f10379fc81cc09816c032621c3e00018cb95900066080062301ae84806c02c294008e0804b8500ebb080ae08046b100035480240800a81008484802c08f6b400340800d03049b2480c00803cf7001b0c8140247a9c000a08013192024888006,
  0x80ffc00a00800071080013d10820500320ce6a8016614424c008c0800cfb00b4a480663d4758028c0824439000360805008011c300d780804602b1f4002608053b9018f888012788d64000a711f300048080013705a5a0807a08001df01196c802a08093b5002c68808a78bd34003a080000d14feb0808a8ab58c00e6081bbd50001308034173658001803aab801d451111001c201e3b40236bb52000042084ce9d00007c806c1457b4002a0801369138b50806412cd6800320802bfd020c0c8012059f0001420803b7b001b8481b203fa78008e08002bd132aa4801e08000fb0173408020081b475001e80801028cc20000c0800aed00877880140236e0007c0800239015738800e04abcc000c082a0d3000154800c0800515007a8c803a166908008008000bf03a108800a4960a4003808044d700118c800a080008b08003c70215d101a408000357801f88594,
  0x399aec0038080136d05b8dc80283efc1c00f20800f67033748815c085838700007081ce0737e4003a090480002a080827b000b04801e080004709e610800c080955f0049c88020029b18000608181010000dc80400bdedc00360a362000020821e8900015480040802a2500221480ce102598002a10d8b4041a080095f03955081200922700154083ee0300007880180800139987e58801802ae28003e081c591000154802a0800e8f0043d880e40800295039e90802208013ff00417c800e4d7d7000d601f0ec00083d3a7400340800b8909d3d4803c081084003008006ad004ac4809806382c004c01a82c00383322ac0040080011b0c99cc827208017230b3af880760276e4015c0837d950001a4800c080076d002acc80a2080490d03c0d8805008000970385a88288027428019c0802ce300513080140801e13014978801033e0280008081a6ab0008188066,
  0x8002b300a50c8014020c44022e0800b1599fd9080223848c4001e08003fd2543d08036080066518594c8024081564700042c802495b884003208000d308000ef0343f100180800a49001f00804006a980002008001cd29644080346e23f800aa080d58b0006bc801608067ab000a988018095214d000018810808198f5001308803c08000b502a0608060072d20000c1215d8003e01c7240046099b400008080289f0059b080b2040884007a030b3800b208003a920e9d4c176080637f0009f8812c443a70001e0205dc05be0d2d28008a042c5c003a08001a508001cd0854110018081ccc700024080022cef9c00760809acf004e90801e080314b06f1d4800c0e7b4c002402e2fc0036080011b08002ab045a0900260800a2100703c801061ae1400020803653000cf880700800425008cb88002080553d0002ec80607e60bc000a080eb310001e080ae080064d00d8b4803608003970043c88036,
  0x8b83a50000808028080163302a1b08014081002b0000f8800c0801391001ab08058080a56d001d4080140828ccd0009b880b2080010710c05c80980821e2f00118480e80800dcd3767f4800808379400c0080074b0053a4849c0802a6502d84c81c8820d34003c0806e3300ec04802a080273703e550813e0800dc700bcac801408001af00f1f4800c0254e400060800329027e688034033ea0000c080653900091880067da174007e616a40006c907f980014080386f0004c0808408008cb266c3880d208030df0026e4802403ed64000408135f500018c8086080544101c9b880ae085bac00280802f4d050bd480c6080772d000f0081521fc9dc03180c8e4c019e08000c70f57b08018494fc0027008021e500fda0803a080110b000e4c800c72519c0012859530000cd82bf8003008004c175b1d8802a0d0cec0096083d7710001f88030159708000c09e6400060080042d0084008036,
  0x86fab100012c8012628920002a0b92bc002a08076c300b5f88062080582d0089e4805804191c00064344d800120801d21042e34806203a43000e8080019901830080480803941000ab0800606d52400020801d990342e0800a082e44d00006c80780800971759444802608000e9adec1080b243659c0096080006d078a808006b68d4c0030818cdc002a0800dfd285cc080120803413054054802079b584000607dff00018080153d02ae208036080b7ef00057480420809c11000d9080100801253036150807808000b3080045504f1a10050054880070c1254480008080015d181eb8800c08015430019c080780818f110001d0807208000d3697c6c80240800925028dbc8004100006182335c800e080098939b60080b20800059076d7c80180844d4013e0530d0009808007d30352408030080077328ff6080066d39dc00280e4a4400140802ecd00997c805e0800043040fe080082ac9700048,
  0x800f6b0082b080180985e0002c16fca8000668c8840010085e63300008480e680ff50001c177228000270d14400120813b490002508010080f5510001b0808c082889b00009880840800125017390800a159a8c0002092a38002a0800eed0c0d84800401b714004a04f4a8024c08002bd1535b08048059a4002f80807f1500081082c40800bfb003d6880680b0fb89000008801208c711d00002c8012080327506f77080180801039042e808012023e840010c6ac2c00602e06d4004208003ad00f168809004822800066a638c004490b1ec002e081779d000a08801e080006108000c521d075001a0b99d8008e70b72c010a08030b9054d28800a08041ab0076ec80200801b550a76d4802808028d90007448036115ab8000808004e1b8d2b8802a0801a35000cd4823446f86403304463740342084919b00005880a202563400780800923029cd48028,
  0x8011450016088062080143b01693c8088080630d007b6c80180801da701c224819e06b3e8005c64b0700036080a5cb003be4800a0800257006990802c08023ef01acf8802e0802dd300a47c800e2532400016067e3c001a08004c100afa0803a19c86c00d408038ff00071c816c080017b199c4481500b52fc01a4080001708005290d2ec50062083abdf0001c0801e08001330e7a6c8064080277700261c80503d452402b29dbd48015036f6f80028080287505fc2880080806cfd00069880640816cf300153080d2080034713c0d48014080bcb9000cac801603b118000851fc88001c0800313013a1080680808f9f0003e0800408071830007688038040aa8001208009a3039464807016bfb400620800a6f052d60802a01d6ec00540856f7b00002c8046080594b00040881e60802881000a74818ca50d5c00660813c1b001008824006aa580278019e88003650c80c00ba0800e9b0103d88004,
  0xeb158001808018770012d8802a073bcc005c02752c008a400f88002208000c1080034703b16d002c0801085001d5c80542f56240010046914000601d6b8003808067bd0004d8801607422c0122bbd5e8004e08272a7000064802879d6640002080298701fa38800a08001fd2568fc800c0acb9c002cd59ebc000a4d7960007a08002d735f94480a20378c801782f8ae80020080028d0aa7f8815c080035535504080ca08034bb000e4c80b417b70400621736000088080038f011250818e028c0401060800ae72ea6e880a8094feed000018830e080a105007e8c801845f464007016e14400260301000022086414d00009c802408058c700267c80a201d1f0005408038d701a898801a37841c001e785c080052080a74500045c80320c9e90001c080a423007e1880985413880030080044f02f738826221026401fe,
  0x1e403c00461631e8001205826c007a080033500494080360297a400242fd3440082669048001203308400060804c8d00ca688060087978f00004880120805f630002f4801205055000180800115080017f013da1003c080004f080042d0ef1a9001a082bae9000104801c11559c004208004ff0160c8801a70ed24003a08040f90006308144086df570001f880500800d1318efd8803c08000531b0c50837c1648f801b8080090700288884ae019c8c00380800d5500a39c80041a703c00300808aa3000ce4802608555250001d880480cf008002808000c508000f10394690020081032b002218806a47229c005a1819e000500801537000f4080040800d0305e2a8801a03b2e4000cb6a184003c193e94005845837c0014080114502df5c8018253a0c002a05f9a80010167e980026d4974400be02829001be08006cd00a8a4867c4d42f4005a,
  0x6005801380814a470005a881260802e25001e1c81806974e4022e08059e90009108034aacfb80008080422f012cc8804605b28400020891067000068800a080041b0679ec80060800ce5019128802a2e7afc00300838839000204800608b6080018ac5798000c0800b6f16b840801e08002d70a008c800c629fc400300801421001cd4806e080bcb700023085da0800c25029db4801405024c0024369224002e15c9300050080002f097130800409256f500001880a806760800c608016db04158c815c06789c013208003d70800977003ff100b03db350001e080157d01b274801c13173c00360800a63018630803c080501d004a28800232c3cc005865e0ec000c304dc400080803d0d01f10c80300809b51000e9c802808011ab06093c804a08013ff0867988058080035f13306880780deb880062218b1c00c60800a13002d9885ca08038c900454c82e208011ef217b108006,
  0x80003b0a9720804c7f5d68030e08084a900b3ec8136d9a1c000f8080416b0003b081860800abd00172c8054974da4000a08005ad002cb88012080063d5a102c802a06af5000060800b11007464803c08009fd12b424807a0800cf71920f8801c0800095080033508bc21001a0800ceb0070fc81fe01c870002801cce000140800067080009502b98900400800c953be33880420812e2f000444802c519ed4001001a184000e0809fc7000220805a08002c5118fe480e20800595151368842e0f71e400b281bc2800480803f4100286880120ac390f00000c81c8080000d080059f2c8a05001a051190000414f358004a05eec40046080175d096fd880441d45c0000a142b0c00140811ba9001b1c80be080022d018d08803c2da050006ea4261c005828d94c002a088c1170000f08078080002b08003a9053ac1002603872c0024025ce400d2c53e78025608021b500eb448026426a300084,
  0x8006b900907c803c08050ef02395480248e2ddc000682ed10002208025d90026f480541a699400a208000ad141000807e7dbe3c00181e18b4009008000f1010494800c08011f5001c5c824e370f00003a06f77400140811135000ae4801e080458f001688801e0a270c000c08011474f879c80700800cf7035f4c81e208006fd0486508046080a9df00036c80e4063f8400320232180076081f2af00056480542d135c0050099a240012090b60009420f6e8000e8f833400b804026c03ceb1871002560808867000fb48002166d2000160253a4001408015d72949dc8060101e04000a08002230431e8806e02a92c0016034230002a0808d01000ef480300b83a4005c01d644009c0c81f401ea081d0110009d8802a096624003e080013301f55880280a1e08002c27af00003410b828005c,
  0x800aed02d5dc800c08002932d0b4c8014080ef270009d48028214e9c004ec7d8c800489c040800140802b4b021af0801c08000470a1dd880440819b17000bb080360803d79043c848048080602f00289c800a080026908003290191a10018029fd0002c23636800582b2438000c307c500042080f7a50013448078080aaef003cfc803e15946001380801ee309377082440807aa10013c881d60800eed0563fc804808007cd00a6c480121e021800340801efd000720801202cdfc000c0801445000cfc804e081638b001278802a0e8d04004e080008b08001cf0a8e290012066ef400ea08012b90016e0801a080008b08000e504390500e807bc84018e080195b0139c0803008115070006a080040805a9d00049880662bf8b401a006e294003610ba600030080b76d003a00801c0842ea1000078800c20d810002610ea3c003a27b7f0002c92e8580034080428300105081ac0801945008a2882ee,
  0x8000f1036c60801e0804e3d0319a48038350494001e349b5800580804fbb0010c880249d1b80001a758cbc005a08e357f000028802a025b74002a080cd97003f50812627a0e4003c12760c00287d5df4001808000a3078cfc8146024ee000403a33200002080214f00182c805e01a0a000565e69ac001ebc3c3800220830d6100084c800607642800f60f731402a81ded2c0012080808f0026d8802412e000008a08024af00361c808e084a9e1000030810801bfc0014a05f10c0014705d9c001008c65090000848008253fe40070080048101c19480260b56897000008801008004ff0162a88006165da400140b1b8c006408009714a63dc800e0819963001a30805a0800125129e6c80c06a72dc000408011d12ec11c80da080042d01f580813606dc8c003813db54027c08150c1001b6485a60803551000aa08046,
  0x808eff001a3c802e080078d5f0f7080b00852603000370805a08001bb00dd2c80180b4ff4001001f11c001e0595b001381000025a659c080081b3b90001808016150b9a8080cc08019ed00b938804202589400060858dc9000028803002e1c800101225980006080e6ef0028148012080146b033df8804825e5b80366080156b01b2c481880800509080050b00576500a801fd24003c0801a89092234801e08382c90000c883060801795001894800a020658004a4bbe9c000614e1f80040080043f0053888014ac043000520d4f94000e0801ef704fdf0807c0801b6b00fb8880060800b7b0014c4805a03b7a8000e08008c3427894807e836540001c2506680042083bea30001ec803e080011908002dd01b78900361fcd5c005e0801b0500102080369d314c006c080817d000b7c808a081434b001f38817408000e50187e081fe0802e3308c51484680c59dc008c0812341004084802e,
  0x3421440260080b41300100c80120800359063f88804e0b585c004008ada8300006c803836f4e4002a99da68030003b9380004080134900bf108042b2e84c00020655180016080249b003fe48012081725b00115880081afc38004c0af0b0001a0800b156300ec8034080154301d49c8032033790000a080033d064eb4816e53ed400002080580d0007948022531228005637f244003c084aee1000154802808000ad08007370191f5004a2d9ef000100802777000a5082fc08044ad000658810c360cc000561c897400707fa3dc00ae0cce2801200807efb0002b88096ad612400140df0b4019001cdac001a0805d0b00247080240800653035b28806a05742c001e6fc22800d408018c7000970804234eb840046a15320000c3c08e8006e0801da500292c8022080368b0004c8846a0803bcb00515c803a08003d102fbe0801a,
  0x4974800060817cdd000be480660711100018080803f00058080302826e0003a1557fc004408063c100059c8010442eb40008c5171c008a080009708000c70281e1000a0806efb01889480c8108f74004eb093e000280da370001a02a214007c6f08dc02fa08012230eac90841430b47800685fa33800060800371080056500b0fd00420802231000d48804e08187f70005cc8004081036d000144801e35c8f8004207914c000e08005db002768810e0800751015e0c8006080f63500010080243fdf28000408c3cc500003080a4080011902b2b880126c8f2c00a80d4da4000408026d500318c801e080020b07a730808c080a69100c86881a24d315400481e1a1c0012062160006620b1340026027268006c0252d0002a0ca8dc002a28b3c80198080158f080d6880160934c1b00000c804e0801391343b90801804bba002b2,
  0x80aeb90002bc8034da193c00200a18340006080036d0b40a08084d2bc78001c0804a8f02ac60803e0327dc000608002ab01004880ac03b10000720800cf7001d7c808608003770111d0808208000ad08001190a0c2d0002da7fc800121f1f740084080686b004d6c866c02299c001ca4b02c005a0801639000a98807a0801f390865dc801808003cb009be4815006491c00786e054c001c0813240048032c340036b8521000180807835003300802a090a86100002480060800067080028d02562100aa08062dd00071c800a040a8800c8097d38001812d0e8009a04496401922601600008080064db080908034080032997fab8804e07f9d4000208001b702e4c88016080062b0027b480560511f0006408001bb008988808c03bd500046082bded00008481ce08009a9052d2883360727ec01560324f0001808002330313e0802a080031302790c8002,
  0x8021c10081e080dc03ec28002408bce0006215beac0028083c85100009c80380859921000094803608047dd007870800a41835c002a0cbb38008c5a9d30002208118e500018c801e080094300e8b080ea080075100de3c80a40a57cc018c083f95900038c807c45cabc00660806493022c38801403367000120cc2b4000602cfe000820800133658a1c8078084ea1f00036c80d2080078d0036188006a36b2400720800c1101b67880025928ec002a170440000c080080f00b30880045cf820007202b26c0006046fb0000e03a654007e2a105800fc08a36910000a081a81c6b300216080055d04fa7c83801f315400b2089433d0000c0808a080887b0003fc801e404d9000680802ea500b9e08088080001308001df0f825100020818c89000e148024428fbc00480542a400780311140036547a78001c0803c0101bae08026,
  0x80031311b5b4801209d2d800ae0803ec30024b48032b582480006080023b3fe8b480040b8974004208007f73002a0802a0800be1160e6c80020a0219f000008806a08004fd004524806e0286b8000a08066d10004ec8014080037109abdc807808012b30010f48064080016115615c80b6db8a880094080bcab008610844c08004eb01e2f8804808051b90026a880820800de5077ff480020801d3900362080540800ce30ae51880be6bada401a01a5dcc00600800d032cb7bc8048086ad0500004c804e088491700005080640800b4700b0b880320802ddf01d68c801605c92800600816d39000318809c08000e50492c0800e08005a7011af4802e0809397009318805008086750110c8807608016cf046a34805c5f5094002e080398b0713b8814cb332f0007021dfb0045ca2cdf800124c69d400020800c070232d0803c0846e800121831c40078080257300554c80de0803bf50008988012080145904fa0c8042,
  0x81c42d000638804e08002d70085fc80122291c80070080007f16e978808408001eb08391080660883c5f0000fc80ce0802e2500e85880160800aab22f1f48240080015b080027703099d00680293cc008e0e3cd0002c065dc80028080107300cac8805a0800287038c04803e08000b544261880ca0811db50005ac81fa08005510cbf908054c216f8007808e01bf000038805a08007d316e7f4804e01b698022001a9b8000e0806d0f0030dc802a22f17801620808945000c4c80a808552d30002b48034081a3cb0008f4801414dc940006039b98002208000df06ee4480ce0800e7100bc98802808015bb004e48802a080a03900033c8006bb5fd800488f4378000c52c17000f608000d330ad648074bd556c024408045ef000ef482ac0810f5b00240c80aa083a8d70000b8810828622800b2080325d053c648018080079f03156c80542d12e40002043288004001bca8001a06a4b40034,
  0x180f90011408028210017e8808c7339d0004608080bd00bf0481800823e99000fe4819803a3740080bf59dc00168992f8007408403a5000100822c082a90b0000a8830c0ccc3000507668b0004e02531c002e080132d01471880540800ce3001d70802608001010440d48070484b3c001a076d300028080052f041d60805a08101bf00456c803817d0c4009008044f90012a482c80801b4102ce5c80481c6ddc00063173d0002a083e44d00021c801407d17c0054783c7c004c08003b915c44480aa0816a2d0006e0803c086e0c90000288048080a10f001e98808a1c8a54000c0d6dfc002a080ac5b000ea880d2080b885000c5c83e81e8d9c00360802b27000cd8800e0221bc00488141a400060803a5b03b600803c088ef69000028802a2a7324006a3866a0002a46a3340014080a5e30087dc80120907fd700004080280215d0002c,
  0x8005fb0c792c803008895c700003c8008080173300118c804c023dcc00b00801885097b1c804e0807eeb002798808403a660000c29b1c80024054200002808095ad00141080566e65ac0060037b7c00302fa2e400164dfaa8008488e9f0004e0804c150167c480080803e23000544800a0800d0f09b9d080180801f910087c0804e080017b08002ef0250bd00a417f61400601cc99c00460800ae5028b90807201a4fc02600cc8fc05460804ea1019f608084080878f00c478803008001b77c88f8802e997764000c70c254000c0800b51077c1c80060800bfb011fa0801e0800335011514804226aae0000e0800c77228874801008047a5010ee48078087684000608288c10008e88078080072705ff2880260808a4f002284800a0800757028c38800c34170000f808000ef04b67080044f1b38004418b780004e156ebc00400801b6507bedc80207f9534000a,
  0x27ee10009408004b1006a388008080010f00f1b8803a08001990200048002074a40002808004691b5c10800201e7f400420802a55006778803c08015bb0144508006091184001805309c01500806791005824802e084437d00007880c00cfb88000658cbb4002c0801e3d00da6c80060800517004dd880060261a4001008017e101953c807208005150475c880081cd94801d21430f4044613b15801ce080026900ac0480c67c5190000a0808d710112a4807e094a40002c668698000c07405000180801d5d0017608016080010708005ab01190500360d12c8007e081744f00012c803c08002d708003a901e5dd004408078ad000344800a0800095019cc880140d6d90000a07730400020802e39000b68802208020c30022bc807e1521d80030022518010a08003fd07267c80280800edb019fbc804208002f5040bf081624f2b4c00a40809e5f0025b483cc1850740250,
  0xd38a8001808002a102aee880cc080006708002510a3291001a0800eb70127f480223802c800080801c45003278801c08fdbd90000308066080158f0828fc80d208000430f906080aa10003e5005104824c08115f90001c4816c08078d900705c8062080f653002dc881740810c0300205081868f7274003007c22c0004432f8400321ca0c8001e08010390351448078c9f1fc00ae080d1bd0001f0802a962c240040048474001208000b503bc28804208cf9a1000024801e09765c3000018800c0802f8300c6c0800209d3e4000c039bec00300804c79004684800a08043a50396f08012080016f1fa25c802c8e522c013608dfa8074c035b70001c08cd480030054ac80036087f5fb0000248050083c3b500028c801e49cf30008804b6c0007262e5b4001413cd44000c080058103185c80280800fa3070a64801808067190002dc80240801e0118921c8018080094f261b7c801a,
  0x85c8810001d880220800de7036bac8066080164f0010f8800801ef08008e04161c00540800c9500afbc807208000a7019bc08008080177700bd10801c04e8e800d20a929ff00000c8092080078b628210801003183000a40803fcd01ed888004c7ecc0002008008db001900800a0800eef5df78c800856bc1c002208061ff002e0880c89aa7f8014202feec01f41413ac002e080287506b9408020080002f0800503093e01000c054db800300807b4f004318806408001a395d5408044c6a4a8012408303a300027080c80976f450000208300081a9570000a080b2083a073000054802a03a09800121e57cc002a08003015cb11080260800757004dfc804c0990a7500000c804402d7cc00d869dcc401260fc66800060b879950000048070080257300ecf4806e08015f7025300812a0800dd300df8c8024080387100351c80060800805156288803e0bebaf300000480820812ed7000738804242da1c007e,
  0x821d850001688068489398006a08003550062ac8020080b903001424800a03126000380bdd100096080017f04b04482223c5a8001de08001fd062f7c80060802fe70012a8803e0800d8700f4c480b208009a9030b58805c08019310029e0803c62d068003408001bb0a82408026024644004e0527f8002e080da8d005e2c8006a720b000e402f8f8019a0807b71000214807c0811881000e7c802403c6840018080153d09d58480801e3764001e024ec80058080008908002dd025999001e0800de5006ccc8006081a7d700009080080800eb1004940801208008f503cb2c804638c070010808027e30ea480800e02569c01680802135018b8480d8087e8f300016481963dccc8007a7c2d54000c080206300632c8006084791d0000a080640800b8900f9d880bc080b951001460801008001510165c080328a2da4019e08000c701562082a40800841006b88801a61a4f4003402235c001a,
  0x7eb580008313cb8001608000d3080058f0265d5015c051b34002a027ab000321e6374012608006bb0598c0809a080020b96cb4c825a250e6800644da5d000120a600f900000c8068080909d00133c8088080b14d000d44801819596c001e0800577003f60803008064f900e4c0800e080cce500019c80182f30ec028e2689b80094080097722065081ac083eddf000088802a080335f00f3d4804608026270d79888084080082322aaf0803291b31400280801d1b00243c809602af90003e041bc400ae62b258005e0802e2d00c8ac805a0217380008089abc1000028821c08000651f72008030b6cea00046080010100e82c8066080c4f1000e88801e080023b080044900ae9d00ae087d59f00009080320c071a10000048004080c09b007be4805c080413502d80c800a08005270092b8804e044b8c0156d908f00084056c2801d401e780012012abc000fe0800e4b222f348076,
  0x80082900791080220800b8d002c1c801808289670009b4800c041fc400080800377a11ab4804e08000830b0158803608006df3eae5c81840802a5f00732c81f40881c1900002c802e92e5c0003cb46dc8002c04a9900034080001710c0c8801a08039b300b1bc800c54e11c001eb6ea80015c0f8f480082080008b08000b3055e25006c08015c5000d2c803205f00800520800133050c1c82640805e5700c48c8002080472900099880240804e8b00901080b808000b30800137015ba1005a080035512ecac82c606be6000280837fa300021080360802b3d029ebc800608002f900a6c88036080009508001b706d92d002c08001c900d90480481c187c0042063880010c0817945000798806639768c00622bd918004c08774cb0000c0801a08001f329c87c805a080006508001eb258fc9022e0805815006b8481b0889a14002a08006f109c818801c46bbd000320b11fc003c3841cc00300c2dd4000408263d7000084808a,
  0x934aad000020811a082763d00008c806408000d3011ae483540800abd1dc214819808139270006cc8078cd026c002c083df2500041c800603e0f8006c0828d1d0000e0802874a510002008024a1000b90801e070cc4002a08d01cb00004080300636a0004001a5200018063810001ec3141c007a0804b65000a00800c309f6801c00381a8014a123aa4000808000e3016bdc80361fc3d80088083dd590004c880381300b80004130890000226bd44001e0804f09020ad0803408022db0c6dc88014080061715fd0081242704c8001408031b1000dd0828e08000e5028354813211e97000460c3e940006091a28006e08025cf0066bc80780801f0d001504811206f648007808000610398b88036167ff4000201b8c8006c08e66230000108004690b280042056d0c022206588001a001e8c000f40e5bd80014,
  0x82c897000160800a0802597000b648020027524007608005e7027a208002080082900f9ec8070080011b2aef34806c085bb7300003c802c080013d00fca480220802d49004848808c080018d080069d012a91001008020b9047070801808005a70314a08066083cbed00003c80260b00a8003c14a89000662fed74012a080507100309081dc08010f1079aa8821a1c70ac007808062d500044480263e1638005e08a65400602e269c004e37b570000208002692d1a2c8028a4a02400200e6194004808554c002221d78801e204220c0072554ea0036c0802d650867b8802a0822e83000ae480700800f0b02ed7c80600800dcd058a3480180bbc140006080025700b748803c0801afb001c2080aa080e9830001cc801e08002cf062570823809ab60003608005c903201c801a695bc00006083685700007c802e080011508001330112390086033ac4001802168c0004528f84001a,
  0x8003df5170e8803a0a4d3c00240820a6500023480542ec4dc00fc080011b48d3d4807808004b102295c80445782c402407f36fc06ead6f1800004081e763000cd8804a08010a500205c80340800a67002244804a52e9e8000a080071f80924480180a87d3100000c801e08000b308001af0150a9003c08003d703117080060800dbd0018b4800e5f7368000608a9a5300002c801608000a71337108012084ee4d0000fc800e8be470003008001a50b077080040310080080080027700f6c8803c080b573007a5080100821c53000750801e022a0400ae0f8e9800080801223086e488022094a26500000c801e08001370198d8803619644c000c0800025277b6c805408111eb000aa480080c15dc006008088d30010648016080021d064500802a7d4f8400480803c5b024ccc808c080260500085480e402f8f401a208001b70351d8805a080006504167c84ce12766801b2092af970000448022080001d1b7e008050,
  0x8475550000f8820208106c90054fc824e0bbbb8008808008050c22c8805a0342fc000c0eb4c4002cbf55c400220800d850059a08042080642b000cb48074047b6c021c080065b0683e48084080758b0004f4804c1548b4001e08002f9006d20803208007cf01f2c480b8081b8750000fc800601a580000613dd0c004e08000bf02dc1880240800059bcad508006d17c240044080187d00d84c809441a0b400120811d6500033080387600400012080281b000a0c80120801475000b18805e080285b00eae4807408023ef01ea3c8082080028709f8d080024b6f4c0052080025701d298804409274170000208030049ac001c6231d4402ea0800959003020825647d9cc01a0395f9c004e1d6308001cd713600020066160002408007b500de68807008007c30026e8801e08000bf43a814800c08000c50460748032827c80001203c1cc003a08000e30186488020,
  0x5b506000020800d5500ced4801e0800943001ca080600801525009920801808021dd01b110802e05b5cc004402477c006402e884007a0800641022330805a1262a4005408036610005ec80cc086575900005c8016089cee70000f0800808001cd2b52608010080001708000c569a8010012081b0590000cc801408047b100731c800a2dd9e000601a7960005a538fec009008010c900de24815c0800aa9004f748138080017f00e18482f412939c030c0849840032029a80000408002f5233a78803055a2f800ea0800925001f8c80601120ec003e080402100ae08800c47cf500006080009d08002a502adb5001c08000a7018b7c80140800841002054802a1efaf0000c528d78002409659000fc08005934e4be8800c5b67c00012080b4f7001b1c807808001b1020c74806c08018b90042448106080007f0800151183fa9003e043024001e089bb5b000070803a0801b830012fc80440201bc010e,
  0x80038f080b9c80580801591140f34804a06a5e8000a0801ba7041f4c803e03f158002208016eb00933c8018128904001e080048b0886c8804e0800355014604801e081bb9f000870800c080011b08005290181f9004e131d0c01220800f31007dc8808e081156f001fec806c08000e508001a515a825010e0802b31010c9880d404c520012408004e10053888008039cc8008207b84c005a02415000d808009f70053a081c40ab748006c08d5295000080816c080006d2fc8688066a81cec0042080326f0029b880c2080b6590031dc8012080063d6568d0800a0800a21001c7480843d275c0032035ef0003008006c50d0a50800c0807dd5000428802203d44c005008076b5001514805201c4d0026a12e2a4006e9bb580003c040c780112080146f00543c806001dc64056408007c3002784800626a7b0007408000c72f09188048080275f008c9880248e8130003c04cee8007c,
  0x801f49000adc800408003df09bc04801e0800223851e088062080543700049480120801003004e70807c080002958fc6880560e26e400460800139011b20803c080026541818880ea0809ca30082a4807e08016cf00124880fc0800e3b0029a0807a1c4914007275e28801ae08011451a3d3c82be0803637005730802c8460f8001ccfbbe0000608118db002244800e0c27e8002a05f7ac002805ff04001ea740d80062082e4cb0001ac80b4178654011e1285b0012803d7e0003a1c51440146080266f07eda0808e08013f3095394800808006ad005d4c801018b5d4004e08096fd0009488050b5e0f80034080833500021081d00cda9000a00833e710001b0803801c12000880801e25005370802676f15c002a1454b0004608026d504833c807808fcd8100003c808c0218cc005a07aa08007808024d904620881f85df21802b809835870000288096,
  0x8d5d000fe0803cd1059df4803a08e9e000080800409129f1080c40b9178000e080125f00452c80060508a000100800c2f018240811a0295bc003810d954005e08519fd00006080b60cc9740064080057700402c803867343c011a08132410015088028080042d29674880480800a210025988044080016f04766080b208008bf0684848096080062b1a35b0804a0801e2f000efc81aa0293d80250080894d00028881289d13080036080268300235c804c0800281013d7c80b00800dab02674c801066f3b4001408009fd01906480940802669029b2c803e04896800180804d270067788010080021d267f78800c08000b510db80801e080267b00c7a4803c7e945c007a03e4c8001c024ba0001a9ddaac004c0ca35c0050a3608401960800617027498817602e8d401da0800fa10169e881ce1ff66c00e80800d3d0025a4801423dc74006a08033070033008002,
  0x8f80c900001880485712d800380828e19000578800a08003730087b480c0080276b0020dc802a08000ad08001df0a3f8100065ed81400ae0800a1f003be8843808106c70000d8803028db080066169fd40044082027f0000c4805808082f1004ca480142c2d9c004e080e1ad000980800a08008e11e63848048080023913787480960e10f0002008027d10023b0804e11137c0030b8138c003c05f91400e808040db055014803e08261e30003d081ea1d148c010e26c4c000120805213003ffc80149546740018a1644400240969fa30000148064c1b114001408002870087dc809414dc2400480800d871a1d8c802608041590107c8801e02ecdc0016080314b04c0e0805a08045af0003fc80f00800a57007e54802c5eb9ac009c082364d000104816c080067f0022bc828e0791e8002c08003a90cc5f0802a08017b9002c54810804b2cc000a08028df00763880660807bef00189c822e,
  0x80115f1bfea880cc08214e1000670812a080008926eecc81220804ed70005c88270080bd350001d8809c0800bb9090b0080fc11286801f008fab61000048807808057050002b8805008004631441b8806ada61e4004e069f48005a66d14c003208135af0030108042143d34001e0f0c50001005c070001a07c484009608003cb027b5080040de16800540808ba90019e0811a080158314e59c8008081070f004474804808001017ecaac802224244800368b8144002c8dd17404da08000430b3890826a210ac4011a0808015006cf88054080018d00d220807008007cd012c00806c08a4df100001880360807d750004448020080e5070003bc80640800f53072a44803602aa38001a08003f101918c8004061f2c000c0caa1c00180800be90029ac801a08f33a1000050801e0d901c001e236d8800522a7dac007e080003511c328805a094551700000c805414f0f4005a,
  0x80060d0124f0801c231d380078080015b038388801e7e084c004e028710000c08015c10a4cb8802a08142db00048c834a08035810004d0803a098a5400121da498003e0827840024382d84001608000df0aba6880b4161ac0001e080181d00641480300803d1b0015b48168080017502a504807408076f101346c801208262930000b880b208092ad005e74816a01b7f0004c0800dc9006228805c0803d4302b0c081120807633002964819a16a72800541f9e40003c04ac4800400815e39002bf88038080631700ba28800697f1a4021c080058f020e3481360800e4b008418809c065130016a0800c07004ef4804e6ed9800058080c173000930803609b488900000c822e08019c7042d38800e080033701a9fc801c31b714005a641d0000420c9b0400aa0f3f28000c1204d0002a45e554001608b170d0000908012172464008008030ef054cf48012,
  0x3c622001380800175165a1081cc0802c39003018803208016e500c67480460800071080015d0311b900060888ef7000024835cab50ec01e401d6040006d7c3d00032080b66f004abc800c2919a4000a080001f08000a712ad41000c0801b6b026088800808fd253000028803c06de20003c0800859ce21d881680807897002af8805e96bb5c0014080122b003244805a0800fef001fc0802208024dd0334d4807808000671ecc548014019fe40042080038b08003a900f0e1002e1ada74003601de68000e0804b3b000c5c80220803e05005c28802008004ff0076b8827c08003f502ff8081605deac0005c2abab800280802e37005478804a32516c01500801a3f0e318c81800802cb70acf3c80c009455c02940800b7b00382c800c0852ff7000164803a0800061080017536489100080801499070dc0802e08000c10255cc801e134ad8000608005fb038784805008188750000dc800a080002f080003b05e4e9000c38ca90003c771d680014,
  0x8000f1041550804848342000b034dcc000ea08001f70547dc8070080010d080021d018d1501b6055260000202ea24000a1c7ef8005608078770019b4801c082c3bf0006e4800c0810a2d0043bc8044024574002a0807957002b7080180809a7500160080060cf1fc008408002ab06d49c806a14a5e8009808013271efc08801c080e4c70006f0803ebbdc6c003a080050b02a240800208000ef4e2834c028080e1bf00111c827810981c0334080bc23001404800287e5300060252dd000120800af300d89480160803541084300804e0800755256cbc83c008003730226ec80603b00ac00aa0808023000310802808000fb8ddc80801edab98c00260d481800060804ea10036a480181231ac0016080efe90003308006080058f062124802a17a090000c050cb800240808ad7012390802a08d11bb0000248014080fc7900012480240825055000b748078025cfc000c0807a6900024480d2,
  0xcee21400dc03af14001e08017a5018b708006085d7f100003c80120800c73249600801e1abd7c009045237c004e0807f3100106880260800c110676b480222143980048080037100dc98801e0800be101e4bc800608019930023a08044155398004c177480004e08062db0081fc80140801f9703130c80dc2068bc006624d66800aa0b7ea25000004800a080016fc8d15083384162a00060080042700536080a86e3770003a08025e104a9ac800e06674000280936f27000030807e8f3d24005a2a33c000187f0dd000061e387c001ec6e5f800305c85a8019a18d00c0036b40448001e1e2324000a0800af3004a5880302ffb98001e02f09400320800503005ac8800a08004450aa76c808c0800727004a74803a0801949007c9880200494f8003408016250099308078125dc0010e0fe24404c413dffc0076,
  0x80009502f480801e0a73440010087c87f000054800c08052ff001734801e0447f0000e080041b38f714803a75b4c0006e0407bc009608032cb00b8e8812a13cf2c01880800ddb7471648012080384704f97080368230e40028392ff40096080a67300a09880320800c2f00842c807624490800660801f99000ad4802c0e3da403ee619c08010808011e716e2b880de0800529002b5c800e080069d076490804229593c0012208268002217ee840056567fb8004602d984000c080260508aa5c803208001190117b0808208081df0004ec8018080097700e2ec80e408000d301e54c80f883352400ae080010f022348813206c1c4000a3a6fb0008c02e83800340809469000450803e03b32c009c0803c290031c484c256aea8000608052a500e66c802e080011508001c91457d1001e08005a70df5fc801e02fc880026182804010e183d100006,
  0x800b5186a8908034146ef8030208353930002148018078cd4004c0801b3701fecc80189690cc0002081e26f00011880d03bb0f8001e68358c005a08010e70030a880500fef480028084cf730000a880380fc578000a0811a1d003a7480500cd4db100000480240800a39004f4c807608019fd00eeb080380206600046054f540038036074007c0269ac02940800b652241848126080109d080388801428e55000060c6ed4001e035608000a0800101030b7c80b408007d34df244801208005fb007e48800808463f30003e8801e060d4c001e084e33d0000a08046085d58f000294802a080037100b880803273c9ac007e0a21a0009c2e4d88004c08006cd008d90804e080037701a334808c080cfd100038c80a208043c7000488821a09e24f700000c814096951401ba25b1b0037a198b740028080188f00bd9c806608002f98757608048080033b0436b08008,
  0x8002ef2332f880020801319000e44806a0800409005a00847c08029d7000cb8805a0f6cec00420534b00024080483100a9d8801c01c3b0006006bd9000563150c4009408049ab00039c8098d913a4010c0802c6901e7ec803808002ab81e254800a0687f000240315d800e608012cd003bec801c74ebb40024080df010001148006080266902cd3080543e8b78007408007db002bc0802a598a0c01c0080729b00468c808c02b4e4018a080016101a4c0800e080815f00284c80100801c190306e48014080373f010ae4807808027950017a4804001faac004a0833f800281f41a80096080015101a94c82640a3ef4300000c829c08012790fc3bc800c262634007e080108701056880ac911f7000060d01f40038080035f038d14801808d430b00005c801608040a3011d788018080067f0042d880545edc4000740805da900026880540800b99008030806416afe8002c,
  0x98d29500000c8068080260f04907c800c03ffac001c01989c00de080004f08002a50a78c9000e0800e35001084802808ec8c0030080504502211c800c08074fb006d8c8042080004908003f5046b910062084b8170000a484fc080564b001e848060084a13d00003c8044051e5c00241a9e5400180595dc0138081155700076c8366082588b000938800a0800a7564242c800c09de3c00142d2a64000c01cb2c00100806d390007bc804a0802f27001078801c082c8b5000300805ace26d4006608000c73967808008072df000100801e6d042990803c0802159006a0880b0080251304d9d8803c0b2d0000d80800059080013302c15100185124a0005e0853e6d00027c8140b2561c0064119424002c48589c026e081610b0012d88024085f2000180805293001110803076c2900066081a22d000ffc800631c60800440800fd900341080649c87d8001e0800e3b1a71d4802a086d1bd00007880c0,
  0x8006857e3e8080241c8bc800420808bf70009748078080041b00ffdc801c59bc2c00a402546c0148078b7c0170083b60900025c802a0534800034080110b39b478800c2ca900004e9c65dc008a0803a1300d4d080320805b6700498481f8081f69700061c809603b6b0001012039000720849a870003b48026068c80005a0800551003344808802633400480e741400360816543000e40801a080130d00c10c80280802cb704bce480140800805006d24804809682c00300814b85001b44803a089910007a08ab740070080004308139c8084081713100144c80420808d850002d085728baee4001ca738ec00080800305220ed4804801d50c003a0f4ce0000edb2bac003a759150003c140fe800c808000b3025e98808a1afc84020a02caa0002a030524006a54616800663649140006080023b08002dd0073e10006,
  0x6359dc002c4e28f40006084aa8b000068802e62e4f4004e08562df0000308168080017f080044f009ae100d208001f72ee71480de08000ef011580802c08122c9000ff8805a028b64007805b444001006a2fc005c080603700a8948016080146f003a808080828f80001c08010030eafd882ca8517240270080068301b414828a081199b0037c0800a5611a4005608000950d9400807c08054e9024c78803608025d9012edc802608a8ba7000050806679c5bc004c08276530004bc80180d8eac008c144f14000c08009e30b074c80820801d1b0163988008ab04480046080345706671481329c1d880086081ed63000854801c3559bc0068080065501298c80120247300042081fd870001fc80ba1cd0080102193bdc000a199bc0005c088a71b000058800a08002ef01848c804e080025708004a900d15900560804adb01466c81900c79ec01f45025f400ca173e500008,
  0x9a82d300000c83ce6c71980150080782b0001e8803c34c2a00018562850001008001c908001f302235100e008000a7015f50800a5ccf9400205f0c540028045b94004a0800c91003f58804808001af028e88804008017cb148ed8803c05c6d0003c080143300dc688008a8e578019843e42801a401e91000363b083c003a080486b01b1b0800c08d768001e08058c70018fc8008b936bc0046080005308000df034681003c08091f30015a880120802cdb0109148018080061f00bd5480ba08001910369c0813e105354000c08003fd03cdd4801208000896ac1e8819208016af006b1c8062080038f004d60815008031c3037300803057a7e000c008003d1029120809008004630af60083fc01b6f801300803ad5015a0880120800043267a8c802001f28c001c01d8bc0026092140002a080176302b214801608035650008408042da64b40018ac8a5c00b60360a0000a,
  0x80003b12c4a0800a0822ce70012248042a24818000e32ce94002a0826d670000b88060080a3e10002f880300810a6f004a688004044a9000120800b6f02862c802c08010f1185684800a080080f13a3a08038080005308001511f0631019e3f7084005808072a300636c809c080038f0ec0dc800cabf6e400c80800599080063d00355d02d4695e2c002606017000100800b03007b90800e9dce640046083ff550002e88048080007fbe5f1881401e90280054026b900372d0b2cc00760855cc3000060803608027370cf624806e08001370ac2b88010080413f01018880de9eaf8400840818e83001104801a9b9680004c0688380008080371b04e238806a0802a830324cc800e456e68004e14a0dc000417fdb4003c08001851d64e4801843be04000e08000c10399808114080179f007fd880ac0800017080005940740101040479c800ca0802c17029cc480920801025004340804608004a308160c80f0,
  0x3719f80004080023902f40080120806521000924804408cedc0040a85cc4001e777d08004e0800ef902439c800e080ce0004602cc340006080022d1a470880b4080120d1121a080ea09ddfa700000c804412985c000c1d646400c605c2a00408274d3002f8155520009209aea210000148076080079d28647080b60803f3b0011bc80ac08006857d36f4802608059030044c08016080d0c1000dec801e172728000879cef800400800ddb00a9f8808008cee80052da46b40012080004367e6008024289ff8005c0806d6100050080180801bbf01dad0801001eff00026cc57c400de27cce8004e080529d00dbd48004030ec404a60801e6d00c3088340184cf8008c0457a000240819f51000b1880040801565001b90800e2c5eec002e08032ed0375d880da67b91c002e081b20f00031880ba083675700075c80ae080d6c3000798802c,
  0x6b9274006e080020908eb508028080066508007270025e1002a285c9c01040800241007d5c81480800115080021d028d950014081b57d00013c800a080d9b50019988014085550000a40242c00ba08ad32d000048808c080169313a050806a0800f95446d9c805408000717249ec829401f5e4020a8fa40800542838f000260802519022d8c81d80807ba100203480240a74cc000e0929300018cf0b8000420805a290002ec803c1bd844004e68867800165a714c000e08001c9009f20800613c2140006080a3d500b97880d20803e1101589c80820804513001c208032080b43d00b73480dc08006fd099f0c806829e13c001208023950573108088081e40000c080008908002b301a749000c0802605024390808a15f39c00ea08077e90006d8866c080026900bc10800c662cb800500800199032078802a0800a990a0ebc804e0800683002878809608096ef000794804e0f8da001261f42540006,
  0x80024b0436f080185d9200008e0611340050080031d04298c806408008ef04671c8012080203300079880420800067103e5480262f5a9800e408000d3080045d048bc1017a2d81dc0172080050b02aa9880e008000b303b04880d8019c88009c286840001c08001e702071880421aaad4002a083de290000f080120801345028374803808045d90009bc803a08010c90257e8803c08142b1002e50809881fe8001da942124000408027d10006848012080049d08005c9003a2100180814c6f000570801808004690768c080d405af280450241318000a01de74006010a43c00cc081980b000174801e0802e7f0308d0800e0802b3f008abc8006370778007e080028d00968c80580801e0b0eabf48042080016710a5f8800608a8bb10000b480a8080e7cd0020ac800c080077308cd84802a08001c90800313041071000206079400301926f400340bccc4001808007c900ffe48020544cdc0028083f2a1000474800c,
  0x96339f0000288388691a580234086fc650000608020080040700b7208004027a680050ab78e8005e080481d01659c801a370eb8001c08191710003f080200850beb0001108010080c22f004290803e5acf2c002e08028db022068803c1060e0004a080e8e50002a4800a053808001a103b94003608000e5010dc8801028f5d8007e08022b70d07c480382391dc0084276cec003c08003ad0096d480960d44a000ac12efb8008c206f5001de08002591bd944867402e994003c02ae44002e0857725000078801208020b90014048002080179b004d30807008b1d000020802d3b00d904800ac2bff80018080035b050628803c68b530004a08041e7004124803a0800a13006e28803208022870406dc805a08135c5000370803008088930002f0804008004ff0cd3b0801a030b5400a6101790007412c2f80016021684019a080125300549880fc,
  0x920a51000044804cb4d50c000e38ea60003008057070241c0801c16fa58002c0829113000bf0806008007ed7d27b080ca0801e2f001bb48026080043f06ce308154081b11f000168809608004fd03762c80bc0ebc24004808000e3080015b0180c500a2085d2030000708160080410b00057080c2161af400a001f35c003c01ba2c0084080033703843c800c08320e900039c8002080a1ad00589080582500e0003e73ce1c003cc99464001242c878002a0801e49001dcc8544080f4af00017480840802395000aec80420807e730001e08032080f38f00026c803402703c01ac113ec400d6080505300165080600b1030000208020fb03116c80580800025107cdc803e0800c77001ee0803c080fb3f000b9880c040f3b8002e39d01400c21c8c58001c1125f0000c06b35800262ff96c00060800be10760a0801008011d70318c080060800b1b04c5cc801208013070017d0805c,
  0x1c9bc4000ad37b80007e2773d400a408000e996668c8064083c7a500063c8030cebc740008080043fa249c4803621aec8002408067cd00059080780800751013be08052080082902cf4c803e51584000341b6558006208008410024dc80fa0c5be000b60802363003914836404f20c0074080c6230003448070082fd9d0003fc806c0ddf1c005cb8db84000408000c71e3a74803808024f7012cdc807008007e107b54c8032080100f3f945880963f047c01140800fa300e03c828e26f5580006031d8c00100493bc0090092db7900000c800208000c1a28ca88016080045d0df8e4802601d92000040803dcf04d65880381062880004080094926bc2080b401ba38001e0801bd90289d480422d976801b036c67801ec306b40003863259000d008008ef00bf70811a08012c1081b64804a064778004208023450e886480de0839ee70000f8802a,
  0x9baf07000018802a9334ec005c8af554001601a55000540800da30259c881e00800ffd0021d88072080358d023ae480500802a0103d514808802846400020806b75000af08004080013d5140f8800e0832c4011a082a3430000c88090275f98040c054060001202244c004a0801eef0008d880345d6480001a0f08d40012080f8dd0003c8809a08006a39fe3dc80aa0801a7d009860830a02772c001e080ca8d0020d0801e08000d3021b4c800209c96e1000010804208010af014644807e080033d00adb0803026099000420800d2d44a36480ac08143c9003ad480322e2250001808000b3461d408046080125f06114c8030085f1b900015c80a20803aa900081080ce08001611d64c480e805295c011a0cc09001be3c242c01066e10480272080a5c100061c8016080016f8d4938800e080037710efbc80880804b13017994805c05da2400a808d667900006480460803d030054d88002,
  0x888bfb00005080460802309020634803c0800aa900549c802a08bc0b3000018806008001755a99d88020080138b009038803a3d614c00182c4ec4001a4d8ea000280825357000090800c0800c2510e8e88002019acc0064080065b86a53480fc0803c3500063c82a60209280026080003b08814480dc4e4314001208228290000c08032080480b0004dc8016022830007a0800c91013534801c0d947c00d20800c9d19c9e080f8084a100006040cb4005e7615f8002c08003fd0558108084147f68011801def800140824b1d0003d0804608087710002ac803208070cf00020081020800f0d0014bc819808002c5018704835a86e2080054083fab700053080a00817ad30001b080260807c37010bbc80ac0803e7700f72c801e080045503ec70802a08131cb0001bc801e0800d8d019ec08062095bbdf00001c802e081e353000660805a07e294004a199918012a0801597098cc480322fa620001c,
  0x804b0b023ae8801e58aaec000c0804e0b000bcc801c080021d0cc414800c0800b15016c74803e0af037100000880100be0f8000c080037708006f1004291001e22815c0002097330006a080428301d19c80980279ac00e8081a07d0007ec849e57ace0035a61d124002002262400420802d490050788004080044508006d9004f210042080a3b7005c1c800e080015108002cf0496c1000a08242ef0003e4801414203c000608096fb0052a8804e08008ef523f9c807cbdf9e4009c080130d009294803898a3ec00649d04c4009208006a107ee508048081e5950016c0806c0808fb7003188805408000bf192c408006081925f0001f4805e08024f7003168803021643800980724280118080083f0044288012080092501209c80788b9dac009808175810006d480ee0d00680038878398003608a3c4001208012310039f8803014fe1800b4080ccd10001f08126081cd2d00023c852e080016703be58800c,
  0xd0b474004a1f067001660c321c001808025130038648042080019908008e1009151004e1e9aa4063c08002f5032394800e6550c0002208005170b9d6c80121025e8003e080698901542480163df29000122c0ff40074452bcc00400801c2b01812c80140ee6dc000c224554005423d244000c08002395cbe94801c2d596400140801bd900126480520803d2d032be0800c080064d002b0880c6082242d0000b4808c0f440c0030082450b0002b48046163d88002c080009503f560810c08003e523359880140800493c455e0802a0800623028eac80580800061486b4c81e2028c48047a080914f000fa480820c3ea00002080325d00097480a013644c008c399acc001e0800065112768812c08003d101b0d080340897799000108802a0803aa5004d348036080002fb7415880360800bdd0dd7548038069f5c001004e51c0042080755f00250880320198ac004e,
  0x801a05011060802ec2754c003208001510519e08048117b50005808004b1033f6080320803bf5002dec8090107e3401840c1df4003c0800295010824839c01c5cc014445c8940020a5cbd4001808007c90065bc80fa0800047080010f066fd9003c08024c5000840809208004b10dec4c8022032448003208008e10141bc80d20740f0003c0ab0c8004c080008b03264080bc080b1a9006e4880b8055c380006080064903c39c80184965b4001a0801d3903689880480800047056608801c8b15e00056034784009ca7f684008a08103a3001ef881bc080033702ca7082b002c01001e808001d3008180800c11573800040ce520002c08001750215c880062fdc2c0064080463d034374800608167690002588018082320700073880180879dad00004880500800b1b003a58800c8c5eb000dc080dd35000348801408002e30061d08022131e8c007888013401bc,
  0xa83adc00060a1c8f9000008802e0802d49014db480a4081adc10002fc80180c1a61f000004808408053ef002eac809c0334dc034c0806ee3000cb480cc088928500008480e609000800720a877c0060080c45500023c8252080008308004c702dd9101fc08003df004b7880262d38e40024080040f0086e4803a03c63000420366cc005449d7cc002008005a702ad84802eabce58000e066674003008010030b875c802e04e45000600800b5d0e037080426a154400a80868fbd000054805616e83002da094803d00002481be631000005808007c98367f080500d55b000820800cf12bcd7c8054080357d00833480600801a110d0ac48032080069d00272081320c73fc01bc18253c000403fb64000208070ab000bc880462a0cfc00a8080917b0006fc8002080358d02b768803a0800d2b02274c8012080087104998080362db4cc00360226080096691524000e,
  0x8a67ab0000648018078d9c001c0801843000e64808c08061c900c13c8058080010f0192e4802c081f14500041c80a808001a571846c80d2080251300f2c0806a080813b0002c480320482c800180af4f670000088016072da4007e0801051268950806e08153a700058c8018075e8c00760815b690006a880d4080085300e5308022080011508002ab01671d0036080303b0028e0801409dc1bb000008808e083a9870000cc803608069970083d0800c080007f080035b01cea900680800e3504b45880580ce268003c959820007a01dbf400b2031c9803540f6060006e235bec031c01e0b400501a5054003a09685800480806fcd001d88800208003ad014404815c04eebc000c2289ac000602c00800100830037000408804208001bb00a974808a0800281007f508020080094f35ae30801804202000100800347004740806c0800d1f043fc880b66e9a4c003a080059307057880362303040014,
  0xae233400260c2a98006c100008b6a6300803015d520008408045af045d588064080013900c3f08054428328001a080006b2cbb2c800a75d6e0000c0830efb000108806c080005911a9908002068a9400a2c6f7a8006c0807beb006cb080420809b350026cc802a047608002a2ca67c01380800dc90c80bc81bc13de1c02bc08003f518402c805ca424b4028c0925ec00020819d8f000470802408017e900abb880340dcbc000f20800a67001ebc802208011a7005b08806008000950265f8802420000056e3af080620809df1007ff48052027768004a01aaac001208001c917fa10802a05b88c00281098540132080655700034880de169104001e08016f929aff08002596fec001002871c0120080f1b700420c812e08043070057d080280803119001860808c08010c9108cb88040077c2803e6b0f5c4002a09329800780800a930772a8807e,
  0x985a4c029a09a80000f2b5750c001c145f740042080ba5f000a2083aa08010690c508c801c1e029400440804a5700fb9c802a8de43800d2080138700d2648096204658009008000e508000e9134c9900243576400022081fdd100042c8014080dea10005d4801c08252af000e04800c0800a9f00c1ec807ea1d858001208194810001d4801883d3fc00060800fad0274c8804a080163300a114801217a070015c02ac5800280758e800540795c00050333d60037202b1e4002408017d509f95c806408004a303267c8018a52bec006008000ef0266c480320792e8000a08004b121bde4802c08029f3047b54801c0335ac000232fb7000100559b000126b228400a2080654d000438805008012bf001b588052080148d0028ec835404ee7c023450f0c4002002119c00300801625000b2480040805209002d9c80600808ce30006b48024,
  0x4bfac001e08020b9027958800a08075a1000f8480b40219cc001a2850f8001203ddd4002e080564b02bba8806004e01800540bd39001100804bad00073083ac20e15800de08002953de414809e0804253002300808ec5291400a8055794004a08013d91a5a00803c08003a9045a5880300801a170d3af8801067f4b800602ac6180032072adc006a01b3f0002c08260ad0001a880cc08005a7020360804c0a4a78006c7bafb000f208003cb00e58481a808019ed00ad64803e080a0d900be00805e09fcc8d00000c80ec37c2c400e40ca52c036a081474100063081be080471700064c804c08150790005c4802c0800827a75ccc8040045324003c16a87400080805455000ab48018c18a1c000a08014a100604880120845857000054801408d393f00002c802e0804bcb0382b080240804115032088800e07b044002a0801f0d00ae38800c6faee00136,
  0xd09da400d80974e4b00001480ee3fe9e800180be5a80060091aac9000018800c30e6700170080016f0917f08466080157f003aa4804a08007db551cf08010618450004ebe722c0020080100f001b5c8042080077300b3b08004080007108003e50453d9400808007cf500978800a080004f12ce94806e08012fd0fe558800c02a01000465feb54008c023c8c009a0800d010d963880060800c950684248026080095915fa60800607f21400b80800e2f18d9bc802404107c002c63729402f808113570004d4803c0800d55004e9c8066080b381000e708026d74f1400882eb56400f20208f000b803072003c80800ef9114170801059ceb00054095c193000018808a080e22d00189c8044472394001608000430800065659a0100140920180012676ebc003c08068d1005af48006220b10002e0800f53001c5c800208011a7009e9081aa0800c41041c24801601ea500206,
  0x20b8d80044a8e320003c08fb07d000038801c2800005be5bd0800c080bd95002b08803e0809e8f0002a4804e08198af0023c080f008013270372e080d0080366d0012c080660801607012eac809e35f9a8005e0a63f7b00000c807808029d700699c800608008f9040380806c09bda801041fc9a0005405727800160800b230165fc809e1000013b2f810801c0800b9900acf8806c08000ad064680800601c2e4020608051e3000338807608015f7004254800c0805a77001b0c80320811117000100830008000fb025d00805e08005c9004aac800e0800eb905af9880600802dd300545880940bd3c0005c07dc3800d610bedc00a2029ce8002008001fd019be8802ead5c7400f6084e72b00021080c608001f71b56948006092268000c08001c901662080180800709750db080680800e9b03de2080d6080e93b0003e4805008004a92e37b48100058d4c003e0801cf903ecd88052861624007a5e2700001e,
  0x8024d900338882340353800010110e20001e0d23cc000c0ae2f400140237bc003c081032b0002bc800c08049df00061c8016080704f000a388006080022d01593c8054080419300b21480364c8bb8002c0c2d7001fe01d744021a245b8000620807f61001d2c8042084c5cb0004188004080c6a1002f7080ba921b4c002c083bbbd00005c80485915b400160904e9f00001880de08020b90869f4807408039af03212c802816eaa4003061ad2400180800dff0b694c80c0080619101ecb4802c0a9a8c00fc025f6c009004b0f4000a03e460001e0800dcd001a948072b484000188082f39900005080fa26d144008a0730980380425f980150080017b16cbc88102080cf07001dfc8034074ff400726830b8004414de50005208039bb00467480320344780004080084114af608006cc92ac0054082bd7d00018c8042,
  0x1aa480006082d72d00008480020800a7b0283e88016024f9c00480c030c00244716fc00540800233006ce48072117ca8005a33d97402660800d13158ac884300783d8003090e32800de18f0fc00ae250020000c08000e3100ba880080800c07047138806608024290c88fc80280859c690001a4803e1fcc6000761c55ac000e0802813000e9880240845c23000050803c08d056d00002880cc2a11c0004266097c00460d0c50004408690b3000058843e08034f100ab34804c0d1fc4000e538618001008005ad0aeee8801438e0f000660d167401ae0800071049a288132080030101bb1c800e080ff7f001f2880300803e650008988048811b08002823251800020814345000eb4800408009eb0f2b148020080733d00251c805e01c4400050080e323004660811e127a64004490f0dc00160ed030001275deb40212,
  0x808587001e0c800c88476c0044082a6fb0000c480185e7b34003a9414c000301d29e000420acb24001208017e901324880a2087d1400d808001cd0131dc83f60805fa1022a28827c061da0000e31db7c0024080035500878c804e08015c500f8e080169ddc1c00de0840477000468800674b074002c08035c300974c801618ca08002c06b1b0000c083338001208020510c787480240801bd100137c80423f0868001cb22510001a080261500722c80a80b30cc002454f41c036a0803cf700345081160893a39000104820a07f3300228080586d0104608010080025106c4808050080006d08001b102b2a10004080365906f318803672b7cc0002178dd800fc0800e1d12af30803008029e9008cf0806608009430215e4801e080033d00bf78807602736c0018036fb4001a0800a31008c78803a5b79f4000250e4c000280800107080011901df11000c,
  0x800a6f19b7ac802a0a34239000008807e08030df0034dc800408002a11ce7d4801aa500b00018083a25b0000e0808808007f7098b50803806c2e000c408000ef080013d13c429035c65fc200166080267b0cc0e481620803bff01fe90802002483001960223bc003e0bb8f800d80815ef9000158801808000fb13e848803a109794001e041c58002a0801a9300b73c8026093c25b00002880a008155b1002b98800c0803f7d000660800c01e10800e0080044f2dbf38803c080474b000350802a0834e4700024481081a76140058080017f049734802008048c051008001250d753c82fa1f94180034080001d434a00800608019db008cdc8078081683b000bf4803008018b90019d4806e08014452ca7e8803c08951cb000070803cc3b0a8002808f0883000018800c0827dab00069080660834cc000671e398000e0197b4000a080b5a300040880080800305007b98806408017f5016170804808002f911a000807e,
  0x800313025e6c80f60d072802de79d41c036408000470940a4819a1d77a000100800047052d408092080dfa3001e44802443bebc00220c8d90003254433c0006080006737b9a0803c05d2c8002a08fcb6300001c80c601dee8003a0800161024bf480360800397248ce8800c037350001a0801bd90328fc801c080027708003a102a8f50002080002b0e3c60802208032b70020ac80380800e21553fac804608001f3d5e3a0801808005d1008c108080080089f0baf508010080080f0049b0800e2f35e400340800d3d069ffc804e10a3d00062080230b0008fc80343002ac01160ebac801cc0801231003fc084a408046a90069a8821608024670009fc80203ec1d4002e0faf50000e05191c00ea09ff40002e08013f30010448012080043f02afc080200800053080008b15f801404e02ff240046080062f2ab2088006080018530111c8024276bac001a08003b9ad1d3080120b53dc0048,
  0x1a88c003e0807e9b00431081360bda2c00c80800b99015b14805456b30c01ea03151802cc2f6e000292080bc77000f0c804e080049300834080960801bf7004524800202c9500030080015d00df708018345980000408000ef03d3988050bef678002a2a49640018084ae010000bc802e06e89800148219500082081da670000b480026e81f8004c433ef0000e0800647004a14809c06c37400460800ae700363080180800b930137a0804e5bb7ec01ca5bf150019c085428f00007883a40800b5705ae90804e0800b510076ac801c08038e10017f480ea08002a51b4fc8807e0800dfd00ccb4802034e64400c009311c001c1a4bf400124b3f900002501af4009a080094d4fbcd8809c0801393083040802622d30c005a0800259008240800a0814ddd0003e4803c08058f1001134801a080038b08003df0092810022081301900060c8024080002f05c0348078,
  0x78895c008e0a3818017c02d50002c42d1498002e0800a630a514481bcbc7b1c001e08026830256f880020800ed50632cc809a031b90000808002c529a5208028083c259000630805a4febac003c1aeb24000c045abc005008005a7003af4803a08c598012e080543700095c819608101f5000870802c08625330000988112098e44000e179c78000c080483d03b5c0806c08092b9001618803408000c70786008008c66550031202bd84006a771df800f8144bd801d80426d8000e09574c000a021918000e01dc240034a579bc007208080f5000540803e0344cc00780800dd300f35c80340811539000864810408001f3099b0c80f6019fa800520801f910007bc80480819ba3000c848062035c00001c0800ffb0c4a5880de081192f00030c80480801d710039fc800808042b500463c803607db0000300800641193ea0800a,
  0x9cee530000088004aa160000980805eaf000730801e08006170caea4804608000bfb7202880440800d1300a180807e0800b5700172c8046066978002608019930143a4800a549fa800260800c110034e480a0080025f00738c804e080bf89000210803e0805d3100033480a8080319101657c8036173b4800b20804d6b003b4c803e0922d801a20800b650813e480f263efb001cc080038f4d7a9880d2080aed10001bc82f428596c005aa591f8001a18e0ec004e0800f6b0149988012080077383264c806c08137cf000e84802e2648700062b4888400100800a574d8b24803870f83400460ae5d000500994cad0000108022234da400022182e80054184b400030191ce00052080028d09c5c4818e1a7da00154080dc39000978802024eeb801300800a1f2454d8805c08004253cafa08018080157f0da4b08018026cc0000c0807b1d00e858804613563c0044,
  0x78d064002440ca9c002e050940001e080137b0318cc8032752320001204132c0006088aadb0001308016083e7610000b480842f7b04003002a7ec00b608002cf0242f080480802717002d2081785705d0000cc539e800600801381222d6880c8080059510a1c883483dcaf8029a080438b00128c8112082d871000360800e069df40076020058006253136400cc08383930000bc801c0801087008a0c803e082457b000aa8800a080c95f00276c800c0f24fc00140800c950021f48004bf7e34002a0800a3d3f05e88002086b8e500004c80340800dd3001fec80240806c9100021c8084181b6c002a0800bc300cd38801a2a934c01204cc4a40040167a6c0222080021d0c97b0831808003b300b9a08284031058000a08013ed033aec800827c1b4001c0709a4000e0494e0005803e430002637af1400a0080024107f224800e,
  0xc03f4300000480360a6e1330000088018056cd8003042add800280ebfc800aa12767c00a8080990d00064482a008003cb9c64f4810802d584007e081f64f000a2880520803a310101ac801e0801d7b009048802408008592243108002c9ed5c002a080ae9b001bc8800a0807663000bac804ea095d8005a08023630052bc809008007ed028374806c0802d710091bc8042103a5800d8088e9a300004882c4080460000606e2d4002008024d900d4e48018088b1d500012480720804577000e0080d80800119026d708018a703600052080bf4d00a26c80e4050a6c003e0804b0d0061a88022a16a3c038a08547610001e080080801c81041db08042081b49d0000ec80240803d1b050bcc80221119c0005056242000300800599130dc08060134f000052092874004a24593804960889a9d0000cc800c080010d10f37480c0080043fc027e4802a7bb6d0000e51793c0018,
  0x3a62a80032c19e5c00220241500068080302300fe0080840350c800400588a80050080055d002fc8808408003290244f080cc7d82e8000a06d23c001808851bd000024800208018c1198a7080584494c0002c2f53b8003c08003d79d6f3080587ea2c000c60804efb006da4802c0800265006ed480240254b400b80800a31024ef481f408026290005e4811e080075100750082b808ce50036c1033f8003e08000e308002a5017efd001c08003f50067d48030080107300feac802a08013bb2eee10801408005650057f8808e609a5c001208003f10192a8800e0884b3f0000a4801e021df000060801eef027fc4801c0c9c3c003815680c00100800fbb0534e4803e882940000c080078b002038802e0801675092694803c04b99c00260556e802d008008710737d88172167994000c0800043080042d115f4500661533600008040ab000663f9bec0048,
  0x359a0004e146ae402d215aa2000300806d5d000580803a086a75d00021c805c082830d000664804e080857b006a18802808007450034f8803c07cfb000484966e00042080357b00063c802a01e25800c60667d400560800dc9114d908018071260007203ef2c0016055e90001e6ca68c006ea04af8002ec6d11c01680811771000384831408034d3030254803c080cd1500137c843e080722f004db08004080017f014a48800215d66400160828a030000d8805a1a86a400560800a57d8efd88034088b30001802c280003008007f700fde0810a0b7d4c004008000f108004190185ad001e08015250067b08014c5fd58002a0197240006080bc450080488028080003b08001b118751900200800a6f006bd880103eb30803c608001f749bbf480621054d8001608309bf00015c80060800287472e30803208013ed000eec8040023ae400c608062d70141608354,
  0xe09dc007808012d101104c8168b122bc00b6083575300009881a208000a308004810265a500c0082058b000594801a08008691d254084f80800cbb0074f0806c0803a030031d8803008024a1000ba88010091518005a08077ef016e9c8014b3c204001c09375c0012080060708008db002941002c08010515600d880761902fc004e080032b03462080320e48cc00480804cf100783480480d9ba4001003896400481dec740092080235305018880540876c5b00002081a408001b104ec98824608008ad001a6c803c05caf40004090ce4000608081bb000d80803c08261eb000378809008000958c29c88048038ec80054081c0030000908036080281f000ccc80180595140030426fe400180671dc00121b77a000980882e4d0000708060080946d000730801c08088610017288006080b71300165c801e5b1370004a0802921000a6c80040800061080015d1af57540266e106800e408000c508000df065d410010,
  0x8058030026b8806046b8e8003c0d8300002608062fb0009d481720800e6b09fff082f4084addd0000d880500804723001148805202900400f20800223872fc0802e08005930c37ec8020096f50700001480040805c6f0014ac80560800f07041a5080fa086fb630001a480ea024a980008080ba7f001648801627534c0128bfeab4002201b2b8001821e4d800200e2d3800be7ac8bc003c0806aa300ce7c800e080c99d000368800608003f513b8d480121ec33800601b3008009009f535f000008800a08006a31327a480140808d410006d480d806d45400640814d310008f480d86deb4c040a09b710001202efac0156065b000090223de000240800955207868800a08105bb0001148036049158000c08f700000827ab70002e0805f9500d1ac800eb7a828003c031a0000640914b8003cb283c000180c0c900096,
  0x83ac0008c6f909800340f1ec0009c0802e37077f88808c08016f702acb080ea537acc0586080059f3eb470815810a660000a08000a708002ab02bddd001208151db000ca88054081439f00018080862d43040028933804000208c320001e08005030af2bc802893d1f400080800c6108ffb48078069b44000a18cd80005c65835800f4dbed6000da03344c000a0362e8003008016eb0314e8802602b57c00a60801c99056760810a080064701384481fc1a8a1c000c080177b02349c8170d84f0c048064a9ec001c0800335007b9c802008002a5080031d01651d0012137780000615347c002e08038d5002418802c0800bb90055408004121ae8003608016b5004104804e080570701c8908020080727f010c10802e080015116796480ec916f9c001c0802f6f00309c800608001b701e5b8803c0800fbb01ae80805603407c0118323acc0036,
  0x8014b700ce20806a080017f08002650434c5002608000efa171c0802a3bab6c000616ca6000664d63440006081ef3d000718800c085985500023081ea12bb8c01e0080063d0e85e4827e08012310db1608160080002f08000a31667a10050081880000a27a1dc01200803f3d02ceec80020800a9f503cc8806c1c745000ac080088300d4588002309ab40042080195b00865080180a6b40001008155f500012080660801ab9052404807a033aa0002e05ba940038080650b000484800a0800511433f808044080028708002cf006ae900160800fd904fe3c8380057db4012c07867c0160080230300987c80060800679008748808608017bf00d24c800c0d8d04024c106504004608022e102eb608048384f900036231bf4001e08008bf55c75880de3ad07c000806326c002442e14400283079a4002c02924c002a080135d00dd688016095cd7500000c801408001073943648082,
  0x90608003605234c000a0808ec70005e880200807633003ce880720806ebd00f724802a08001e7080023b01496100b40807c670009888052680184000c0801d5300de24803639951001c20b1f24013a02e2c8006a080156b001c8c80f204a92001f20800053040c3480700801d7b000a14805c05e1d4004e08000e50707388052082957f0000e48048030dec00500e4934025658f3f8001408018b90139a0803a15ec94002a4d2b18000208270c1000c3480a816c12c00880802159007cd480360806f850004f88008080282108018880a00803e81000438803c5ad9800294080033500778880181ad0a80068ac2508006a087915700002480ba080446f000c30807208042550042e4844a9f4e780006bbe534006e08002a1304610801808003fb042380808408041f3001078802403dbd0000408020650015a8802c04825000400800f170049b080120800de708e6d48026,
  0xbb77c0001e01aa3c000e0800265843998800408008696c29a080300801c8d01fe0080961f7214006808001850250348010c56b740044080357700f544801608000ad02f0d080120802b3f0024e480b6080069d65c7a086c00878a9d000020805e080139d26a24c80020800107065aa0801c19fdb8005608836f50000a48028080028708003b302b89d005a0800b578308c8801a04c0ac002208008330321008018089413f0000308008080001d42d24080b808001e7536fd080720ff1d4002408335e3000624802411be6c000c081574f0003cc8128047764002eb23ae8002c21e3c000cc0f753800e808001df10621880060b39ac000c080626500093c8002028930005a0801a4d05839c809a0819061000108801a042bcc058c4abc8c001a080f5cf000e388082084f54300030c80861ca25800fa01b63c015eb5523800043bf700000602ce8c00060800f6b021a988008,
  0x1fb424006c080758b0005148022080075501bd08802c56b0a0005a3ca02400340801a5100111c80fe158f0800781f96a8018c25af8000660800b2902d1b481200429dc01980d56dc000a1eea3000144bf2d8007c0800f0d00c270806008003010f9f30811001ab3000f408016ed01acb8813a080136900113c80e807937400122b49a0001a04d054004c0a0974002a08217210011408024080013701d928800c08018f5003a20803602b43400b0080276b00312480940800be122cd7c81a608082430004608028bf8bf0003e18908c001e08013d5000b78801c084b9250001e080c201fdd402a60676f0018c080179507cf2880064b1fb4001c72f50400843a881c003064a37c002a762c480056080060dd5be8480de08017ff005ad08046cf1efc004e0b6aa80030080179f0028f8800c2b51b00018,
  0x164e8800a2080840500ecbc801e08415e5000038800a0800df3004e9c801897db2c00360802ecd026508801e01d34c0156141420055e0800463276a2c800201fd600012b3ab2c00240928cbf00001c807202e6100048c33200005a4e79c4001608056d5012c6080aa17af94003c0812761000cc480c4019ee4018041aa740002080ce7b007568806a08001f70bb1348012084a645000090800e1c5f94002a03c9e000180800101080016717f3b100040800287095868804808009850063788044058e700024142bb8002208079af002cac8002019b8000180805a2f00bf308042080f79f00281c804e0800dfd001af08030063b500022098a0c00c82c4fa4024a08001b104ed6881da0544a402060800737003c0880640896a0001e08406390001bc8014080e7c50004f4803a0807e670016f88036080a1fb006a5c800e080016f0ca780802a5f50dc000c,
  0x129250002e5ba8a400d82804c4001e1eddb8001e080017505391c80b40800c831fd574800208000e90459e08198081a16d002170829e04d9f4002632f5b80022624d5c00020979600028080c8d5003450801208005d503d1c480600800f6b0f4ee4801a192c58007243dfbc0022c489f000480808e79001200815008016cf0a3f2081e00800551360420804e43d784019a02b4900060035d1000242f0558000c08012b907523080280805c5102082080500807d3b00724083700800ce5648d2080060606fc00ba080073701f62080500801b550584c08028083010009e08015290175648034021e64001a080037195ae9880360584ec001899bd5c00de0806d390015408036049754009c7eb6d4008e0801087005880809808009230064d080c4080df85001ab8800c041bb000e40838155000078800c0803445000990800618f51c0086,
  0x60f81c002011a18400a00801cb702e98c80a82cfba4003c04320c001e1d06e8002c0806aa30193008012233f0c000a0818a4300205880321a21ec00360807d3300348880367032f402dc08404ff0002bc802a49d78006a20805449003e44800a0c5e68000c0800a1f00c6f080143488c8005208000e501a2a480240b151c002693f070004208d896500004c806a08006791b0cd88008080096b045a7880100800e092e7268804e07d28c0050080637700028c8016bc1cc0001e0802149017ed48012080abf5000de08164923728001808009710143688010080db43000498804891138800320803a5b001fcc800a08249a1000b408020080023b006b00800a081acdd001c7480060803b9b05fca0800c5f42b8005a028adc001208001e7091590803c080083f0725288038080191507e1e8818408000e304e60082303eb12000e4229138009608007c38a5f0c804e,
  0x8004cd00cf98801e3988f4003a080982f0056b880081b2d68004608111ad0002c48588080005908000c1aafb8d001a08032cb0015b88064080031d05f28080026b0f5c003a066738005004f3a8000a080274d05d5ac8018246eac01aa0433500002080010100f40481860800115058dc0803c087d219000098800c080017f032ab0801008007c90033908026084e353000094802e0827fc50000d880329a72dc003c06a58c0012080022d00e0f8803008076690005c8802a07379c00580800d03005d84802608004699228588040080102b1d29f8800808033cb02159881800802e9d001268801c08003fb008310804e04d2ec002a080899b0006008002064afc00180ba4a5f000004804020fd6c00140807ba10006ec855c1da00c0248080607901768c8100086f7af0000e480420839ef5000078802001a548002e080009d080027709f7d5003e0616c00036080138b01d314800a080121f3450c0800608045f50007bc806c,
  0x1ebb80014080a32b001360802826ee90003208045bb02addc804615b76000360808dd300321c8074080cf190003ac80960800d0f007120800a087888f00003c802a08025d90014888008080006b08001d30f10190066081b4e70001b485821514d8004e08055ed00f014803a04f548001ea29e1c001a031828009c1626a000643c0f78008498bb30000c080136d02be788012254c1c006008005650cc06c802cb1967c001202ea6800280801b6b0043f880a4030e0000b4080e7d70015f880820800d2d00116480d804f1dc01260803121004e7880ec08003cb01b1c08108080fd67000f70804656fa0c015e0814687000db880c608044db0042ac812c0815ba100020c806c08038e102446480ca0800bb7490c088038ad6ac8001008000c702e6388012bf11bc008a08072e3000c30804408011a70341a8805a0801391000db480341a582401080800419162edc8030080243d06bed48032,
  0x209d4000608afa11000028806c083bfb30001d080664c250c00340803b5903d35c801a08000c50a2ae88004080078d00daa0800603e304007a08047e10168a0802a07c4cc004c08003d1025df4806e66e5780004080056500309080440fc878001e080044f00e524801e0890ef300005080520801b7f001c8c800608009fd0043e080ba1ae8b40054080063d130a64801e08002e700dde88090c06ee801ac0826eab00019080a008006bb02e1d0801808097eb001e6080b0080552b002080839ad7973c02f00801aab01a4c4800a081c7d1000468801e088634b00006c8038282184001c0803feb00081c802c08003a900d724800608007130cd030802210365c012e1ccf10005e08079c01dc023edc002408003b30b0fa48076acc3c800aa08004eb0c3a1c806a080047f1e29a08068080aa830002508034119fb800660810843003aa4804425b9940036637aa80114080008308005b304268100dc,
  0x826cc003a0800053080006b031969010876096801be036dc4009c08030a90007f4805a08b38cf00002080a0080e1bf0068a080740805db9002878823a1a901400b215b6a00006891b1c001403440c00880a3584006601d2b0002408000c112a21880240800259c6a50080080dc250000a0800823002b1480da080228702505882da0800b0304c7ac80984fa3ec002a02d650020e080002f485544801254fed0007408011ab003518800a94b8c400260800d8501d1e8805208001070132fc800809180a300002c806008095570016fc80422668f0010008000978d5a9081260315e40038bd61cc00d0082b7f9000054802c0808735008e54803a08002cf08005c900769900480315a800500802033001a48815a0805fa1001f1480cc0c890400b60808e91006e2080048c4dc8052e08019c702dbdc80080801eef00388c8012b678a8009a131e140030080046900fc248020,
  0x40423c005828f73400724f491000262096bc006459db34058455622c000608047a5000338801e0809ce300467c80400803bb70027b4801407c03400060b571d5000008800666ff14003a4bb59800a8199c6800180801d350823c88008a2dda80012080014b025f94801e01d49800be081785100029482b4186a9c00105412840048075a4400260807ce50008c8802e02535c005a080314502fbc880080688b8015a60ee14003c5c5794001a51b67800ae08c5c6b000044800a23b09800146a59d00004080034706ae18801a08021f5005f0c825208001c100e7b0827c080363700045880c40808f650007b080240307c8008c08004e100965080fc7da17800c4080089b00f6f0807a0800bfb00184c80340815ae1002f4c80020800161017d10804cb88dc800320802d07000fdc803407910400780f978c0008,
  0x801b7300229882b808069f7000348821056d5b8046e081c48900185480020800fd30022b880b408ea091000010800a0829e15000504800e080130d0181c0804034d94000021b11b4002808055c900dadc8014aab88c003c0800d554f528c800a08ccadb00001880625eaad400a25976b0000ac52eb4001408003b900b51c802e0808acd0017e88030085d88000208005cf019654801e0800463025828807008005d500442880f801ecf8001c08652330001b08194b45c7804bc0807039000a70805eafce9c00b6310b280022080dcf900126c802401b60c000c60da340102078f0000500645a00064080013da39a588044080085f012830802a080cc910054c4801e0800a7f0476808072080162500469c8010081082f000d5c814c0809e3b0039d4803a0807a9f0004b0801803c0c000120807d770001d4800215c4d800542333b000280ea5a000188d50700026,
  0x8a2fa4026e080016701afb881400811173000b18820208002813c5844806015b3dc000e5e71980012080011b04846c800a0800bb9109800804857b550001a080116f0012d48016080106900fbd080240812d910001088014a3cee00022082354f000c5480aa0d40c8000c906130001c065c5800ba08000531ec894800c0e211c01a61997200226062bd4001a0417a0000c0804229004fd880b20b913c00320807897006f8080605a95c0004ed0c7fc04b644714800241bdc1000220381fc001a080008b08000c10281d900f4086a5bf0000308048c04680006e0cf1ac001e080142100269880a00de55800180374280006043a1c00480800b5d4143cc801e08011ab000f60804e0acecc0018083b5b100008480448d226c009c160784005a095d75d000020800418e058001208013930254f4802aa59ae0000c,
  0x55ec4000c08001cf163cdc813208d4a29000040801e0afc24001808aef59000034801c03ef94000e080016f1640008012082dbe700040c801c08008a5672c6c801408059ff0003ac80820807e9d007698802c03c6a0004c08093b3010248800e1491f4005e0802a5f0178b080386b0ec0001c08001df00fdf8801a0a7d4c004017db3400440300ac0144080e53f000ff48432080011b04f1e0841407b008002a0aa31400543e2f1c00100805dad000354800808436df000464800a0956b09000018801e0802b4b026c4c80443cac940094228fb4001e06933000480800f2901be4080141d7dd8000a08215c9000564806c76b75c002a0800251018a3880785d0d68000c0aeb100042422784002008329170000648052769b78004814c118003008001cf9ae948807a0800acf152f1480065718b800942f3e500158021be002d6,
  0x803775001630807808024f705f000804808006cd007070804208000bf0562dc8040080035919605c81280801ec10321c482fe0c59a0000807cf70001c0eb0c80002082634d000e4480120ac2b000640818d1f000258806e1bf9a400400876b3b00002480140800d030d796c807e080016f011be8801233118c00180806ef9004324807008003a904f284802c657bd40016214350001e1eb43c000e9b05d8000a03b2bc0068228674008202cbb0003c05b7880138080006d10579885ca0a7489d00000c80025c92f002ec080285b014718807e0801e8f0379bc80189e8614000c0800a13026d24805003137c00060811f7d002a588018330a78001c080c7d50008408044235c58001c73b30000500800871001fa0802406f2a80012080254f003274806a1b79e0002c01f528003a2ec14c000c0802f05008244803808000b508000e510b04d0048,
  0x53cd400ea0610480166034b0c005008004e1023dac800c131144001687ba48006c08013df0062d0801a02db9c027a080018d0c76388366084c06f0000cc80060801efd0283b0802c08000f10c9a5880640801dd7034290807ac75c6400548dd814000c0801c2d0146cc80400805cc90188f4801e080024b04c020801a080122b01645480700ded5c005a0800595002a4881ceafb69c001e3d9ec0000e1d3b9c002a0c7c90004008013ed0018908014080248508e77881c60318b4000e080001327f08080306b01200004080a22300c4388062bb3094006c0c5c2400e43842d400ca0e0a6002c40800ae70845b8810e083bb99000684802c0800bcf14ff8480060723b8004c08465f10001808030080a3c70044a0809e7cdd64003a2f31f00138080421f0096008020080147500184081060f21e402709becbc008c0813dcf0006ac8066,
  0x800de500594082a6080188f001b6c801808064f1022a64801815f624000c9d6854000e083c5210002e0804e0818f9d00020c800c130594000a22ddd800080b66180012080d4b1000334801204ea40000c082590f0000c88030080add5000718800a0800c830012b480200515a40096080100f200378803a3cd11c008c0795dc0034080009d0d3c5c801409a08f900001480480807589009b8480120800869002198810c0802fa502d7e080740800641007598800a5f1f9c00620800d13002a20801c080010d080017b018859009e0804f19000ed480c005d67401de0800e35174570857e434b64002e080051b017e088008080775d0008d8804008426a700010880301c38d800180804e190026b8800e047bac001e0801eef0072e08036080142f0028cc807608012b5002238803c080021d1d6eb0803e28cc64006a08000290800071363001002c0801583000e78801c412cb00068080864d00562080b8080074b0032708032,
  0x80bb9d0001b480a6084661b00007882f61fdddc0216184e20020a0345c4012c02e6f400760807e6b000a38801e080003d04b504804261d1d80020081c9330000c88064074040003c0803d75045fd8806ca9a430001a0cac54000604baf0000408002930122b8803c08001670189f0800608013bb00308480143f16b4037e08002a16db40083c6082a2f30002bc8058081b343000a5c80861eb39800ee03c56400300a6e36f00000c80421f0d28001208002a5010704805a0b886000324ba39c00160378f00012097b6f900000c80122889a8002610e13c00484571bc001c61fc44001e08003a900c948800c080107b07c560800e05d9c400540823e210000f4800c092324001608002dd00763880080801b651d12a880700801091009468802a19d5a4000e74544800b8071508001a080374f06c6ac802808070c300ca2c8522,
  0x80f8210006788060527f88000804cdf8004608005c90174fc800c0fd50c003c08000ad08000c10536c5005c0952e1b00001c80882913fc016408041110007cc80120800a9300c57880120dab4c002a08011c502f180801c08001eb080026501501900180802c93004ae8803802c12800280805c870084a88032080018d164b1c80be0800a213f4f0880441c35b00006087ed6300002c80a03db48c00d208000e34b6f00848c08006f767582881fe0e472c00b0080314b000e2c800a0800fef1210988050676e08001008044d700d098806208014a1001154804802ecac009001fb340030080136d0b16c4805a080c547006650800a0802afb043e0c801456b3fc001006cdec014695b778002e08004eb0101948018080341306ae6c802404428c00081fc144003c036f1c000c0820ed90003d48064083c9610000b480200804e9500563c801608007eb0971a0801a082fd2b00049c803a0276a8001a,
  0x420dc00040198cc000c0c519c007e16ac8800a821dc68000c01d79000022131040030405ca4002a108b08004c080009d1a616080020807183003dcc800c080043f00ade480122c2ae000180806c5500c3d080cc1c41b8007008ac26700007880260811dad000464801001f014001e08076030058b0800808000b303c440805a082595d0005d4803008006852957d4807212c778040c03417001ca10eca400400805293001bcc807e1142a001f402a6c8000c085decf0000a0809a09876a900000c804a0804de10251a880460de81c0098046fdc0064088eb40012aa27d00020059c9000220807591002934801a080028d91c37880720809a8b0002cc802404379c0022387708008c08012b5191470803c10000e9022748832408004070e7710833a1791b40012080128f04ed38802a0c85ec00860409a80010,
  0x800053037a8881920d4bd4001408004b12cbec4801208283e700032880240800d8b1af830801802f3e00018080024b080078d0096d100160800bf52288ac80140800dc7004aa48024080068300422c803455e51c007808063b3021f6c8062080010708002510656f90052019af40044750f1c00d6080101f076860815e08897a9000044831eaa7ce800a20800b3f03335c80ae0816bd3002638801e080364d001424805ada37f8008e080abd300819c801805bc1400781e5304000e0ba640005a080793f00cbcc80723ff2d8004e0801247004e5c80580801517007344803207c5b800161ce774006e0800fb30049708034080036d0260b880123fcbf4001e0800e5701e9d88012127824004a0d13b000dc244a58021e2cd784001c08006fd84c71480480805a3b00044480542e410c00660803e3300474083b430d6380138083754d00025880500800aa900abb8805e08000fb238e54802c,
  0x8001758488c880384f70f8004c0803ebf01dc4080440800e27664088801e080cdf70027a48018080eb3f001b7c800a048438005a044fc400020802e930a1080803c080faab000f088010340878000c0e20500042081ec910001148014080b3c500019c805a051490005a11c53400ae43e9e0012408003fd56c0288074080071301a81080940808f830002b882a218a7440210081d0f90006f481a40c556c011a080486b0005988094080011b080029305af01002a43a91c00300800167080052700acbd001e394b3000120803a3101410c807e080035b05c37080ce080479901a7d480660800161024268803408001cd7e56a0804a073844001e088a0b50000b0804008017b901a01080300354300050080e6810039d08034310d28005c082598d000c708018117080000c08013c3002cd880700394c800d80800511006f7880180800dbd016f9880200475d8012c0800829470650811e0804c99022a4c8486,
  0x800841001f508014080025100d808800a08012bf00315c80323aee500046aee8ec000e08008ef5a3148804608c767b00005480141f26d4004608c6e95000018803008001af17c208800c0401d00038080ed2f000560800a0800ae50030b480380803571007624807e3bede0018601c4bc007008013c300d91481340800a21002d8c80b2080188f01a89880560801b6b003784807c084871b0000fc804208000a3041e8082d80800d210020f08198080010d02332081b003b540011a081370f0009d4801c0429cc00320819dc9000e50801608180af0000fc801e080775f002a188012080a3e500b2a4801a080013301dad0808e080178d03b484806c0a032c001808004b100866480080801cf3003b7480543cca9c004c0800a1f01c4948084081518d00026480020800443019610800a13d6040060080359b0004ec80180ede1c0120080007168aabc80d4aaabfc00d0080122303cf9c84580824a4900043c80be08008e1bf0b688018,
  0x800bb9004a70800c08008bf9f6f78800c08005e70028808014080c4730001d8801608021b310913480c80fdff4001208037d500f518800601ba84002e08010c90082b080081be800002e0230c4009608021f500613880ce082b36f00070c802e08077e900d98080020802b69000634803a08009a905584880625ab35400280804c3300d4dc81aa081186d001f20802408090170006188014080675b00a19080c6080384b0034c4840206cee00244080f0a9000b5880740801db70536b0802a08026650010948046038df000140806b750004a880829bd81c000226bd200028141930008c0236980028b5b798005008002e7025c48812a086464b0000fc8006103f98000613e9fc003627a5f0004a09e68c003a0b4168007a08023d5000814801008016d3006804810e0801ea1002628835c08007ed01c6008016160ddc04220808c7b008c3080480800b7b00f500800c08000430385a8804c,
  0x80194500c51c807ac86848000c083471b0000e0801ebb52fc000a8862300030080bc45000750806e0d8afc002a0810c67002cc0800a082031500138c8030147f9c000815a2d4005a0801885001b088112562ca4000e08001a501d5788064022c8000020817dfd00044c802808004c101188c80960800c7794c50080300803a79015060836285277c001807e12400840801e3d0015a48016019c980182080121d185a1c83d6080769f00070880540800af3008d608024080179f143d1880120800d1f1ea37480cc080069d002ff4806208006ad0a4a38801e08005e709833c800a08db539000078808608073e501abac80241d52a4002a0800a97003620800630890c000c1ef794000a08002c512a9088032080011b038414800a03edf0005c25c0a8005a0828d8d00093480be0800da314efc880e4080011507cb00800c61f42802ea099044044238b2f0003e08001b1080025900cf1d00b2,
  0x8002e70a71c8800c044f000076080109d2b1874803808005ab014d4c800a080010d08001330876f1001e08001a3a837a480021607b0000a08000a310ab44803c16b44400180808d7900039c800604b7f800bc0c4510000435d28800b4d02f60013408005db04404882280354c800285dea48006002a07800560e99b4047a09dc880082083dabf00012c80ae09bbc6b00001880240807d330066308018080cb990004208008080099bd9a27080640808a49000198801a08093b300856c80100802a9d0be38c805a0800097049680803203d00c000426e584004806be2c006805f48c002e080046314b33880266091ac0054a9facc001eb274e8004c080191b078e70800e14398c004c0800a7503fc848038080096b00749c856a080398b000fc8804008007e16fa0988050080119b05e9888018c482d80004080139f14e5c08030080137b002b20806810f69003b2,
  0x3fc9bc000a0d1d78008a080690b00096c80e6080da5f000418801c08003b316d280800e16978c00241d7cac00d20801d7d012b38809608003fd005014800a01f1580054d103700008080011506ad80800a08058c100da4c801208079f7002238803e023f5c00a808082f90015f4803408167230016ec8116492b68062204de2c0020081fa110000ac8064080287501b65480500800b5101f42c80640801f4b09fd8c8044082e84f00008c800c08017a500a96480100e32a4004208037a3016d1080ae1689cc00a42f38b40006080135d0b954080340800a49006c4880180800827056328800e01ee1400ae0802f1100d6708046067f8c000cbba13c003826fe1c00703355bc006608014991ea830812054f27001b80855a45000040804c05ef980038a44578045a080205f09840c807a081f1410002308030253990001612249c004a08006fb006f70806c,
  0xcc8f4004a22568000ca0802027086de4833608008bf002280815cca762800aa09ea5c001637b22800260803923009bb4801208167050001a88022080070908ebb480120800f47099570802c13de48000a94d6dc000e080009d030cb88006085e4ab000034804081b34c0038080023b039fd4803c04118c004e08004cf0176a881240c60f0008604e53c0078080099b002d7c816c3272640080080ab0500166c80341232940066082d8090004988056080032b00535c808aa7fbd801c208035410030bc83f4080121d1b6b4c802a080079d0029888030080052f017d188012063d5c001a08006b9324430805a6a45340006080d92500019080280648c000541543c800b00806f79000a28801c08000a304da00804808005270f6f908050080016708003e5039cb1001e17c8fc0054a53e7400b2586ff802b80803c890482e881460800a3911ea6c80e419a98c000c,
  0x8116db000e28807e0d4fdc000608040db056b80800c08040df053f58809808019fd001168800403b850000c05ad980018080097100a7e88072a739dc00b62f0008001c2cb4a0006e081548d00025480ae1889f8001c062610003605f034003601d028000e082c30b000094803c0802b8d0019c480520801e4d08562080180ec3d0002409c37e7000018800e0269740022080122900abd88024080fef5000240803e1b81a402b20801f390015e080a0081e92f0001e085ae083ad990001248130080ddcb004c74808c080045516103c801e0339b0001008006a100471080060803c7100e04c8012b29a4000960eb5fc000208036d100041080046ace780008080048b1b9538801e28117400300df87c002808131ed00030c803262c618000a32feec000c08008270dc25480843300e4019e0802ff908c778814008006f108008230021c900c021b9480112,
  0x8008bd17c8e08012b110bc000c08002092118fc806208000a308001330ac0a10046d5bab4005c0801369002554823e12c3600002168f8c0028080055705b2fc800e080beb1001010803a06867c00022116580036080013d08001bb08c39d01000aad2400423b0628000e0806d39003b2c800608054530006e0804608001fd08003710079a500f80816f1b001fac817420be4403d608019db153ed0804808070a500ccc080180213f0004209b03400380a8e6c001208046df02fc78809c0e22400108a5fbb00150080ad53000a3080220809b170003cc8042396078006878b278004808645e9000208800a08012b9076f5c80082cc4ac00ac0bd2f4004413666c00a2081aef30000a08034033318002a08001f30152c4801809d397500000c802408005110dc8cc8062bf4968056408000b540802081ec6486580004080065b01d400800c0843a690005288008d28a580028,
  0x812adb001320807a08024c014808000ef8d7554805608033070453b080a00800f0d06d230801e12c60c002a08005a71681e08096a47edc0032339050027450143800243feca0000808003d7092ff0804c298ab800ba01f9a4006e0800b99102e68801013b348009610dde4012e0814ecf0020008024d33fa8001608000b529e35c80301cf73400200802ac500193c8040080762d00a14c8042315fd801b80663c8011822558800661376dc00b60ddc30000a0804e050014f480ec096b54003008006499d52548028080421f0145d4801a087cdf5000040808a0bc7a4009ca7c3a401087138cc017408ce0c007608003b34921508006160cd40002080006b080017f07a301006425b7c8004e080175d00246c80667043100080080ae8b006710861008006c5476670806e022ed40036805f7800188ffb48004c,
  0x8002a502091880360807277001a24800403a89c0006080085d0041b88038086588006408050d50069f080300800c2f3973b0803208007ed5d590c80ca0800641307758811032579803f4080029503639080c801d8a001b4080299b068e98804acaf2d40018028904007e0800dab001fa8802824d00800d2080132d10a4cc80fe0803173000e98805e09b41e300000c800c08000b508001bb074185001a080004703c8c0801c13822800721b645c0042084081300012080a40671c8004c24f240002c01edb8002a05ac64006c1ec7f4004c08122ab0029dc80960804fa50002e882ee283e3c00140806e81001a74801e0803ebf005f98804808089ef00084880340802e0300bac0801e0835d3500005480c6080121f00250880200dfca8023808003f10058988044080094d07354082e608004ff1768bc815e5673b800520803899005fc480140914403000034800c06e09c00180800c6d012a4c8022,
  0xa75e6c003208002e3004f00801c081d15900028880080800f074d97988034080051b03d65080065aff54000c0c3bf4000222ba88001008349cf00010880840800a6f1a6d00801408008f9009088800a08008f501e564801e0800a9f8ec5d8802aa81f2c001a0810ec10004008040c42a800150019860002a080048100477c8018307eb40056080830b0019f080467c419c0002080289f00e66080062ffa64008246a970000e03001c004208008bd50a65080040ad7d800800d685800180800ceb004d388060080127d012818804e080518900076481c60800a75001a7082ae032a1c006a080062302aae08086023c2403520cf39000560870d1100007c8022083cd91000180805608039410007cc800a3e04c00024082153f00007880020800c83043ba4802e27c16800240800eed5e509080540800683006348802c2fa470002421e9a800280942d5d0000188098,
  0x8081190102bc80700800e9504c5848060080602f001194802606ec500018025f00005a0801e0b022d9c800a3b34d8003c080064970d1c0801a080489700874c804601e300001eb863a4001a0adef0001e13e6bc002e039918000808005e7a09dc8800a08000b32bc8cc800e048bd80084080184301ac30803c05cf68024a385b6c003201a540003c6ba6e8035208a4bfd00003c83f6597be8004208009a3008b7480180e2ddc001208003470ef0a08002082b8710002a4806a049ae80020cd7018002e0800e7d0340a480180800c770250ec8006080316d07a5b0803e0825505000244808a13802000060584d40042351bf0003c080050b0232a8800c080010f080017b057101000660d7140078089155b00001c800a5187f0001808008cb1d5bc0803c080060704ee8880080801c8b000c5880160e39ac01e20800685012ed8831e06009405d4,
  0x80090776e3b4800203f4100058256980004e028e540024085a2a70001d480180814347000c2480480800f5901476c8044090801100001c80d8be7d7403d2080049d0a8a00801008021850011a0803c08003ad00f79880180814c11001b488014d14b300064022e7800620800685c9917c805a13d0300546746684001e16b778001c08004e1024570802a0800e8f047784803608034bb008190802c08184f9001ca8800a03849c00180902ac00a2080003d08002dd049951003c0492a800562808d4007608003130f972080365fc0ac000208003e50bc9b08058080025701da008024080a7590003d88032080146b0069d480540718c4000a0800c6101b078802a09864c000ecb4638000a01c3140018532aac003c82ef840078080cd3d003b1c80b608002bd04c39080061f1ecc0082796800005408006d30334f88252080098f0161f48122080144d127f3084aa,
  0xc9fa04000403213c005408059b300582c802a0807b17005c58808a8a00cc002a0802c09015090804e0b3244000cc1d784009e0247a000100810cff000d80801a0d6e34005a080040700516880524263cc000c2bdeec001a1c2b18010e08001eb2e151c8336081df75000ee081560569d4001c140bbc00444b661c001c0c5a9c000601b2d0001e04c3bc009008019db091c74805403e58c001204b3480032080020b00e524801c2eaea4006608000fbc75f608030080088324318080e60829ed50000f48208355704015e3d08b80034080006db30880803608006bb004d3480087142cc00340800b9900291c8056b003b0008e01c10400080c67b4002808011690016448068d93c0400a854443c00c608000950800293084b4901fe08000df08000e3045d1d0160024864000608c100000e0b91f450000048058,
  0x25a880024080e4eb0006908066080239500a14c808a0806053000c30801e080130d03ae6c8014080d8ad001054801c6f31bc00560800751023e28809408011d700af8080260830b8700033480c00ff8cc00240b92f40052100428045007f39800aa080164500cf8c822039aa340024081593b0025a4800e0d44700006080195104c7bc801808015170122a4802aaef92000400562e0000608000bf0a09ec801e08004d54d884880e404203002160254640066081c03d0006a88018763e18002a08105cd00099c8014080e2d90055b480120a06f59000008803c080fe8f0001d0802a08000b3027ac48052080777100919880b0080045d049498800c08000e501e6e08054447f68002e08000c70800239062f3501b20801a11008df8803a0944ef500000c81ca080098912f070822e03404c023a080ca250003e0800c086a9ab000028801e080645d001b4480360826ff90001a080300eda0000660803631002b6c809c,
  0x803dc1056490800608002bda930448012032e20000c082296f0003488080080605f0005a8800c01dab0001e574edc00580835b070004d4809201d5a0002e0806e8900074480b401a8ec00d2080e93b0009d8820a0806a8700447c84d60807b5f0002f8800a0801c2d0500dc8026080524b001f58800c1c8a40000c080e183000358801008007cd06df68802008008154effe8802218d5b40068080510b000464800a040aa00174361848001857a188001e080042501f53c8050080065501d5548012d3b118000608000f1065fec80420801cf90157b8819e2a6b84031c30a43401d008003e5068bf480540800aa96048a4816e8a682000167df1cc001e080136700976880300826a850001088036053b8c000814eaec004608003a10426308014d18a08007808854e10000c8804008479db00004880440800a1f003830803a080001d1407e480180655ec00420802bf900e5388018,
  0x42d5dc00d608014a1072048800202140c004008009e3005304801403b5340018444ba4000a081c30f0001c88008030ea8000a0800c1103708c807a08006fdae2e608156080220f0014bc805e04fb1802cc0800a3d0191608240080166d036a60837c08001cf167bf88030080012508d2e880300800a1f65b6f8801a2cfb9c00120db0d0003001da10001c02c20800060800017177cb480120800c9d0127088024080374f054f00802a0802ce1004bb4803e1e8ff000100801381001bf0800c080006508f77880261b545c00de169a90008409b428007e08001cf05c0cc802e33573000a801bb4001500805fe701b9608006567f3c00aa0ac0c000b80802b4f000c908158080010108002e307732103ac08037f10013688254bda4e00006128674003c2c8e74001809f9a400220800f0d001638801a4d1964006672e5e8002a08039eb008d8c8142,
  0x80008901c08080120325bc0008080028d50acbc802acb5f280010255948000223907400845a0d24002a080059514429880060800097691dec801e080059300695080360911140190388cbc01d408155fb000b3480f6085590005003d9100090080b92f008090804837c7c00010080009702d1e080120803c1f000e04803e080930101090080121494ec000a08001851cd02880383c5498003c0800e950787a080220642cc006816c6fc000c08110830003448018080489b00c5ec800612827800289c5bc8005a01a9ac010a08121570047e080480a521f300001080de082918b0006448078019fcc0022143be0011c0804c1500173881ea0804d1b000aec85e40494e4001c561ec4000208042890007308034064098004408004eb1c6f6080300fb980000c080097700b7e8800408000ef62aea0803c03e448001e3dd28c002c,
  0x800dc9090b488784080011b021c90800238d194001004536c0002080013902a4d88012080006107d974802a01a8f001741fbf3800040803ebd018ea080180551100006081230b00033c800e1038e800be080ca55000c248012286ab80008043118001605aec400360814f8f000900809c54cb580026957bd4003c0af99400520295e0002a0811fdd002f64802608000896160c0803a08001bb00f024802c0805aef003efc801623eae8016e0cb2140026080002f080007f06d3a10084037528013e15a0fc01322b60a800dc0b10000068081937900095080b8080099b0dcd408458080254f0042b0802429100800122dd484000c0887f530000dc8016ad8e600012080348b000834802008040eb004624803a080131900949880120a8d1400422d9a20004eb07b34000c03a98c002c08003cb7ddd1c80220d4f700408,
  0x359cb803f0059e9800620805dc1002df480100809fb300645c806202e87000240800c0720d0088016080332f03dd4c80de1de6200080080010d0a10e08022080a87d00015c8176080006708001cd0946f1000a1b6774005608004d5144370803a03c72c000269dbb800d23cdef40024080a86d00b02c80be0800e4b6c88b08044080102b059578807e0802b4f01cea480303f3f64003a0810583004998812e082e4b100091c80521d776801e6080bd8b00989480444be4a400100800f0d00c87c8366081780300067880e008001f709bc9880ac1abda00032c7801c00dc0ba75c004e05d858001404bd000006096a1c00be08002a51d5848804a0c3e5c004602c568006808008f900528880a0080115f016e78804408000592948c080660b6a2c000c0801f0f02a824804e08001330493c080160a4a84002c0334e40004080faab0031448098080742d000a348126,
  0x806713000b94801801d46c00500804b49032cb48006080072704d4f880284a55a8001808178c3000918800e08043eb02cb2480480800bc33f5b54801849b4b4002404b8e400640bc964000eb4c6800022081fd410007ec804e0800035080013954d6210050131000006608020ef01efd4806a0801b3707b8a08042102bac000808084ef000b9c811e432d5000a4084c1390001e8824c0761b0005208000c101e6e485a20807a690005688028080022d080033501eb290024080ce2f008d90804e0803925041934801808002ab9ba3e4806602902800267fd2b40034110664004e08004090d9938801e0801b47000b64801a0d133800780812707000bd8801008000f1080011b1c2b8900140557e0001c0807d63000228805c081cb23000a1080420800071080032b03131d003a08002c51202b8802c12e960001c080006d0800277032a7900360804b1300777c807812df8c00ba07f3c80072380c64004a0199a001e4,
  0x8080ff002840808a08088cf0001cc807008024af1071b480c60800aed001a40801eb93a8400a4080166d01b42480041afa6c00180fbf4c00020800a97004d00801804b3b00072085d0310001c4802404d4ac001810000112d6f4c801608005cb0d0608802c0800a49066d308048081a0a70015e08072081306d000fec8036151f10002a0a3d2c0534080b01500077c824a08004cd0207c080960aa34c00721794f000240800d011a8848804208053ef00075c80380800acf0821a480820807d3b00fc3080141da4480012356ee4018a01989000140819cc30000b880160801aad0aa4e48024083d0750000b4801e0bc0e800180e85d80006414f24004a0629c8004c13af10000e08b00c000608003d70d8c988036071f7400580829afd0001bc80de08041090014d080686ae8000016058764001e0dcfc8083465d15001160370fc0010,
  0x80189d00095480140ab85c004002dbac0002080018d011770806008001df00889080c008002770800313006dd1009c02cd8805ca080017502f56c8012080457f04744080340803f7900bb0880500802b27095a8880120284fc002e0812b110008b8800650607c00540800a570604448038080060d02614c80160a6398001e0800c1108dc6c802608000470894e08034035e98006e080025922ea1c80a0080422f00045c80b408000a302cd9c8006118458001a080021d0107148022266df0005408b1f59000018800622088400240801583015b4c8006080009d13e9a8802c041590004008419e3000090800608217810001bc808008007eb0127f4802e0633180200080543b019bb88022081e2870000cc807411de9c0018692fec0010242e44002a080b4bf000c48816e0801b910320f484b60808eaf0018908108111000002a57caec000e080028d0c68b0806c0800827031d488030080616f005488800c,
  0x800f25010fe08014080023300d8b880363e9efc00540804f0700139481440800f95001e1c807008007f7002a8480080800fb341d07c808e080388f00213082400800bb9019d7080e44815d80002037d5c00180801a93014efc801c08016e5000edc8026080448f01b490805208005510447fc80081a5d74001e6805600030080121d00a54080be0800427009e64849808023d503bf34800802be140012627320002826151000320800b8d00346c803a0800d8100e568805cb8fd800126083589100007c80060804243046078801e08009fd0c9374800a08000430524b8802c080234501d980806a05feec006e083ae19000050800c0fa7680016387a14000808649cd00002c802a0803afd027728804001ac28001408065a10194808018146210008e08017ff0259d4812606cca8012808f6180018236938001808038c50079a8816008023f300f5e8803008d2dcd0000188026080007f024be48058,
  0x80103d03c76080160ad304003ec64078000c0ba6a0001808100150026f080226316bc009862e894004214f2a800180799e800900ff838007c0854067000270801208033eb02e11c800e0a1b2d3000010801c08e938000215470c003a080038b020ac0800808174b50002308066080a7230004f48024081ddbb001444827c08007e101b2d4829a08001f3335f90810208064ab0005448052088eccf0000788008303b480046080194901be34808402f184001208008bd06eb80801808010f338c3d0804405bce8003604e34c0054080074f0a255c81e4c602f400240aa5bc00600f7be4005608006d9004718802a08003b301138480a00805215001ac4800c84f35400320800b891027188022086cdb5000204800e0dff88003a089599b00003c806c019cd40018080035984c804801a080131902de688046bc68a403ba080c3e90002b8815008f3fa1000048800c,
  0x60ac0000600801093013240809a0801fd30066b48164080022d030494839c0801dc500168482e008018d90060cc8020082f60900019480c0096e3c001e1c9510008230b64c003005f64c0012d643b80054334560002c08034910026688078090818009008001f307fb0880100816d750000d8801e2113a4000cd041fc005a3138f00020080c7fd009370800a2905d400742dd5a4003606f5f800a208225e50000a4803001d8f4001c08000c704cbe4824c0807603003b348156080015108001e7018859061808001156f01f8804a08001913fab64801c0800b5701707c80140801d3f18ae0480244f0ff400041ccb9c001a0801ab10076a08036080009d08001bb02657d003008008f5010f54801608000a72b51f8800c096721f000030804408032a700ffe88006081ad71000b6c801808008839a31e4805a0802e5b001d48800c08002ef00ef808018080051700ea70803c0803e0f001b98803608002f50068e48006,
  0x8011810385ac801e0800883cf551080042ab358005c4097b000280801b470043208030080b327001b00807e6e30f402fc08007c3049d44811a1f301802ac080024b01648080c40802aeb001f3880121dd5c4000c08009fdcf0fcc80120800e4b00da28805608003c7022c3c804c56193c001408008334c490c807e08000e908003a1017cf100820f94d400b6bb3f40000611918c002208003df038c108006a5005400020800061088220804808019490a46b0803a080170907aa6c800cccbfac001e08008bf00262881340807e410006e0808e0801a690f5f04875e0800b47007b2880a045f8880014080082704c060801e0801565009b6c8018080aa8300025c803008069d3000b2c804608006df080b38800c080653f0018f08026080206314cf6c80220bcfa000f608005cf003e948020301874001043746c00364265880014080030537138080340369a80044b99b90003a080add1000744800e,
  0x8052ff002dbc810815352c02220815001000880800408016a900145880424f3254002c0871e090000ec807067b72c00541b578400e00805d55016fdc800c2ab41c0012080248500081880900800133037508806c7c0e200186a0c60c01b608001610800335034bf900de083628700060480460800f7f0fbd60800c08002230ff978808a8ce164003c08006fd03ea6c80c60341d0002408000611763b8805a6d884c002408002e30072248032080396b007af880182be5d8001e076c0c000a08079d9002ad8804e028434005a08034e10004c8800c082f6230000608012035ab400aa080219500e33880460802d4d00e3ac80ba08005cf005f88819408001256bb90080d8040af0002acfce8400340806db700177c82a60804799001f6880b602617c000c0803a8700077c810045f9fc01880800a1f004ea4802e08005270081a880ec0801529172e8080360b8a8c000408029830069cc80b0,
  0x301cc04d20338e800ae41ec5c00321a2ac802a0af6628000a080061f002c7c807e090d0800e64e1bdc002a77e558000a714c540006080242900d488800208005810749b4802a13d8d0000a5239a40012080661d000bb880189bef68001a02df8c0082038a90000c080252703ee98809e05debc0012080085d0067a8806a34c62c001e08a348008c044f9000580800115052e6080f20801c2b17fbfc833a08009ad07c12884da080727700e10c80740800e3b0a6c6c8034079be400025bfa000012080068500233c80b2080144d1c9ba8803c080032b045c008024731c88003009c348000808628970001b8802a080f93700012480ca080007124b220801a1bb00c003001e7240042044be8001208291c700016480120801a350028008084335bb800660804d51000c2c8036080271901eec0807e0311240078,
  0x371c540180080038f0537d480cc1b7fdc031e080060d0858e083780800e9b1890b080ae07632400a208007450057b0801008076b5010d10800c02f9580006078d44002a08000fb034f0880148f4c10003a08000132a9c6c8068031cdc004e0800fad0275b08022084262f00006c80786a623c001e01ce0000120801b83002b8c808408009a304bcfc800e0892a8001007eac80036080080504cfec80660800049080005305ffa1001808007db003150832408007eb00fd6880e007764801840800251005fa081f80216f000c60804a8701eb34807e08012b50277f88014080a6f1000680800c307c58000a080022d009204809608241310007f8802c080946900de7080040804831000a388024083d3f70001808056080050b015ff4808a025cc0007008102df001c2080120d7e2c004a0a3af8002a08000c7023fec802419fd0c00128d473800b40815cf1000e0080b4032638007e,
  0x86b50f00009081460665b4066a080868700a230804a080172301f88c808208001b70102a880060802e8504077c803c044304000c080281f07d4e480060806dc3009a5080380804357000680806c10580800100800f671e6a38805c027fb000b808030e50008a08008ca66d000240800683179d98802e080e53700090c8006080003d0497a08002080100302babc801e08d0a00034080139f1b9378801808005c9045348802a435f6c00980809b3500072480a6025908016a25a13403e80c01d401fe08002650082c88036080046903f9fc800608016eb0212a0800808ff52900001080d608000a708000e915f12d000c080250701185c81025bff38007803d638003808138cd000dd88010080008b03bc28803c02f6100008080d94f003500804608008290334d480202373a4001c0800dab31c0ec800c0808ba9003c0c8038036ca4000c2dc0ec00300805f99006d24802a42c4b800e808168970006a88032,
  0xcde4400ba080121d000fe8820e59c0040296050f90002e038cc40006038b68003205608c047437eb2c003a08093d70048d8802a024e4c0044d66ae4002a080205f02bbf8806016d938003c53c1e0000a0803d73000b0480540803c1700a9d48030080277f00933c80448db83c001819357c002e0800e572b6650800c08000ad058f3880445d3d1001fe2610740282397c30003a029d9c000c080088301c7c480060807d030060a8803c290ac000480800abd2fdff082c009c4d002400801ddb086290800c0800c07094738802e59ab7c00242e704c0012080013908001b11879b1005a8ea82c007eaa2fe000c07c81200020022ea00030080895100d70080040800b6511d7988014080f4c30020f0802808030a307cc80802c083e4d9000058807c03ba90008c04302800420424fc00c0157afc0142,
  0x146fb0002e08007b557b75480740809e8100a21c80ac6dfcbc0138080856d00075c805005953401f008015370745a480a4d18d5402bc24e8ec004a08679450000b08070081d04d0002d080d2499bfc008608350450001c08010080002f126420802a64740c002a080078d00a4588008080beb5000808804675c1ec0048730e5400304651bc009208060ad0088d88018080582b009428800a080095504bad4806202314000644ef5e80014080033700a0f0802a0802519000ed480d80f19240040080102500438c8006080002b38544080a2082a8590000b4815808009a90a300481c0c24a1402580ac019d00000c825a0801d1b000fb8802808010f3008fb88068033a280016080016f042234804408328690001b4805a080296f0182608034549b8800ea0827d790000848054372d2c0006080540d000330800848e660000608395750000d48024138c2c003a08000c108003370382390056,
  0x39a7b8000e080ceed000d3c802e08014e300f21080180801b590860a087b20206cc00060800137067af08004080040f00cf188006080c5c3002b2c801223353800660b4114001403e924010e217178007219e73400600800281099c04806a0b7cf0001233768c000208002e78b373880700804b3b000cd8801208003fb2fe284803c085e6c000808004b100649480520801a2f068808800e0800be9034414803a01c998000208006f108c4a480422cbb40007808da900016052824005a08097370023108026080019108001f708ebd5004e194908037e08006651e0aac83f008256b700062c800c0800d5500ab4480d84a72bc0174061b34000a0800d130026e8804e2fab4c002a080025701c1888014aa94700034089ac9d000018800c080012501a55080300801fd301a5b08012080033b009114803c080001112bed480360800a4946afe880060801bf70067d4804402870c00d2,
  0x3de61400160800e7d07c830805c65b3b800d2080e2430037c480100f65c400a487196c00703239f400bc080959f00631481064bdd5803e6020d4c003c0801c270da91480f628194800224117a4002408096fd0012b4806e0809ce90015b08004080003528cb7880200803f370082e88076080011501cddc8030080027704f1dc80ea080226303d128801a080025f00cd3c8004080029300a584805066724c00b8934b24003c1978a4001418b1dc007817a95c001005eb54001a080260b07e3888018080c9eb000d58803a03de54021e0830aaf0005f883782904b8012c28729001c80843e0000c080023900dc7880b8080004f0800089099559001e0e313c0006076a70000c0847ef70002288038080017f080041b0099f900160ad46c001410043c000402a39c00061b8460006c08006a1015558804a4fd5040012021f700004,
  0x802e390af324802e08002e300dec0809208013433d8764809a165d38040a08147070021a48088080229f001d9480a40800053080013706505d003a8536f80086080d43300632c8024560a2c0078096154001801f17400240800463a5bbe4800a080082900ceb8806808001510506a880180801f6700b1288072130c9400882db73c003e08003f50078c8800408005b301a1c080387ff3f00016080010f08001cd05655d0002064ba000469056c4002608008e1004eb880c6080257300346c80a0080155f01917c81f808feef1000024801802e83c000e08030ef022dc0804e08000df08006a302202500720800e591ff4c0801c2c8938013408001910e1fa0825c624d68002609068e500001c8124081d1c10016d481260803745002b3880b05e2188001c08ded00008022ba000340808c6f00ef28808c07b82000660800c8900a774801e080089f028448801c0501600074080132d000f38809a096b76d0000248074,
  0xd20fc002a047fb800840808d7900eac080308bb9600030080276d0010808092034d44006a426468002c080e329001f7080123a55ec001007b12c0048080ebed0004ec823008002330076ac8064080034711dce4800e0a25b81000008805e081f6ab00036c800608000c1929f10807e080657d0161ac805c08ea8c500004c800608009eb001cd0802883b140003608035bf000594816a124700003c080142f01d078801808005fb0add38800c0800d8b07e7c080040801f0d1207688044089caff0000b080280891a990000608084080055732bdb882c4741690024c08000c101bfa880080a6b68022c080157f238b9081f80b0b20005a0801835001b24804a0b1ef800060801aab01f1ec8010901314002601b2e0002a07189c00100ccb64006e080016f451190809642c3f4000a0800449104eb08008080044f23498080062cbdec000a086ce6500012080500810dff0039408012,
  0x2dbe9800900806c7300772880cc38970003c20804bf1014674802208027350c58688020080092300746880043e025000060800061389dfc802a4af730000601a57400ec080490d0043ac804608021d7044b20802408004e101c9088002080468b006e84801e08000970d43a880d00803ba50107e880e008029e3015ad881200804b6d002c08803008000ad03b85880fa0c411c0104080d117001b94802a080075702720880345860e000ae69965400320800241017e60800c0801231240a1880640800db7501540801202508c000c1e945c004a08001bb02b0f08094032688008a14fd8400f208002650274f0825808188c30009a0804608002695820e483fe034448001c080e0d70002a0804208006f70036fc803219f328002278d4c4003c1a910c001e59b200005c6605c8000603361c000c080e095002744802a0804223006190805e0800d8503bf94802a08078bf0003c08012,
  0x32dfcc00120804e9b0035e880020801433016f0c803c4dbb1c00fa087a3800d20801ecb0048848296080d34b0004b8805e080060d004e6c8020bbb8cc012c08011e7059bb4841a0d09d00048020ce0002a080ad81006cbc80240400c40004080cd3f008ab4807e08030df006180804809ad10002408000bf4e40c8801a08756bf00004c806a0800dd30ab360802c08002a10063f880043ecac000060801e2b0397d48012080103f416250803005cdf0000ea4cb0c00dc04fbfc006c0800779028074809e70b45802a006df28000a0801f39001764809c42a0440068599c8400160803b11014ac0801210a244000c080017508001cf0aa935012808096d30009ec81d40801b83045e74823a02a6280024080033b2447b08030041c50005842b940001e01a3c40012080d3a50019e08072545bd4006c2f5ddc000c082835d00045c801206ac980018,
  0x962144004611476800b46fd2f0000e1d0eb4000c164b6c00580802fcf00590480baaea48800684cc1c8001e3f182c001008011c500645c80320844a1d000068801e4b36ac000608002650b5540802806f090001808030d10006c08038080024103fbb08030080074b0cb5108022080076109885c8020056bdc0018073574001001ba74001272da8800240800a63266190803e045434000cb300bc000c0807159014c54804008030370052d4808408006d3015c84820608006a11404d08318080089f005b408490080011902e320801e2b7cf4001401ca1400363d5cd000346ad148006008002835661488030080003508003df045ac9000e74fa94000608004a301a2a0806408001c9098b6880560a385c001c04001400060800665601278801408070c301544080225b7fc400148ebbcc00120813d0500023080ae0800239024d04801c,
  0x803277000d5c8018080029310749c801e03ca98001a0b25d4001e08073f300bd38801251ddd4002a08000970800137041231003609038d3000044805802ed7c002a21fea000360805b6701c98c800c62d144004a617008009a0b37fc010a082ca2500008080420450c4003a06cd9800961c14e4002c0802a25000a948196080181d0051d881ec061800004e4f4fc40056318d18003c0208c00010080b4650009608260080042d010120816edaa22400e404e2bc0016062190001a0803e41011684808e0800449072e4080440928db30000288034498330002a0800cf103387c801414903c0216082b53b000ab8800408015290127e080420800935b6a3848482080083f0035c8819008003131a7a688006080244d020de480360f138000300801bbf035160802008000350800065095ae1001c08005650137b880c61b513c00900831ac30000e481340800c0700170c8018,
  0xbd3410025e047cd4013e0827e41000ce8809a080f8590000fc8042707520004207c74c001208c718007e09491400060710d000249ffee8001e02682c001401b7c4012008034bb0078d480040d47cc001a082243f000a488028020e08005408000530374d080300809feb004290804e189834001483986c001608014b1004b0080aa08002230bdbb4805e0807baf00321080084770e0003408012c1062f8880185ab11800782f58a8005c28b86000540ac01d3000008812a4eca5c0074081961b000db480ae080010f03cfe0806a08927530000cc809608006d3005b208020d01f600214080092b0024a8830e080035f69b26c825286b3d800ca,
]

theorem S0 : RSFrame.seg 52065068000000 52065068997260 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104504514414504004504400010510404510504514100010104404514400104100114110514514514400110510114414514504000514410415455114104555404555544554515555155555455554455551455511555515555455555551455555551555455555551551455555555555555555555555555555455555455555555555555455555555515555455555555555555555555555555555555555451555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065067991808 0x0 D0 7536 = true := by decide +kernel

theorem F : RSFrame.finOK 52065068000000 52065069000000 52065068997260 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104504514414504004504400010510404510504514100010104404514400104100114110514514514400110510114414514504000514410415455114104555404555544554515555155555455554455551455511555515555455555551455555551555455555551551455555555555555555555555555555455555455555555555555455555555515555455555555555555555555555555555555555451555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065068 * 1000000 ≤ n → n < 52065069 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065068000000 52065067991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065068 <= b) (hhi : b < 52065069) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065068 52065069 RSData.cov b hb hlo hhi
