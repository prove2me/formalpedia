-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065191
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:37.674978+00:00
-- url     : https://prove2.me/submissions/23acc94a-636f-4d6d-972f-ff5833284df8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065191. Every even n in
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
  0xdf07c012008001851cd48c80cc0823f8300021481c0080844f00b81480c80806a87009cd480069309e8008e08042970041dc805c73a33c000a57a6b0001a080f709000d04808e080067988266080801276a00052410d84001e9dbfc000480803dc1001a108024080384700853880060814bc000e080a0d9003740804008000b3036cc0803c08003cb1a2ed881b8071e4804fc099c6000560829bdb0005cc803c105c0402800800b0300d10480300804d83002e74800c0648e40008067eac0028080160f012ef4807e080006b0800095b104c9000608427c900006c80180800c6d02be0c805c0800b6f001dec805e580878001a080009708001b104c415004805695c00123314900004080f69b000198800602475c00023e2d68000c8464600040240a20000615dc8c000e080096b003e788034080015d0b1b7080021c63340034080037711b794806208009e39a21a09634,
  0xa93bc000c084c5430001ec80da1d49d0008408010390030888178080014b08004090478f9003201ede4001e080151100f1d88006088758f000034805e081a1e30003f08020080259f0147d0800a9ecd0c003608011fb00cab08044080f18d0033c88012058c3c00301bdf2400460861ed900010880a2080c1e7001be48134080011500cf7c807c01dbec020a08018670073208150080001714f280806608014b11aa59480d8082e4fb00069c81a61a79f8027a02579400089ac334000c031a44001e01baa00078096ef000240802a6b0014c8806c08372d7000290801863746000240800c730bcfc8800c056cc0008e382ac4002601fb58012c0800425005000808e26de94000c01d5a4001808062ad0007ec824e3eba000052085fb8500021c802a9a4508001208307ed0005dc80120807c8b0162c080181e17d0003c082190b00100880120829ba90000b480d4,
  0x6fa5c004808003f533d6148098080060d0065fc801c0b13b400a8346e0c001a934b40008247946c0032080286102937880280279a800328a8e7c001808183b300104c803408000df0a05b48234080fe0900116480569461c803d2253e1c00066a1cf800060800455015d24805a01b6e8003008005811744d8801e3277dc009002690c003c08383050003dc800c082b4a700022c800a08000950a501880ec6d8a300036080170902a2fc802e0c3d9800d208011c3063c54809008001b118564c8006cb6088000255b8fc008a080015d6e9ba080160809a550090548044cfe144000a086088005c0886333000020804c0801549013548800e0800c310013e4801008002c5080067900ba0d000c080808d0124bc802c0802fdb038b7c805808004fd05b4ac80d4082795f000254870e07c858001604dbec001e0807b3b000d808008083db000040800be11d2cc88006,
  0x230e0004208054b3000934804e04e040006c080008b0800593041b19005201e96c00020801e17001340804208005f300475480840802a4f00296c8150082d2db0001948078080a03f002ce4807008006a103861c800e209738004e0800115013e7c80160805cd1000420801204f5e400da0806a7b0015688040379f68004407960001062f87f4020c9e2c6400b8080065b92379c8092080d08500477880ac0808405001770821c07bf48000208003fd01dc24802e08000b50800515048e59003608005574b9bc4801493fdcc002e08099c70068b8800e0807e47000f1c80160800755018120801408003e5005228801e5fc614009c080015b894374802208005e73e8d40800e03c8ec003c0801cb5001fb48106080010f2b25a083ea231f9c031e08021d700069080260803d210027d48048080295d0308cc8012074dd0008e4a4444000e04c088006c01df80000c0d62080028080032b02c0e880ae,
  0x8058bd006ed48036820a1800160802ecd0038ac804e08001a32e353080080800083080009d1124210004bc89980014042910004017c1f0001e071e8c00b608391310002f880342f6820005c029878019601d22c003e0805491000b8080b408088ed0006c882b2080045500a09c84f8084c30700011c8004824cc4001a0816f690003c8800608009a98bf2a4804e1188e000460846f25000084805cd8cfd4003a8e47d8000c486750003c1351c8002a232a4c0008b3df1c001e080a6f7000938808e0800611a68ce480480aead400320242d80006080011900d96c800448fc0c0036021ee8000614457c014a0616c800cc7b0630002006d97000040586c800ba356b1401d00813a590001fc80d00828e710004bc80a82ee38400fc080227300117c80c008022b71036bc803208676a3000038804c08145d90000f08008,
  0x13e72c00060848b51000078802c019b100042080c5a100017c801c18ee14005c0800427003e44801e0800175d70000808a0808261014bfc8064080107b0255b482ca2f77b001ec047538018c08013d503d4a0822a0803b5900188c8076069de0003e0585640072219100003604444c001208003fb0066d0800464b7f8001808001cf08002ab020da900a4080076102c6b08012423cf4006c084a323000034804c080151701329c800e5e4240009a08020510046ec80080830bff000064803401eaa4004e08066e3003e58802c7acf200010080006d080020904f38100c0028b000080082a00012008007e1027a40809008005f35190208160080b14d001e60854208000e5019a14800ab154180122175714003a0807a15005a30802a080292101c854802057763400100803c89001cbc8056827450002408360310001188052081df1d00122480140801a6b05fcb4801608018c10009f08086,
  0x80ece900305881688b1498013c0800c252baf40812870b070002a2c44f4000c08005f3738bfc8030089849b000074809608007eb00f2c88076082b7510008ac802c0801f670052cc8076bdaa5800140802209008c2080105f520000aa10384c000a1269a80006080062b10de8c8032098768006a13c644003e080007f080018d026019003c0801387009c208060cccee000ae0286c40076081c427000618812e813b9c010608130e100129080600bb71000500800191053930802a031ab40046083ae1f000090805c0800c83011638804e08024fb000d4c804c0800e8f0026c4801aa1a8900036080bdbb004ff480faa6c77000ba033ec4048c7a50d4000ea374680010038238002408010f3002ca08018019c500048022ce0000e0810e8b00410c80044b4ddc00320845967000098804808154510000c8800c148bd00006080fe9b00046c8088,
  0x800a9f09551c806a1ff470001e0800b9b877f14800c0800eb9053f34801425f904000a080013d21fde080504b5b400030080bcd10003a08040cd48e000140800f0d05f2788052045fe400ec08009f50770748036095de3d000010801e081b99b00077c80286a53fc007e0810cd500061880ea08001c9008dfc810408007db00b49481b6a4f30006060800a3100455c807e080125f43fdc8805a08004a90038cc8016a521d8005a080008345213c800c0800f4700405c8074041cbc003ad4dab0001e080008912411c8068019ad4000605361800ac080031d007f80800c067fc8003e91e274006421f564001adaf93000040803bcb00646880720e24c400ba0b95b000a8080176300774080121927ec003e0c03e000340800f4f05ea58807802b0c800240800aed213900801403720803521a087400c80801ce101912c800c01a7040042,
  0x277b5800901d92d8001c0800bc3072f00803008090370005a080120800a31006f3c8006080b3870002708018031440005c260818003c080020b026b10810ec4528400b80800a97002a84806208007f7352e40802408006fd0180c88070080004308000a303ce890012080052700494480f64c8ac8018c084210024e0bde0c02700802c23000574801c0802c2f001e0c800624bb50002c0a7bdf1000008801c18e52000a44c5d5801b608152d70007848024084877b000134800a080023b018810805c080040702456880520800bdd0c1c44802a4564e00044a594b800a640a694002a08000e908003e50253c9000c0808ef70003608042080b96300113480321e51e80064061fb000860832bcd00005c806cd68634000408007cf0b33ac8008076d3c026208030fb00051085240820d01000638804001fae800c00801c4f005b08805605f5b4001808000f1199154801c0801cb504517480c8,
  0x8006b992270080a0080021d02a6c08026025bc4001803463c002a0827a55000170801e164d7c00042a798c001e03ccf0004a082365700061c802e08001a5080025700f18100022995dc000c02363c00c00436e400be589248002408016190050a0807808005fb0040b0800e08006ad0c799c80ba0803847004f6081540800151071d1881260801d1b007a648068350054007e0807e790076a0800608492310000dc80e40f62cc00360fa6a000642bd9b800f0add5e800980807f6300f35880040802a6d011f40800c3b9fe8001e08006fd0eed7c8008113b6c0022080e4af000228805a080166f000c9c800c0599640030089640d000084804408006073b37ec80760801d9f005268806008000ef12d1b8804e0418bc003808032f90255c48132a571a80298086505700010881f401e490002224d884007e08069df00231080a4085319d0000388028cd96680080,
  0x81213f000388800408185ff000450800609409c3000024802a5248b0004e17f58c00c801f59405c20804a5d02e980803c5419f80024422c40000c0553980014022880001e08058f900247c8046082fb01000078805a080da8d00012c80120800065080008b0cee21003e08021a1108344801c3c4884030208047c300227880220802fc305ec148030080017b00b70c801474b6ac00300802803004a2c80420b16bf5000008801c081267f002340809883fcf0003c1cc588001208a167500007c801c05a384003008009231906ec805408016f92dc4ec80269624b80034080772d005880800c11a258000e08011d100aeac8006080150b0a28c0802e080061f004bb4801e08000490421f8803208003fb00f2bc801c3c06e4001808000df2a1524806c08011d7003e9481e8031f0403762bf4b8006c08000a713d3d0814a08002870191ac827e06bda000400800d2b4ddea0805a0800d2105298c8056,
  0x83ad0300007c8012080037708004cf00c0b900d0082b03f00007880440a38500078080094db5c88080fc08000bf02dd4882580813b490001b884062669ac03020963cdb0000288016095dc9300000c8006080b5ed002250802c08041b70037b8801673f2cc003c08001a33219fc801435cc14002e08004813ddf10800e37fbec004c0800f4d01cb9c802a0834f450000488024080015101d1c0806813e3700028080008901c9e0800260eb34002e6138c0004e0855c7f00006c808c080096b0a158480040809bc50016a480a8081735f000834803e080aee300095884b008aff80046065a3c00f8080025f00b57c81260827a270001308276a4b0f400060571e800341f2ab000500de310001c080181d0bb878809e77890c002220fce8000804f178001c08002a10e34f08072081313b003dec801e0770d0002a0b61b400063cbe50003c02c1780044476c30003c,
  0xa1b20c003608016331e9cf0823015341004f808001cd0800257009741008408001b1113d68800a024b04001415d86400a60801bd700b5508048080009d299be0800c808998004208591400720800e27006c60800202ea7400240807207005f3c80580800c91106cbc804201d520004a0587bc007814203c00e8080a52b008dcc804824d71c00240493bc002a080026b1f87e0801225767c003871228c00220807b9b0037688006080271901b9e4800e0800c950065608532054e4c03e4081a7e500143480080801979004dd4800c02527c0010350afc001e112650000e0800dff04265c809c6c49040046080008b049110804e0e9b8c002008000655ad37c800408001012c3e44802408009a90107348086043838002e049944002c0806f17014ddc8022080085182ae20802a3fac14000218efa8003008000c528ccd8800408b8600032,
  0x803bb901a90480b00800f0b01dc54804608102370009d880900801b830148388036080008305a18c801a0d3a080028091ad07000018815c19d4c0001e0a61f5f00000c8044080007f08f444807208bd480012058f2400700802d9d0019bc81ca82888000067ff6f4001805225c00340a32fc004a95b538000ca8d81000d6040e6c001e48ca080038080df4b002eb880fc0802dd3053420825608001d30156e4800e0800f3163ac88802e33183c003283d718014a0803d43007c9c816203940000580800be9088e90801e08029ab0350c4800c08000d30533dc80060820e190000f080fc07fd58003227d6e401000803161063e948050080493700f04c811a8195c00190080088300726080262291540042c5bd50007e08025d90008d4805e080059903a758800808108430005488034142aa0001e0932ef900000c80420807bc7000d20803e080f8d1003d4c8034,
  0x4f250001c02140800180801693046ff880d222ccec003c0800b2d00612c801a1ec14800180802acd019f48835a08000b5080023904a48d000a080142f000ea0808a6309840008080311903511c80060e035001f07417b0001208003fb073ac4803604aac0009605c6dc00c841054c018408e6d4004a0804465017a58813e0d96e4003a0803f910004388002080022d044c8480160cf9a800142da120000608002e3057e548070080028100c0cc8092625850000a674f0400c80af8ec006407125c001a0801b41009c5081cc080232f04b9788392474e3c000601eef80006086c319000064803a080143300b5f880240803e8700306080060b0bbc00180801505000c248018080b1d3003dbc807808009494de614800c08036370178a480020800aab00e0788048080e3290003f880a60800ae50cf15c8386032480009c9dfe08002803d7580042,
  0x805d17000944803c08ddbbd00002c8006c2f470003a09e40c002a194e980002054afc001c0806b2300326480e608004e190e840807808009710052d080340804577003fd880200801549004528804e080010f3d5cc4803c1872f400645beedc037808879af00003c804a172498007808003b300f8a88286080118d016314803e0804f870028308034051be8003c08457000060800d4f409a3480260baa8800820801499164c94831a0287600030080015d00c580801e17788400040800623009fe4801a08009c77b30b8800408007e187a800804208010b1020544809608020fb002850801408002e72869288052080137b001c74803c08695110000e4800802eb94026408192bb00031c8078080179f00b444803411bc44001e0800d1f001da080604b9f60002602279c002e08002830290e8804a236d9400dc0800c0b6285fc8068080091d0211cc8174080af27006b1480040d0f8c000e,
  0x2d8dd400f008005170f6404833a080222b02d870803e08065a100fe2c82b8080010d0186f482ac01ea54005ab9ae08005201caf4004e089e23f000048801e0a506c000c0804e4f015684801e0248b8001a08bc83f000014802808008293c1cd480500642440004029f4c005411f25c002002a6ac00c60cffb80028080009d01b3188006080b93b00051c80060349e0000c1000035093a98806c0800257011fd08014080831b00138880ee8c2764005a06ea4800e66b73a40010282414001228885800200805623006728805e080c89500489c803208079010007288022d0b1d401f46088b404ae080001108002417704c1001408172e5002be880120801b8301f2ec80280808861002eec800608060ad00028880180802ecd0006488042080398b01fbcc80aa0800e1d1fa1b08006019e74000c032efc019208000fb08004090220e9001c0acd70001e19d88c0020,
  0x256a0008a67c18c008a080076da89d7880720803991003044800a6978c0001a08003c7017e948036020a2000b80802f7d003f30802008001c975913080be080202d001644819a08017ff00604080120f7ad4001e081f6b50001a0800408000c5078828802008038530080d8805810ce480024043920005c02da280054087f6fd000040804e08002690cf9d48052080e545000180802408006df1c531881c40ada50004eac4f2c000a01a400031e080b07d0006e483cca119cc006c08003c76bfacc80240800e7d00366c803810a48c003c087d73100008c80c0037fcc000a51819000240800065080010d119149004a08247a3000584800c0801f510042ac804208001df01475880280806403021f4880180800c730012a880500802507019628808808000d316b5e88002080470501c1a4802a04ba90000658a41c00ca06735000380800af101c5808052387804000e080017f080042501f1c1001e,
  0x5dfc840032087d9050000d0800a08029ed0015fc80140c460c00361e6778000c719e100072080006102591c80480654140076080064d04863080360898d3b000024806c081abe50000b4803e08001610adb9080a879f5e002c4040418004608007570886a480d8080094900afa4818e080489700034080160800e4b007fec803008187c9001ecc806c01e744015e080285b046d20802a286b3400a60800cb301ea808090bd4da000ce230fbc005410013c0016084b4870000308044022108008a97afcc00160800f3102bb788024088320006e08003b3089e4c80460809023006cd880d20802b550028d480c20805d5b007310826e0801369021d4482c408001a508003f500bea5002a0807835015348802c08006a30f9640806635564c007608005b303235880ae08210b300006c809c08000bf081f8480140800d7906283c80780800da308abd480180654a40034019f5c001a069eb00018,
  0x177fdc00707108bc000c314424002c12a6ac007208106af0022b880b20800c2f00189c820a05c91000d808003b300ea0082b80808077004230806e087b6a90000348018086c9a10001dc800c08169b100024480460801f510862e0806e03ccbc004e07e1b8001008086f500aea88036080069d9953ac8086106930004e081cdc5001a54800408f844002608e13fb00002081066f7efc001e0801c8d0b00888104370310004e2705e40060165ab40054180814012c1efaf4002e0804fa500ac9880740806b2d01091080420804b1f008084804602346000360801ca500780c80d83627fc02701c04dc024008000b508001b704c98d001208007ed4d0dc080860801cc901bdc480a6103b480078080207d0bf268800c080015100ae60800e36ec74004090acbc003878df3c0064088454700002481fe082068d0005d0806e0807d030067f480362ac3c8000a,
  0x9f9d000640801471008088801408cb3ed000020800c02088800580801367004908803c08003fd08006df007aa100380803b5f000430811e08051b90012248038080011b156314817a080045d0069b0829e7618740180229a7c002a08004074eb2808008155710000a01b96c00123d7c280044080f60d0002b0812c970288001808f580d00003880d20803fd30074b48028080f7d30025ec800c2e1b7400083692d400a823a014005a3169d801ea0722f402161fcba8014a0b2d3400b02a8e4c003a27156000320f2fcc00460801b4f0014d0800e0804067005084801e03b82800243739f0002a18a9fc003c080463d00206c8012752da00090080009d04f900803008001610431208016083d8ef0001d48006080247900820880b0080009703b228801843a40800d208002e30911ec80720348d0005808002a500672080de0255240044,
  0x4f8cb4002a1342500104081538004e0278cc002208001f7080039702218900140801087009040801008001673277e0802c080464304a788801c080143b0ee4d0806ec1fffc0282080119b00a1b08094080016f0b47f880860801c3d000fbc8058080d4dd0003cc801e08000ad01e3f080440816f1b0002088052080037100cfb4805a08047cb007b30834408122e7000908817808024a10046388080080018d00d0d880126516d4001608068d7000b2880749b8a00001608005c905fc94801208000ef0ea390803c08001e7ab18a880a208001c9009f24800202db30000a09ceac00120215e800085685e80004080035913f6e0808c0802947004b08816809ba3803302dd5f801380819f390001b8802810f8d80002084804f00025c8070080015b0184448036080976f000b88804808002f51605a8802a0804b070004bc803008005094153d4812c1760c4000c10000253cec1c8080080154900323c801c080b46b004d348086,
  0x1ec18004e08007736c9684805ab1037800900802b3d022de8800e02225c006008004fd108e9c801c1f3eb4003c0b535c004202572800200805093014528873e8f1dcc00720800209038a0880de07637c011a08128cb0001e8801e08092f300021480103d1b44000c0800c9d059b8c80662aa7280044339730000411ddc800120800fbb0013a4809c080059915186c809c080010d0800305010c15001e082c3bf00013880600800bb923ed58801808002953e530880060313bc004808223250000e480020f26d800c408064270003c0805c0800a6700176880062eaf44002e080059f0124208054080006119d6288002095520300001481fe01b05800d001ff98023064f10802fe08032cb00b4e480fe37ac000018080dfa3000c50804608005771e4b9c8030080130d003264808a071490000c280000536ceb8801e08088a50043448002701bb800480807cf7013c588022,
  0x3cce40012080011b0800151043321000eb223640084182e3400880811539000b04810208011f500e058800608003010340a48014080c66500046c801e0805281006e48804e167b5402e0080017b0d3164800208759d70000c881c21d950c022808029e300a5d481546d1e44000208002e70296c8806c08000e533754080160bea4c001a080013d0800167232b21007c7bb8380090080058f01f0388024080fa99000a80804492cbe800a0080009d07bdf8802608029a1004aec80540fe74400280800f0b06252c8008080e72f00214c804c08026dd000b4c80240807e470010ec80421b300000120577bc00f608246550003f0808c1f7008002e46107c00aa0da368058e48490c005808010871f746c800e0c55400244d86d080030080016f054af88012080094900387c803e034e38008a0808e8d00035c800a08007130953d0800cc9c2e8003825e84800164d6afc002a,
  0x8007db002ba4800211c3a8003c180ec000180801039066fb0809c091257d000028805403c010000608000fb080017504e46d004e08230e90010288010019d2800b40800d4f23b380805a081c7d100018c803c01fc4400620849add00007080660813b6d00025c80c408000e512f4bc817609c7d001de080016709d73480da1d9660011208007e1b7ab3c82660803457000c7080240806485001e88803a080038f36560480802301a4001209345df00001080520801d99001a04812e0229300006080c3e9009b2c801008018eb0154bc8018080f9a9000444802c080305b004e7c80580801cf30035348014080394d0538cc80de603a48001008000893a6668c04808000610f08e881d0126f9802e0083551500007880c8080015134c2b8805838c808021c3cbac00098795ef00004d3ee28006808007e1002668803c0800cfb0028c08082082656d000e1c804a3cd61800641498200008083ef00046,
  0x599a0004805ba1000ba0802b4f03f3548014551a7c00342a5ba4003c08059b1001c4480300805633000474802a0800bb741ca60812e6d7b6400be0800955003108814408009ad006840805a026c34021608016b50417608080080064906de20807c0305b80074080f3af0005008030beb3a000180573b0000c05f068006a0847af10000b4800c08009a905e7648146760be0004208008bd07776480ee08083e90010808314080050300ca5880ac080010d029100802608367e700008c802a70bc2000ca03102c0006080089f014640803c3c4a880078080092300f8e883360451d4006c0372e40036080804b017178804408025cf002ea0808e080d12d0047348050080ca070001fc80240aa17c002a197d58002a08003a900a3c4805a080a39f00194080ea19a1ac019e01db9001000801d5d00921081ec0801b470039a8800e7010b40012080775d00df28802e,
  0x14a6d8003c6746d00020053050058009a89000300a09b0001285958400062be6600030083d3bd0000c0809c082ec130001f8800e65e13c00d80800751c1fd8c8024a13854004616a0b8006e082a30100097c800602558000dc130f380168066828000225fa8c00480802e5703d304805828e6e4001e080223112082880380365480018024da80042080cfef005e1c800608004c7004238808a05a70400c603b30800b4080ef950006408106080a9eb004a348002075a9004feaaea14004e026bd800be08003f10b8614801208032630291788056080b0cb002834803a031ab8004208050470246b4802a08006a309ba00800e08062d7002fec809484e37c0096764b5000aa08119390001c48012085cf8300002880be080038f00d3a4800e08012410dc480802e08055790008ac80780801c8d005eec801e080017b08002a500dbd9000c,
  0x80103d00172c80100929c23000024800c0809c9d00fa8c802608004930067a08016082b3190004ec802c081ca7d00088c803a108078000c1434f0002c0b3b1fb0000088022080028700789c803c30beec007a080eaf500012880cc080560b0010d08016080b105000474808410bbc40078085596300009c801e080017f078570800c79b858005a080103f10d07c80ae08036cd000c4880560839e6500004480a608004191f9230805c06333801a2059484014c7ad2fc003a0800aab494d78829c0800047080032b0b8cf101122f2d64008c0802383000844808816b6b4003e0800c0b00ec6881480509b8003c0845395000120801a08022a3025bdc80060802ec10033e080300800bf505158080e204a61c005a63d21800380800b1b672c0880360541fc001011bd7c004e0800757009450804a01b80c000c64d56c00040802c09001b0c80320803469012398802208015d70567e4803e039bd80058,
  0x807957000858803c3f47700026080269b008f5c800a0708f0005c080524b018d18806a0807d5900384c80240802beb008d848012c0f8e8006e1d10ac002e08007090033008002c9b4f40028080009501f02c80440801f4901ddf480be0800eb7011e9884089782b8001808004090790c8840e18fb4c00020462c80082080203308e794805608000e917bfd880940802051001470805c0802fab0832e880180800ffb005af8803ccb0770005408023330079d88006293b24000608057d100bd1080280800623d15b0080480800b93019fb0801a08042dd0063ac801e080051100d600800c08006df002a08809008024dd000968803a080015d06681c805622a638000a080207701a30480380c2224004c0f23dc004e503df0001408004a900f818800a0804a1d00a3ec80380807edf00034c835a870d10005a081fcd50000bc800c055034013c0883a7d00012c8014042b6c00e4481d8401bc,
  0x81dbf30000848012080229103b88080323985b4001e08000a708000df06e961000a213fcc00140484cc003a0320d0003608024a102a65480f80800397005fb4806c0800af16ad96c80220800427006ca8807a08003fd0800445011cfd0180080b58d009d4c850408026c9002c8481b418ec04003208fc90000408000b508000c705b2d900300800fd94adeb8803606c12c00060800ed1050af0802c04c8e8001c851e8000120a1694000808436a900018480662a2d8000d208089110003d48004080122302661c8006080023308003cb018769001e08169330000b480a2080044f08006a30034990026071c14006c215914007c0800b5d2f6ae4803e5a553000a6084c0ff0001a480180800c9501d07c803802f65c00b8080187d000b94803c08006492ad1648018080035f00c93c8020080173301dd1c804804f1bc006c08026830090ec87020811ce30013008154077f580014c19a90001e08000c508a45480364522180040,
  0x51addc010a08029f3072310819808121af0003a082ee34747c004e1ade98000c0803ec5000890804c080f20f000af8805a55fe6c01c4080373f00664481c00838d9d0000fc80020868b09000028804008055b70002b8804a0808e1f0024dc801e08005f30063e880160800cc73592ec80c80664cc002208003a183bc9880420800c41004614806e08008230af9d8801c08000c10bac9080144cd4c8000aa883dc0024082c52d00008480240801f97062994805a15c750005a656634007a08019510040e880d8151868000c0800287033c20801c080033d027828801e080006b02a62480e6b214e001d20802e19000ad482f41b8d0c00200402740060558ca400040480cc004408032ed00242c8220125c4c016208024f50072c0808c08016a9001c188024090c200028c34ef0000e080416b00565c805a01d3c0007804fb100064080027700f2288014349be0005e,
  0x8037070005a880242fa710007206e6bc0082080026b0180a88014b61b00004608331250002c4809c40bc6c00fe080f7730001c0801c08000610800097085ff9001e0800a4908eca480620629a8000c0456d0004c080102b025638805c08072a3003020819208003fd0aeb2c81740c3704001008013eb0042cc80360800d13101e38805a086f940032057eb0003a0800d2b2bd574802406a404001a0800557009e0080720800593c08a2c80d8baa154014ea4e8f0014008007ed09d8b080160869de100003c80300800d3d0a57d4804807a79c00361048f800fe080083f00b5fc81363400e002461f75d400de080143b040008802a08055c90026dc802c0800a3d04831c8036b31700006608aba3900002c80fa080df670078c08090031860001a03a81c001841e294004615b610000e0800655027e2c804627685800f002fdd8002601d3bc001c,
  0x801343003b8c8052083c52f0000488080080025f89b478804c08004552314b080f6080173314c1cc80264e22b80030b74148001c0801073090660803c080387102afd8805603eb5400ae080047f00392080420975740006582230005213e3fc000808b23eb000014804e0886c0005219ad84011a1a0c58070a04c42c000408029e9001f5c806e1f7f500036311b94002884c03c0006080014b03dcc88006833a0c018c08018df04590c800210f100000a3ff1d4002608002810065e08040080083300c36080082b4110002e080018d08001f7019ced006e04022800480804d6b004858803c4408900004080a29b000318803c083cc370001508062d60b740010110d8400de0804b1300d890802a08022bd00fda480383c820400060800a8500ca6080dc067e780254082a743000c8083f012cee000060aaa2c001080f7b4000e,
  0x57586c000a183780003608006070d655480a208005db0130b08002080092f0ae854808a055898001608582fb0002c4807e081966f0004508002082dfc00520800ed50023b8802a12c5f40006080184900b658801808004eb0150a880541234b0009020ccd000501375d002a00803a510004d0857c0800281007bc880a2080004743501c802a151be0003a0803517000ec480140802c570212b4800a0800f53009e70808a08d982f000054800e0388c00052132b4c000608002931f8ab0801815f420004408017e10026a880300839df30003e8802808018d904af888020080e369001118800a1f704c0056020138007c0303300026112cf40048083fccb000214802867692c0030080553901020c80a80831c0d00048c8042b61ff0006c0526c800300fa2a80018028458072e08e20f100002c800a0eecf8000602f424002a08002d7c8584880b6,
  0xbb1e34000603851800220800269932e14800808008e10029148012097ea0006c0800f17004d78811408c934900002081c0080025f008fa0809c14c718007a0803145014f3c80a808025e1007b44800c04f22c00163061e000200ac5e0001c1ece5800c808001bb08003a900c27900b4080f1210001d0808a090729d0000148118080037707fecc805c0807303002b9c80280805dfd0007ec8020080169f2c2cf4804608006f102b9c880260818f490009a4804e080059f01e1908016081eafd0006fc802608000a70ee3b8805401beb000900210d001da08005db0cbca4808208c8f89000048802a9b403c00121ee340003809276a30000108118080002508004b114ec21001e080238f006864803c0514ec02ea18c8080376080006d08000c5024fcd00305f268c006008015c104fd64800e0742f0001847e0c0001618dbb400069386b800320810e710000dc807c0b2374003608062d70266408056,
  0x80011506222c800e0a3325b000010804609885db00000c80060e5fc80002082d14b00008c801208020ef0061f0804808000d308002e7068b010138031810031e0220c4005a08000ef0267a0801c08035bf000798802408075fb00642080424fe78c00365949f000060800097080028d028bcd003e0800175080055d014be9001204dc74000a08001af0800239030b110036080efb30000fc80a802a0fc000c08181f10003cc80bc212ecc001603af38002c08000c70361608022072cb400200800115031dec803a023628003c3f63f000665a70ec004e080008908000b3071299002a08015bb00a3bc8054b31fcc006e09d6c4500001080b808002514c3f80802a082635f0002f4802c080804b005bac802e04b3780036208b0c00b4080524b0009b481940be51c00de08006b900a1c0801c089f7370000188102b070fc02705029bc004e080290300307881f2080701901d6dc80180800c31002dcc80501bf94c0078,
  0x804f09000c30800803a100002a0800a7b9d35dc805a0390f8000c1a00200064d1e8480044c1129000c609530c0052080155f000d20819ad7fd3400ea08035d50008f8801c11df600030080004f03264080902062e0004a0800565342d34802e088fdaf000030803603df7401ee8ccfc802e0080279b001c38816201f6d4003201b880005801a310000e0801229011f9c801e082715d0000e880247af8f00036080035500815c803a873870008a0800a9f01a9dc806608055630003f080a803a3e0010e81f54c022e0800223091db880020801f99025684803a9b20b00014021fb800061bc9c40018080b76d00086c8028085da8b00027c800c027024001417ac8c0012080b0470004b8802a961cac00a0079914025a08001eb04e71082460803fe9004174807c08007bb05d57c80a20805ca7007f08800205da54004c,
  0x8490803b2081248b000f24804208000972c3850824e0803cc0012083d3990000b0800408143c9001cf880aa0808c470004ac800c0812671001754800a0810480038757498000cb62a8000be138294008c080963b009a848028bac5c400062b69b0001a5260b4003602893000040824fbb0000d8803c0802c39003510803c077388002a08008210094ec802c0801625009d24802208001bb08003a102287900020cb1ac007802956400100554c40026080285b003028802ec944ac006c097684500000c805c07d9bc0040080031d008394863208014e7001918810808000c10d6a68825001c90800180337f800500802f410055b8803a0873ccf0000fc80ce02bfd80010080ce7b0003d8802c0b64d0004c0804e17038cb88014080074f049150801008013450013b08012a02b4c00568fe360000608003cb08006fd004205000c0e6fd4005880a78c001e,
  0x8045a3000514801c3840cc0018080326b021ef480660800251d46f2880320ee15c00400800f9515ae9c80360800397005a48809c080cb09001140802a080010106d1dc8026d3562000040801d41007f9880980d41c8002e021da400140867c6f000104800c084ae850000748006649fc0005408097c30019a8800c711b800082080006d127eb4804eb83320000c309b5800300936295000018800c1391d001020807d0300093c8032080009508003df0a2459001c080016f021390806608048f701536c8690080875b00180c827e08009710f84f880641ffe000002274724001060dc8c000204d648005808000a7018cd8800e080c2cf001ab480340800ae700147c80241b588c0002081ceb500009880520807e05000c24801a0802821045880808a066c5c007808112250016ac804081a2240002995bb8002808001af026b0880800803701000818807e08003d732640480280803ff10234cc8212,
  0x9e0500034451c3800060800137080076101584d00a40800283009f1c80ee080094d00349880603bda6800a445fe9000300800a9757d4b0801e05c0bc005a080009d0474a0801c186af800387bc7b8004289b714008e08029c3003d9881e2083553100004c804c0800ab50042cc84860800d3f01863081b008010c90bc7f08068080052fc34c008040080077901ff80806808114dd00013080160804b0b02bfa4806c0801b31000d2c801208100730016088050be1ab8005a080b2fd000adc804e0b9a3800420d8b8c004e022b58002401fdf000062547ec004011040c000e080045d0e8678801e0801cf90033c480120803cdf0015688082b2212c0080080078b08833c800a0800a4900c6f0805c01c6d8001608034ff03204c80960810957000300803e08040bd00214c802e08005930057a8813ea423bc0038080080f16d0d480720802d89014b8884f808003f50068d882346c26000042,
  0x80869900347c80040800d130012b4803e066f580034228db0000c080d0810011b88012081948f00096c8092130eb0028685ad3c00da0251f0004c0802527006438801e08000bf0390848150080002f08000a79c141d0062026218004c081cdad000ae080200b59a0004608000890800139030d2d003c0803aeb00920480680c8fcc02c408039bb05c084804c08559390000cc801a0a04877000008804c080009708000c5019e61001e080815f00d7dc81860801e0b05ec6882100d7e98001408033ad0005908016081500b000c6c8014b9765c0054022b94006002b69c00900804fb702332c81de08007f7002a78801a0802bbd04e9ec802e080074b48bb988014080098f0143008024088ce8005e4c1334009074b73403080982f4005829f91c001208006830443b880480805d670005b88044080536300cee08064080397d054df881a40197d000980991c630000208136080139f001254801a0d9f000018,
  0x80124121021c80140800f53001eec801617c3e80012136b6c003c031aac00a4080055d249d1c80660800e590cc6e880762d5ed40026a28b900052080006707a1248102080259700142880540341a0000608033cb00300c80aa0804e8b001cc0809a080028300d26c8050080046308007370064850004090b1c007a08010c10108b081600800b892fabd084fe080013d0106bc801208010690352b0800644970c002603d5c8000c5bf52000640a86a80006084528300003c80268dd180008420eb0800781524f800587fc2a8002a0796440002021680019c08000df02b3c8803208440d500004c806a4df490002a0801f6702aad480560695300018057820002e08000e599b67c805c08024cb0190b48096069be0006c54a568029e080078d0fc0fc8060080010f00d1dc80741aaf7c00fa267a5002a2080e02700010c80720837bd30001a88006,
  0xebf5c002008006df007054800608009ef0e7ef0804e08000ef0da27c8054d3c6e400422e57b804121603140198080023b00ba3c816e08c49270000188006090ccc006e6d0c900012081b42b00182c800615056000404c422000560800269006904802410c8f4001208011d700b4088004cc00c00002740f8c00367131b0005e080037372daf4801409aa8c00600434fc01442243ec00dc03b16c002a080201b0023588036bb6eb4000e0809f2300f1f080a0037290004410af68001608002ef66fd5c805c081aff500065c806c080210d08fbe4809c08004e1050c5480484d4f2c01fe1cabd8040e08014e7000b0c804cb505fc001208018eb000f30800633a584006e034c280046c3ab3c001e0804937009b4080600801aff046380800601ed5c00200808d9b0034ac80ac0819bfb0006e4800e0800f07009bc0800a,
  0x81a0cf00037c801ca65dd40030704a540032080008b0eaec0801c8f74c800064b1224000608158ad0000f0807a25a0cc007e0846e2b000200807c0802051144bb8805c263ab0023830000038836e080082320d0000a08092c501020c80080805945029fbc8040089defd000024801408001e70800409013e7540160800db702ec08800808002ef21f208800c0273b0008a370574006a080109300e388804808000470511f880080800515b563a880240802e850444e0802e080033d01901480e620d3e80076039894007208c182500001881560800f31014ea484200811d2500218480540812f35000b1c80323b3cf00006279c14009601e5c8003a6505d400360805083000d0881f207ee64004a24ad200030085ff1500010080780a2bb05000010802e2f5be4000e0804f19000658805208031d50058a4800e08026050005d8801e080052f004ce4802a08008ad057d78809a388f2c006c,
  0x80032909a1a081583cc65005680801c130011a0802c080015b013c78801c071f70005c0800a5700260880280800617012ca8801a0ae8ec004282b4d0007c08029d70272588006031be4000e1c3910000c0860d80052095d09d00000c804408004e1003c6480040800925a8cbc48026c57518003a1f827c0036a1a85800787ae1280038ab8e4800ae081da9d0001c482c40798a40198afd8cc027001a41c0288466924009c409bac005a081ae270003688010080089b018138801202bfbc0006114768004808004d50091c8804808005270033d880064b57fc00140b15fc001608013bb051978801211d084002a2bd2200008080378d0530f080100800727088050804e080006b0800269029fad001201c2f0002a08112130008c4801421d724004e0ccad8008408fb4cb000010806c08002c5006bf8805e26ee6c06e0,
  0x80c59b00022c8358049f2c005c02d2bc0004081cc5b00159c802c03215c000a081085f0013088002080570100080c804e080055d011888802e74dad400360805d6d006fc080020807af5001324801e08024dd0b1f8080040204480024114090062cc51908003c5216600036080010d36dbdc800457117c00382813fc006a08001c112b17880780800829001e78806644a324000208012b9001318801c08005d500dd10800208f27df00001c80360b8e400046080074b00a02c8054042a8c001208134b70007f8806c16d79000d2098032300000c81821462d800240222e000280672f00032050924004608252cb0001e08062080332f0006dc804647db70003c7402380014080013900c8b08010028290006208096310015ac80480655e4016608b5f0003801b740006008006a10029808040080004308003710e4001013a080189b000a6c8076,
  0x800b3f00c29480ba08008e1064fc8801408024d700c62080640808cdd0073c880bc597be000480800f6723a050800a1794cc000201ffd800ca059f04000602578800980801d3f10ecc880840800ddb025ea08076c8a3cc00480800abd0027b48068080be15001a0c819208001333a1330839c78ccc800240801b470135108022dc281c008a0800b151cfd88801403145000e40800fef000f2880583b2ae8006e0803b9f0013fc818608076df000350804008140e9000ed08024097878002a080975b00102c80481c326c00303c34bc002008002590253ac802a08277070001d0800a080050b1af274801203c648001406c31000520800b9b09cf248026bc8ee0000a08062db0007d48038080527300d2ec805e2042a001c40803f3700e04880a0081e1bb00148882b2032c7c0234080240b00081c800e080012508001750250f100060806ceb001c948016080061118a8a88036080dfb700033c8044,
  0x9a6388004202d3ac002a094270008276191c00260800acf4c45008012adc90c000601da7000a808424f3000080807604d10c00661f96380152081f33f0006a480461e0f78030c08000110f6180844008005d53a4e0080240f7718000a08356e90000fc80600800167044a84805c0815dbd00022c80761e03c00002339644004c10662c002008743c5000064800a0806899006450800c0801b2f003558803e0629a4000608046e50005f0805408006fb008e788004080239500cf00802a433cbc006c080dc0d000684807a675520001e080121f002a1c804603031800545040900056dbff4c001c08015972a1bfc800201ca9800220801acf0084cc80b0080055d0565cc801c080b659000f5480321598d8002a0801f9d006cac80780802a970253b480220e0340000e0800d8b07e65c802e08001b708002a1014b090042080016f230e7480e008017d500359c8064,
  0x800dd30017b0800a17e0a400020800469003f9880360800a93002ac4800608000c70206c081620801aa7013aa4854425ddcc00020c1e1000040805c4700a518800608019330bb8fc80ba8c02f8000c0800e8702307080382bee60002e0806265002d2480e608005b30a22a8815a180000da89ef4c0120800fb562202081a03596e00028173610000e1122d40088169c74004408030df000644804640df700008575300008a0801c3d06b494800a2b22b80072036e4c00260801271002a08800c0802a01005270802429afc8002a080d6a5000b5481ea98652002d20801a0313f3cc84de08018671d4240803208432b900045480040800943cb02ec802a34e60000080803ba500c830808a0800d8502cfec800402ac84004a08641690000408004080bd41008fb880500812cf1000e78802e080368f00969c806808006a302758c803005404c0016063d20004e080031d042c0c800e,
  0x25c6800143d3c6000d02be9c0013e0663b4017611ab7803e450b8b0007008015c11c2270802402d58800ba08a2475000024801e080048b00b7d8802c0c8360001e080018d01966c80720803e2f01ccc0804c0857c110001c8801829a6d8005037f6e800160236c400380800f0b04c004805e0806d27001980803c080001d0cb9b8810a0818b9f0007e48094355ddc000e0800fa10076d081ae031dac016ad6d78000b40800757044d38802e0802ecd00083480c805cb34001608004ff007b00800808110b10016d08028100000d080006b5d606102c60b74e403003e9df40004080040f06495c80260800b510017c0803c0800fa7004ee8805429e3600004080038f79c578800c08000890800313056b81006e080061f002d14803428cb540006080aa3b0037b080600800a858574f0811cbca8c80034080015b0fa7d080481f62c0000c08ca8a1000018802418ff600008,
  0x80119b13e044807008017d500f654804a08001d33b07e880820802cff02093481c8080346d01a7fc800858808c0016055ed8001408003013bdee0801823fcf0003c180001355329880304e6598004c080009708002930eb08100320b587c004008008f5001fbc80320800a1319bf288010080076d1315f880fe0269ec00a8588a04005e0800119015e70800e0833e4070e562ee8001008049ab00c0a8803c0803263022ec08030085065d00012080360803c6b00528c801208000d30ad7f0801401b5080046080062302dec480620800049058378802212d494001a02a1600018024fb000e40805d0b00101880a20800ddb0021dc802a0804f7b000470801e15058c00820800b1b0059708014081d7eb0005f8801c080009715cd50800808020e300e060801808032b300161080060800e4b0028dc803a081929b0003f0802a030174006808001510d1d5c81500dab9c0046082183f0001e0800c0890b800c0,
  0x8001b11222f8840a8183fc00542511ac004808016690713cc8012080167512a3e880406e335800600820c4b000108803c080010f81f2a0804211292c004208000e90800239012b890020080353b01c55880240810c3300277080280315c00036bee15c002a54d200005008009d9038060805e033b4c00fc080253d01593c804a08001af00a8088046090f9f100002480140c04e09000004806408966dd0000e480268fbf70001008bee910000308366081106900197481920801fe1001a4080447baec8019608009fd00237c81980369cc0014461efc004e08134bf00011880280800035048828805c08004690056f0808a1ba594007c02588400080801ec5005c74801208222d3000230802a0800eb700cf7c805a08002873315b8804e0800cc7005b54805a16fe68004608000b502385c805a082ed8003c0804d8d003840801808009c7117db0802c071d880006cf00ec001808054d10006d48078,
  0x80a12f00952c80120891f80012080193325961c80220801d4103da70800e432f94000ad71f00000e08005b30205dc80a005e38c007e0801aad000b58802a080038b237d14807a08000ad0bcba0806c0c5dc801c201ac0c002a08243130000d08060092ed0004077aa5001521cd82401ae67af7000960801b3114391c802a0804511001a1080240548b8003e059ac402160800cb91ce70080180989235000010801036c9900054087f619000108801e65553c0084343dac0098080029301267c800a081802b000a80808a08026690007bc801e080377f0020d080180800d3f1f1400803c0804831003fa8802608105cd000124804608fb59100003080420823d8300057c80920382b8008256a03c00fe08002ab22557880540269600076089f1f900003c8012207d50004228029c0068059e3c0088080080f29a00c82ba08017ff000a58800661c0b40052,
  0x800035080013d199f51002408027e3000d3880440ca6a0001c0800977014028804a4add040058080a10b000714803e072158002e35b614000e78e1b0003a08aa54900008480120800d2b01f248804a08023530236fc80d21eefe0018408018f50103f882e41a3c3000280800f7f158ac0801e080526100090c80380c6544003408016750b73cc81860931200036080694f00b094804208086d7000870809e080025701898c808e081fb7d000078810e08bd2cf00003c808a52b0a8005605ce3c002e0385e0003608063d9004b9c802c080236b02f54c8082026aa800320800f43006c7c800c05ef240016244e30003e160984000a2c7c600038a2d91000a2080ac390005a4800c0ed064005e08166af002d488020080002f105f68800c08008530028c0827409166800ae0800bb901716c822a16b628029e41fd240180cdc3ec004808047510078fc8050,
  0x282e8800500803f91007958801608103210027b480e402e104000603625800200800fd91975a88046053fac003002d75c003609b100008a0801a8902961c8032081d3dd0000c8805e0801c450018cc82de08100a3000f7080040800859003d3880980800dc70013e8809c081156300082080be08020fb0023dc803c084f9d30001a48026288220003c10f438002858ff38008408002ef04cef08078080036d615120803602811c00780a3164034e867b58000e044f14003c080b71300040c8006082e3cd0002f8802808003d77031b8800c080156707dca0800202021c00360a3d1b70000108024d6dae800469c01ec000608224810004b080200800fef017d7080820800557002d0c8174080023301c10483600800ceb0080f480aa91a090028208011e700457481e00800b470023b4803a0289f800500802c410040e88046080092300188480025eb7a8001808000bf020e888004,
  0x289d48001603e78400060c0120001808000b3038a30800808019db000da0801c08001a5207588810e08001255a3e94803c0808eab00a5b4803608010a32b55b8802408004d503dc2081fe08005f313589484ee08283e70002d8803408030850004e0802608413fb00012480be0800f0d522198805617697400b408023c900a0ac8004082b1770004d48044173e64000c0ac45c00a809f61400a05329ec002608020c5049b408052080493d0060cc8044100564001608002575f3e08804a080037101c6dc800a057cc0003c20a85800180802e7f00079880b609932c00340d5954010e031b1800083a1c18010208012c100836c802a0800b292b73c080ee08016e1001a1c82720800ad9003680806a58dd9c00f808047a50005fc80d808162df000224819e08002bd945e50803c0801edd000c98802e080273700fa5c80900801eef085ecc80ae214980009e06692c000a081e6710000f080fc,
  0x294d800120800305448e3c80080800f0b0038d4800c1c620400340802ff503c6b48044081eff70011bc80ee08017cb010b608084045b28014c0849477000040833408007731b337880025b4c5400360803b1b018988807008007e1005f288018128538001e1cf38c007208004ff080085f004249001e0802add0023ac800c080002908000a34ef62500140800119080043f024b6d001c0867eb5000084803c08002773e471480480804b490026ac8020080bb1f006f1c80341d58fc0030487cd4002632a898003c4169f0001e03334c00700800aed210b7c83e60aaac804fe09466c006404e9cc004a0802e3f008c30802808112cf0001208014a98778002a1095f400f009f01c001208013d5039fa080100800053036c00801e02586c00140801b3b0c6b5480541408dc001208278a5000190800a1e5c94000c080040700e334803008009fd00297c8048060bdc00060753d80068,
  0x8000b508000ef0518b1029208022090824f4811401f854012c08075e50066548120080055103369c802608000c5168dc080160a1b08700000c801a147e600024834ef8009604174c002208021b502746880c8944758006408086b70069308068024580012c02411800d0080311900a75880c608a6fc001a4b816800b402d7a0003603b714006a080395b01f620801a0801855000d34812a0800c91001578803808005991a2168804223d9bc0154080565d003e9480ae0a71600012081b6cb00011480480800a6325e9e4800608008690259e0800e0801a1706574c801e080684b0005f882747861e0021e19088c002208f735d00006080240805dd7008268803808010f3002fa8804002c2c8005004772800060800d2d00814c8138062dec005a08099f100eeb884740804ea100d8b0801008004b135919080424a418c001a08000491ede58804638ea640012d972980018,
  0x2549400024083b51b00007880680806cc7002ee88010080011535ea5880300800821082ab8800c080a9a30011d0807808009ef544f2080a21236240140085c3400780f57f4003c0590d40034080166914d684800608000a3305700801e0804897022e84800c41a77400380801541036e8c808815a0d4007406f02c004687ebc8020a0801d9f00108c817a08000b305997080080803059085d208052118cbc00685075740072c30f88002408008334a0c008696080e915001edc8022080097702c670800808008f9006f808094be94e8000c23874000062c5aac0014bfa6f400062b790000102000003d3b4e08032023dd40004080571300b0c480c6080358d004c38805a0807ba9004cec80e619437800a203836c000a0801a8701ab50800874f30000700571e0007e571d0400300d5b34004a11da70001c083761b0000788104,
  0x29ec8002c0800ed50a59e0807c0800713202c08802c0d07b00238080022d16b660800c082c76b0004c880483c3168001e887c94001811e5fc0038084c42100010c802403587c00543655cc004c08021e90b0b44801e0423d80062081007300158c802208008e10076b0806008012230051f084b008000bf08000e503663100d80386400024080004708000530ca6990014594110005a08167410001f480040c54b4006e08003a1033d48803c5c494000722db15c0018080a8fd0001648094080153d16ca4c805a080045d00ad7080c008010f1511230811a08021d700579c80c8080258d00273480360802b970059e0805e53b4c400080e7a04000c1a83ac00760802f810024908008ce80c0001e080e7fb0002fc8004089214008c04714c05d4a0839c001a2555f800360800ae5401af4800a0800d8b0027a8804202358c00449c6a3c011a086f41f0000288004,
  0x800d130015f8806c080006708002f5147081000a15d86c00263cec20002e118d4c005a0805c89002f708008082a02f000200809c0805209024c688006080025f02831c801e02608000280800e1d065c108078080064d01b840800807a750002408006d30129b88060081a975000b7880a0302ec8036e31b14c002a08017cb05220880223e74ec01041186ac001009a0a4001a06f3880054020590005a0800f43000f4c8058080008908000a3024205002681ca4000180925b1300001080900800e4b0020f0804c090715f000048800608dd63900003c805008008f90178cc82320807c8b001ea8800c082008d000150806c080d1c30025988026080e34d0001cc807c080383300f2f4802c080094f90dacc8034080090704455c8012080143b0218108068080158f00176080102a9840003c080032b00847880a40800b890cb000820a08001b7ce5c7c81f201ebd800c608000fb080055d012d55000a0802bfd006b58806cc96e70000c,
  0x800043b51154802608005f30063408042087d3c000c08000a7080025f022b150022564de0000e1b3a9c005a08000d308000e90143f1041e0804c3300702c84520800d87009250800408396e90003a8807e080103d21029480240805b2b002a54801a080031d06905080461764fc000208034c900c16080a80826617000230804602b944002a0800097031f5080381a8d0000060854a4002e080051514a0788014c024700058080ba6500a4408038080021d22d63080401313d0000209881eb000014800a0805683000d9880081e89380006686cd400940852ed7000084805a080076d0306c0822e6d124406844c568400200803dc9045d9480184ea2ec002e080433900b310809008006c52cb470802403658800022b85bc002a0803899005210806c08000c159e718801608003a101e95480180800755001f44800e047380003c03fc68004e080024b00966480180801bf700082c800424cc2401ee,
  0x800ac100d818804417f510002e0341c40012081aec10001b0803008004070c0b7080304fb750013208009a90036cc802c69d324007e0805d5b027688806a4cda9c000e08001fd2afcc8802408026f506b9e0800cc3e378001e071b940028080026b03a3ec800808002e30107d48082ae0c180044083ad8d000160805208004cd0031ec807a08067ab002e5880961df044006a059508001e08007db00384c801a080a693000358804602eecc0042049458010e42a73404bc080016f401acc8002081ed8d00011080fa0841c0500057c803252aa28003008016f70a6e08806c065720003017aa40008208023bf002d54803201b038000a410f4c007a083543b00055080180800dff00376080f4069be801948a35b0000a0a985400128792b8006802b1c80024080ddf500014080220800b5d07a55c8018329f34000208037ab00a2f8805e,
  0x8004bd0223f880020f74d4005206c5d00006080230b063d448096020f580012080146f0a662c803e0c3578001c0801fff0d86c080740801843250438815c080008b02b42080649b419800080895fb1000028801e6a345c00ac08002ef11b3ec800204f21000a008064090087908006080018d0167c48018c4a604003c03f9fc00ba217cf803e0285f68006a080159b001254803c17886c00200803e2900427c80120801c55007388806a08232c700015c812012894c004409ba9f7000014804e080077902e0a080060a306c0022080569b000450800c08000492876e880720c249c004e211278007e0325a400140334540018045884003c93199c000c0deaac0076080010d0234788012080187f00092480a4b20e34007c11f3c402d6019f9801be02202400840806ef900df7c80300986b1b00001480904936cc02fe,
  0x8003b9c0533080245d8a98007e7701940130080014b02cf3481ce13af10005c87ce9801240e7c30007e3fdfa4005c4d521c0076928290008c080009d03e91881660804b770316bc812608000fb11e6e08084081bbd7000108805404ee7000061103f400600801f011850c480080c9dc21000004811415e89c003c268f64009005401c001e080050900aef8805208001a3010194804a0482e000eaca99f404f20800ef9038b88809408018770e364080300801997000960802a08042970018548026086f29900014080665b9edc00120800d3d149330803c080011b01bd28803c080080fc976608160080015108006bb0115e1000834e6d0001c08002e7029b68802a080001f0994bc8050080486b00a0dc8004080101f2b25ac80140803b2d00d8bc8046080c895000e5880182904d8000c069d2002c014ae20027c0800199338f38828e08099910001b480424ef7780028,
  0x56ff3c00a608002f9160968804806c618001259ce8c0020bc5abc000608003050069888042080010d04cb04801c08004a90b6d6c809e11d640000427b1d800422c3274001208189c10021f08014053b48000c029b30003008000432d5bf0802a080b03f000e9c80465550f0003e08010b1012c44807e088c6c5000068814e8903c40006716d90002c0803e57004e288070100d2802f608041bf0070b480340800e5700b1b48632086b00000a02d7bc001e3cde30001e08027950012848008084334000c21fdcc003608074b100026080240800a97329df8803408001d3080028104b3910014089758007e080013d07db6c80160800d1f0196e08036080143b0373bc80060800481227838805a01f82400300802bcd00395480480801591008304803025b42c003801a104004ebd33f8005221f48c00080802c77019ebc801201b5800048,
  0xa629400180800b3f001d54803418ea0c00080800cf7003934800c164b1c001608006f70800a13001ff9003c080064d07d1308026599f5c003cc2962400460800a8b0178e0803e02a07400a808026c300152c814e0800841004f6880c20831327000164801e0800b7b001a0885f208011c5003f0c8014056054001208017f507170880524b657c000208033470139a0805ac76dec001e080187d003a30803c0a73d2b000008805a080064925f3548012080007f3774e080ac0226380002064bbc00b40897ce70000ec807c080986b00912c801e080fc9b000be8801e0278640006083520002c08028f7002b18802e537d8c00180800c890299c4803e080240b002a80801c0800071033c18801a0c090cd00000480a6a26048000c08095b70003f0809c021fd801320e349c015e08023510006c8810cd53240054c0d0e48001a0802da9006514802208030fd046e30803622af1c0020,
  0x85e1dd00006080201e78a00070153f00005a0877db9000084805a08e9b2500001884a40809c11001770807a08a0855000034800c080039709f734800a08005db024030803808020fb0f8d40800a0800ec33ed6cc80080bda1c0046138690005c1c7668000c080531d007340800606cecc00d25d58f002821f74bc016284aef8001877b6a8000c020f80000c08003f1021328805a474e44001015b5ec003208005570218b0800c080553900b518802210617c003608000b5043a288066080005902a954803008145df002fdc81ce08000ad055aa08234085a5b70000a8815c1a118001560800fe952f2cc83c0d5432c002c0c78c4002804a2bc000e077990001608000c508000f14b8bbd003008157490008f480200702d40018085b8a9000034800c08004815bae648046958530005c4cdba8001e06ae9400d2548a68009670e934000c,
  0x8002e7021b1c838008001990fe5f4805a034e1000043253080006a5f42c00a405302c003a080002f5dfa20801408e0acb00002880b20800d8b0e99f4802008004c141bc8480220800da34ec210801408006fd03a23881204eea680436080a93700a884800e0801297119060800408025b10011e8800e080023301109c800a08008db0027a88078080159b0016988230c9177801200805d3d024298809a0801073003eac800608002e3aef58880b40ba630008c034f580016080188f0009cc80062be7e000980805ad3002350800c0818aff0022588034080010108001c10f9811000e0808365000574803c080018d37179480040802e0d058164800804d4a400e402db14001e080524b00448080dc08006171365d8801e080127319f8e4804a0860d4f0000f880345b74f00078080166f03cea0810a08b305900001482160800a3102296080e2084fef10001a48018080035f080055100caa500060803a1300096080c00800c83381f60803c4fe1080024,
  0x186fb000723c64c4029a1047c8001608106d90043448018080010d080023305badd002c0801b6b0009ac80048414ac001e088c95d0000c0800c0806b110013f880360810f690000fc8084128bbc0014c0f1ac0052080055d0106688246593d5401ca148af800823200ac02a60800ce500aed88032024fa4000aa89300003602a48c000e08002f90072088010123e88000e349f9c00360ae3b0002a1fd0a4002e0839a0006608006f1003f2480a80800655008e4481ac0800665781c7c80040805a01008ab480aa04d6b0000c5403e800541d527002625cf664001e08084f70074d0802008ef20f0000508264736d6801de08000c70800337015505002001c234009401f11c001e044868008608036d1000544801e08008530046608004080009d08000e3021df9003660ed24001a0807925003a18806a03d6a400ce080031d00a0788052,
  0xae2ee400101bfe64003c0800eb95488bc8020080326b003854809a0809145000540809015e520001a080327b04d9fc800a08724e70001c88036080457f008004803c01f8fc001e0341880060080032908004e1008fb9003c0802a8904c080801e16dcac004433e404005a0801537000ad882ce086970f0001a4800e080850d0005b080b80496200270733800001e10a7e4010408039830006d48042080011b42b5b8800a4a9f04004808005ad021f0c800c0cdc8c002a65af480030539fb8005a6639fc00560301a8004809c9c80090081dc6b000bf8801e08043bd002bf4800a04c998001a26d8ec003015dc6c00160bb3c800663a4304030e0967400484080002f3da65880480806227022ff88002c7e7940022044220000e0811bd50005fc804c094ebe3000024800204d2d8001e773c740040146f34000e,
  0x84ad19000264800608000c10ca488800eba7bdc001008001c100aecc803608016070025b0804810ab20007408023a700089880ee02de64001a080039707f618803002c13800460801709000c9c804248463800907b80e800bc37da20007c035ec8012608064c7009f0c83ec0801d3900173c80160ad20800b40800a13049cb0815e08000d301eb3c806a0d74600020145660008e0801ab100f87c8044080022d064dbc802e0800071d23720800cdb940800320800f6b01322c800c0265f400520801da70c8dd88096080010708001c9067075004a0800f43006328803c0809203000c1081740800b150114b880126d106c007c0802fed004b6c802408001b77aed9480180801fff001a34802a871560006e080cab500046c80a00800d55206634857e024ba801b604c15c0042a7a908002e02556c00305dd6ec001e0807a9f0007e0800e08003df37a864800c080006b08000a767c1bd0030,
  0x81a80d00051c800c0a2c84003007bb6400ce08006173cd060800408a1ffb00001880ce9095cc008e08005bf18f7e080bc10eae8005a0e8624001683c778009008002dd020958805a7cdb4400560800d2d0ed058801c084c9f90000308006ac0644002408047cb004ca4805408005f3043d048168043e6c00506d49840144258efc0126081565b0001d08132040f6c022885631c001e8ad5e00028080114704c770800c049de8000c08003fb007fe0806808000610502708016080153704167c8048080205f14fe5c8042080142f00fdb08066243a74007208002d7080031d00c2a1019e08073e70003cc8068083edd900046c800aa9b600001e6082d400420800d810036c0800e3bfd4c001208016cf03f700803017c4e004500800469b1b80081c8080dcbd00017080060807efb00e624804c14afb4009608001b11591e0809e0800a7b001e1c80160871adf000078802a,
  0x8449050000f0801e080ae8f00648c805008001f30dfdcc80a2080403100b8f0803409d578d000018800e05f50c007e15f61000ba0591dc00223295f800180810a83002988809c08001cd0331b0803c0815f430024a881520800871065f9c800612a378000408001d308003c701710100087998700004080094902e7888054080f25700054082de736eec0288080094f001d2480f408005b3023ea4803c080018500af5c80300800b4702dbc480120800469011fd08008109d80002e22e3e40006086933b000168800c028e000044417f080078080009d080057703a7c90058851928003608002233b114480380800b9300a54c80040800b2d005e8c80ec094869900001c8118080001f11f40c8282357e88004a0800e950147a4801e08013c3015da8803008005fb071ac8800601f864002e08065a100075080600800209cea270828a082a9910000648012080152501653880901b531800d20196dc017408000df010654801c,
  0x1e76280324281dd000180801e71005ce080b2021a5c0002080058f014878806a08003593388a4802c08007cd00a0ac806c393974006450535c003c77f9ac00961975f80014414a60001685dd84006208017e906eb908022051e9400180801c55013df4800e96b56000460802335116f7c815008002232518ec800c080ddab0044348014405cf400460800af30163c88030054468005c095650000c9c2f6800640800a3d10a190800c08034130350b88042286f2c000ea43248004c08092c3011b20831a0800a670028cc83820a1b68002610d984003c0828f5b00035c8012456f80000a08000df02c9dc801a0800a8119b89880641ef3300012080181d04dfac801a08002830265b880240602f0002408041b7004a3880180800565452e48803a0801ae31c494c809258a2c000641819c8000608021af029a0c801a080144d001a688064,
  0x8023ef00072882d008057af0004e8815408007376c70e0804a080111503248c8076080293f01b8a0801e080560b00297c8122080038f04f060810608134bf0007ec810e0594a8000c58ed2000082e81700042080067f00443c8088080486b002d2481282ba41c00b80804d6b011a0c804a0801dc5035a38800c0803be3014230802208009ef002b4480086afa240030080066500dcdc80340803cbf0089dc806008038cf01734c80e60df448019e085f25100002c8118080177b00158480e6081f8910006508268080016700dfe08090080035f58b78080200f10c0004695fba4004403353c00120801d9f046208800a0800cbb004e0c804a0802fed008620801c08794b100013880fc0803a6d0072f080e008221b10000b08024071308004c080189d04713080ea01fc74001a08000471589988046085ab750001a4801e0841ef90003c0800c0800065080024b0377e9009808016e5003e9881c00803c0d000fd880200801d3f00b64880c62550f4002a,
  0x80aaab002ecc803a0802ccb005778800c0800e2f049890806c08016f700a5d880603623b800aa08006d900cfa48012034ba0002a7bd87c00100861b400842361cc001e080020b024fd8809608001fd75cf6c801e01f98000c6085ac4300003c8276552dc8002a080286100da648032080008306aab080580be6e0003e0e503403e808000950202bc80d25ea8500056a0a84c002a080e2cd000190804859e6a00030037b40003a0801d3902dffc80021746e80004080e0b7000cc0804e0800edb01bdec80064b3ca800780800047080026503ca9900e09ae65800480810e17000568807e0816d7700175c801e0801da7078be0803438abb80150cbabb8000e0805d130008a4801202f0080106080025700cdbc8056021aa000340800eef001ba880361e0444005002b144001808001af047384800c0801aad0247848066946508004e08027e3002d14808a,
  0x4c21b0000808d5c3b000020803408006791ec648802c0804bbb034a60802e080e71f000564802a080029308003fd00aa710032080052f01ef94801e274090010046d3d00020069cd000a0349b300026030244002408005091937748024692e7c00721fa690000a4b366c0428121fdc026808016090219fc800e50c680003624caf40082085f851000150805a080b2b7001c74803805141c00360803b5f000880801c118b1800840438c0005c03c238006c080c2530003108124027888013abc83e40060088d41b00002c80042607e400180804e05000504806208017b300f2f8804008055630037088024259770004408010fd02bb9880281e02b8005a080186724747c805c081ecbf00008c801e0825d7b0005f086700800713008cd0804a1ad104001ca0404c004a08001fd208330801c31cd580062080016f080026b01e6f500360a0ed4b0000088006,
  0x80d4e3007d8080040801bd70f14b880420800b0338a72c813e080079f078108831408fc4b10000508012a9cf3400060cfb60000a5e4f7c001a08004ff01335880d6034b6c0104080187f000a5480940d7724000639b670009208003cb0228dc806008015f700a6048040080214100da9480b082675c01fe080004f0789b080e40800dbd0b7a78807008000c101c1888014126e20000a02eb6c004e045c300006080793f00042c806e084450f000038800a15380400bad45bc000440811cf50009e881a408001990533b0805402261800062388340040080206301e53480309bf6f400aa02640801a20e37540216758a4801e60a203c0240080178d009f3c8080084786900004c8034036d8c00120800b5106e7c080202c950000540aa0d800241116d000ee08012fd0124ec8002081193300281080d80805855000280801c0825a8000c,
  0x8e77a5000010804609e3dc00020800053080023b0cf081007808004550800611004e71000408005f34f4208804a291adc00100800ffd00243c8032632c3000a0080094d001dd0822a080a9b1001544822601983000200817ee1000b90801e08049ab03febc80dc080051501cf5c80664b9a50002608007459557a4803a07a3d000a408018c10047f88136700dc4006008000290cfaec8006087cfc3000090801808a8ebf000060800e1dee3400120272e0008a28d72c01b0090a44300001480660548e000160841fbd00005480ba12fc00004e2248ec001410a6fc004c01a58c0026080a061000838801cad1060002a0800c7364fbe4815c2a2c7c001408678b9000154801e0800be10023f080640800029399d3881ce100bcc036608001cd0b4180803232e9c4002a9dde2800780619e8000617cb040096080160702422080580800c77084b10801408005fb0147c88024,
  0x3429c000e0801981045a7080f00e9e900042256e44001208003b98650e880ea1c1734016670258801881da2480006080277f000a8480dc08a2fef000024808437bd740050cf169c03220808735013cc880320a83dc001602e5d8007408033d307b4d0801c02c1d800ba03fa2c01980800ffb0819b4801a01e92000540819507000188800a080149f0bc454801408017ff00ebfc8028043f14007404f1e4000c1dee9400280343140020082fe4b0002d4806a121788001a080048b09cc4480400815a910000cc800204a330004e08016e5029c2c804209e3451000010816c0288a801fe0801543130a7c801a2935a8005408002e700e00080c00802947002080804608001f359e6748018080007154f0b4802652b698004608a8cb500006c82183eead400ae43a2a000a6bcbd4c00a2082f0470000f0814c1110380114,
  0x821d5b0000dc8012082a8b7000068800a0b1624002003ee04001e718748000c0801f01000e8080280a4a30003c0802a010071b880440dbdd0004e080815f00a5748156082078006c08011fb001790823408002e70a562880100807a7d0002b880b4080035f08003fd00bb2100960840c3d00057c801a083541f00034081800800c9d4723c080881dd4b002ae0835dad00006480b808000e908006df01d8d50042080015b0800161053ca1006c080025f02b698804a0800c41001bd4800a33fba0000c06f2b8003008062d700037880080232a800780805f65000668808e10a9f400060d80c00050bd4720001013e1800044080c5db007a388016077c4c000608000830ec0408078d9c29000c0080052703105080b627dc7c01481fe714001e0801529004e18800c08008f904c500800808024dd008230801c0801c2d001f68803e08079a300dfb4801e7e6200005808068d10004b0805a0802a970010a48078,
  0x810567000524800619252000d8023e1000460800c11089544804401a43400041f06ec0062080007f05e330805426000800fa0807baf000264806e4499f802da02d44400e657c54801e6160f9402ce092550005c6471e8004e08007b51f74ec8022089a18000c080010760ee80804a0802bf308e514801e08014210b63b080700810655001590800e0512a4003c086efcb00004c80220199680024139f50000e04776400ac08011e73bc3c4807a9899a80058080067f0ac1e88026343bc400403a110c02185df34c024a5d5838000e080fb17002bc48004092604000c1ea9d4002408432070000b4801e08010874ac388812c02cf1000200305b00042092b54500004480606574b4013609180001bc08000fb00fd688090081bacf000af880620368e4001208002411124808048080759700979080d2,
  0x28aed4003c3c75fc000e08002a104037880840800065074e0080cc0801a9306b25881c00fa12802421d0a4c00300801669000a6c808487a654001843910c005408002e70800469010f0d009a080064100e0d081160424dc002208006cd038580801205dbf4003e080059505bfa0802208005cf03e1cc8068080049300a8ec805a03fe48002a081ad4900019c803c0801c5501f78c810ecc0eb00088080020b01f4a0802003436000345c8038006c038fa000080491b0001208025b100293c808e0800de5007350819803e6a00038080afb7000170802228cc44008c992764008875720c0014080317f03b3fc80223c78d80246028cbc021608003b308005110056a101bc0801cb501165881226699ac000c028ba400162504a00056046214004253dc10000a4def8c004e080002908001bb15984140ba18600c0002244168004e,
  0x8001b11099c48030958c3c006005f9bc000a1b7518005a08000490e6694800e1b359800540815c8b001b50803008000bf08000ef02959101080800137014fc0803a080e0e3000e64800808069a300ffdc806c0805045006ea480a63d67280026ac1b0400840cb95c00103e699400bc05b28c0048596bf40082081280b000258800e088e53d00005c80240800b15076a0c801e0801997015b088082080227f01a7fc84ee0800443007b68801008095e9000828801408003b3080055d009b910036080025103e764800609be221000008800c227cc0001c0aa56800ea08029a700095480322f46b00030081580f000550803c10af180034059250025e969b04001a1829200010083400000e08004cf00481480640828b170005ac80087a887c003a080069d009588801404f97000280b9820000851d91000c094a2f00058080051bd6d2e0806608238330001a481bc,
  0x80ff2b00011880280caa58002c06349002ca080006b080016f03eaa50018080264b0658948082b8aa48000c08024c5000cf0805415ab78002a0800305021b4c801431130c004608001cf0ef10080ea0812d610000fc8090cb6dcc001e8a3210003c069d68018c0579c00294080089b3d1e0880080801127001ee880be0269f400b03053ec000c0214e400340809e8f00060c802005adf4005a1356080042080064d1a368c803a08014b1014040800608019990655d4801a0805e8b00488080966b6ee400a809853400340870a050000b4808c0804a5702065c801c66d5e400563e4520005409af48000c08009c702ed60805a035584017e08025810f41d084da1ac9c400600835a4003c0809bcf004fec801e081afa5000168803273418c001e2a7df80018082c153000908809c03250000480815d930010108010080172301ec90807a,
  0x80675b00561c809c0d2d74003e080be8d00a89881ce08005ab00b0fc840808014e30c9bec810c08062ff02262c804486e5ac003c0800e59067c64805e46c068015c3a4730002ab12db400381363fc0066268c6000100800af10057c08014025838007e0268640010080024b01188c808c99864400225c81a0001a2d3c8c0054cb5d740006097ec80046080179f1700ac80500829155000cbc804699a98000e605d1c4041e04a148000e0dc054000a080079f0216a8803c049f50032008001af33689080482a6700013802177000820802bcd0bb6bc801a08004c7003398804c04b840000e3aa53c008808180bb000a2c80060803103001ba880260800c5b0018dc8010080305b00363c80540806377001d94803e0804a6b0012e88016080033506252c805608038e100fd608052084303900003c80c002d18c003c03a0bc0026,
  0x80005908000a303fa9900c2081d0f900011c80420800ae50027b0802a8dedec002aa90d9800820b3bec0042080018d08001fd01ba81000c080082301f6c8806c0801877001590803617f1540014080090701127c800a080061f00d3c8800e02efb4002a0800c9d4fb6b8801208a62af000074802a0805ced000a008034081f1ff00037880060800ffd023afc81400c7e1c002e0801c8d0081f08092095c54000c0e4cf4002808013f3002ff48056a46098029e09821404d008027ef09f6648012d70d280028674628000e30ae5c0060601ed400480806b39000424805405514400100806c670041dc80540800b8d003f24804408000c1080022d0375ed0030086b153000154803c0800e6b2f7a4c80a00c87e40008a6a6b4005498279c003a0816439001680802a08071fb004194800c08011ef16019480745fe754000c036ecc006c01b5e4002808012fd045894803c0801d9f01b2c4800c,
  0x48ad58001e0820d670000cc801a080aa710021e88082081c9f70000b4802c2c1d240024052e2c02160809bdd0023d88274080061701e060802008156bb001160800a090688900005480423db4680072023dcc003c080480100341480c211b67801bc08001d3009c1081c8050f2001080a7ed0001e1994540024086e6410000bc802208008e91a9928800c77cbb0002cd6fdc8002a080018d08002a500c92d0022073740001801d670005483d918000c08a9c4b000030801e08038d5004b0c808a0801a93053d0080787a9a300044080085d1f5a18801c95c01000180816741001b608050080007fd25d8080ac08038e30085f88018080146f019368802c08004250b2fa080340800ef9012168803c080035f00b94086e6080011502885c80b20803bd70007b080381970e0006010000650c52608052b6e9a4002a0c01f8001258e4bc001a08007cd1e79f08090066af0001c,
  0x31ccc00826b67f00054023088001a080116f0d8dc482ac2898ec0360021c9401720801639015d98801808004270041b88006c3fb1c00060800779215370803c0800ae5009cd880540800fa1160290800c040b78001403d6d0001e0844d010000dc801ccb2734002a145ed80062db134c00de080abfd0004d8800a0803c9702b2b4800e08031a9083048802202d7a400185ccb2c002a080002f0f0db0803c080033d0baa388050080928300389880a6082bcc0266a96b8001020802e190a723c8484069e9400240c2b2c001444d1b4001e0801c2b01d228801046039800a80800277009a088002080091d00a924802a080747b00100080241144d800280974880084080035b19866080c2080245f0296ec802808018670048548024080071f0be17c802608000e508000ef234659002e22899c0014080026903e0a4807208ea72b00007080360811d25000a6c808e,
  0x4d9d0006c08006a11236a88054037dd002e808001df0be920802a080151100738c803204d4680048023068000658b7e40006080044f0a3f00801003c1e0003e08396010003f480101d3ff4000e9e9fd80006adcefc00cc5a3f940012560ae0005e08030d1004284800808008f900c3ac822e0806511000848814e080298303501c8018a617fc00060265e0001a080a9c100049c80fc08047b1002aec801e080048bc3252880a808b384b00002880e80816efd001008826c080d16b00440080460b3f34006625993801b20800409071014800408002cf00a9448008080993100062c80820800115080016f28cf09002c1e2c90001e080069d285d4c80240800397b735a48022080c367000288801808c4e67000018800c0802573004ec08012080094f002dfc80060801cc903201080e60424e400283ffe4c0006080083f692328808a43e8dc022a870b00009c080444b016b58802a,
  0x8001a500ed9c806e01db6000ee08008e1cd2cfc808c980cbc002a0802d43016568801c080baf1001620800c24892800562ed5c4001c0aa4840050080005908003350be04d007c0800da3103d4c806e091fe9d00001080061e0484007002b58403aa166970001e137f6c003401d6dc00180a3797300000c80243109d40050049a84028e43fef8019865567800940800265072240800c08844790000488024080fe7b0019e080020802303026b9c801e1324a0000a022ca40036085b147000060802c0b9d5800660350d4005208003cb2f9c8880300801163006a6880500804207003ef8801e0c722c00b22a391800380d8d28002808156bf003258803610b2940042080327b00a7b880080275c8001c08018b3001a408210080006b08002ef04a0a14002d387f4003a080110b002bf88048b4025800d4b4b5300048080654b00a7608418,
  0x8000fb08002f90168c1036608050ef00039c8060080480700c234805606647800580800c0b081ca8800235a01c0028080063d00744c801a08003590084d0800a01fc5c00544f820400360800469d20588801408001b100d100803c05f2180042024bcc00640805f5d0016d4803824d22c0040080085902d144802c08000a7022804806406bc340038080103f00826c822c08001199f522c803e0c18c800060802bf9003ed4808801d1840026080033507078080a2140824047e08c040002c0263d80046088329100005480140863bd50000448036471488008e6a956c000837e79c0006080063d4be590802807a04000180800c6d84993080306760b0004e08002f95c811c801e08022310041b880ec0800e7d001c00811eb9024401b021de24006c08018df0d6d1c80260800dfd075ac0802a01dd4400040802eeb00ab9c806808004fd12d4fc81ce0874d8023e,
  0x8005e70215a48066580cf000280623400008080e951000c5080180dca800042089871100007480420442a800100216d800200fa6580034080554f0003f0817a0800089023bec803c0f94a401880629fc0018080405d004264801e98232800460630fc0002080006b027e48801c190200009238683400220806cc700046880c80800a7f0026a8849e0c3fdc00040216e4004408001910acab4800a07b3d80138080390104df8880300800a4909124881380812b87000198809c08017c9000e10811608019fd0041248048190514008208011a702e1d080200802f2706f01080e4080166f008ea880040803259001260806c23bd28003008000df299c588026080079d00a8f4811a059588002a080362301f0ac80b213dfd0004e0809409000b4c800604d2c8005008063d90071688036080089b013b74800a04e76801ee0802c810014a4810c3643a402fa,
  0x80016100bdfc802a0da538001a080422f000884805208d4e0008408001f7015048801e0b5884027e08366000fc0800be905d8a8854606a72c0046085725f000210801e0800c1102fab4803208026c90449b0803008012df01f1f0801c06e2f800540801223002130806c0800125576648804e26820c0014b3b8ac00161b20b8003802d2d8006a439bcc003808045c700292c801634b618001a08002650e546c809a5f0ee000843839b8009646686c008a143cb8006c08000710800107188941000c36aa28000c0801fff0006f0807435a368000408256ff0010208056084c8c700035c800431f1f4001a0c55a8000a0daafc00780800b89004ca480723faad000182a1c200038052c30005e03c9540090034ac4002a0801e7109c78082700245a0042e16fbf400160805a170008e8809008b548000e,
  0x80004308003df0e1a0100305eeb20001e0c11bff0000048006080e58b000cc8801062c7a800360f2a54001e0804c670030f0800e0801de100631480220800a39c5f6108134082d39100098880a204465400700e498403020841ff30001a083e408008bf092e78803c0848ccb0000a080705f2c80003802be10004808000bf04678080520800ae7b0beb4806c08002dd9e9544803608254bf000408806008003a918c3d880ae08006a10fb10c806202fc48007815b5e8000a0806bef0058bc80240800a992b4f04802a080036d08ef08800c022500000208000b501c94c80b8c7b24c01ee08005e72d8c3080f602e45c002801f584001e01b5b800d4081ab01000190819059691000081524e00262081348d0005ac81580800fe922502c800a08c9ac30000188044053cf0001201d03c009608005b3044b008022d61fac003e08000df02f8c08004080287505d768801e0cd8b40018,
  0x802ba3031eb4804208001bb080039700bec9019408008ad007720809a390ad400141c6bc40060160afc0022080045d792240803c162648023008001e70b19f884aa0ba5e4002e0844ebb0002888014767db00010238ef0001e080514900063c80261e9e1800242a5aa0017401fb0800be70f56c003e8fbb400046081fdad00009c8008080961f0018ec803408032770013a48026080024b01c750804eb80bc400b408025070559cc80a00800a3d07eda4800e0ebbd0003c64b99800d002f1480036a6efe4001e0800e9b001c508006080011500e574802a09ea90001e56f01c0030086756d00003c80d2080013d28f7d08890563ed000462153640006080028d00d3c8801a2df5bc00040801a4d0058448068080813100092c80d008012df00972c80182528ac002c0806b2d013a0c802a08df52300005080280800083080065b035521001e0311640032,
  0x8000b3080016101641d0008080008308000c7059115004e04a198009a02651401160800095071b8887f6080177b023fc480a2080006d0b4e888002056fbc001c08055e7001734801808009a31f815c801a0812d730001188012541cdc00280800a7f006c6c801e68d8b8005a080e33b001d94804a08a1d0003a02646c0020080759d002854800608019cf0092f0802821d6e0003e2b5854000a08016330080708044836f380024080041b0397008046080314500060c80180817f4b00024c800e03fff80060025b080048080a54300750880280808cc5005c58805c080c8110002f081660801f9d04a8bc806828aa7c026808a0dc300003c805c05bf34017209565ab00001883b6080d933002efc804e08010f10242c08082080181d00639c800c080325d00063c8062080011901022080540806b0500122880040805b1f0032d080960a19f40006080cf790001c8803008044800022dc37c0006103df8005e,
  0xddcfc0046080334704ac40804a1cc73c005808001df080071f0076ed010e08005ad0080a08170080030520f800802208009fd0c57fc8038353fcc005e01bc9000180803401002820802c1fcbf800482c6948002408020ef07ae9080301b943000a6030e0400b411affc00c60802a13064cb0801e03fc6c00141cc90c0028023b140038322b44006683f360006c0802ce306462880665b2e44003a081e3a9001548801a8dac6c002808002c502c63485000810ca9000184829408028070012a480180f7394001004e74400242ab82c0048058344009c48d3ec00c008000df080014b0c5d3d000e080329f021220807808051a10005908042080a74d001964800a100428003601cbcc00c80800e750aa7ec801c071a240020314f6c00300800d03298a44801c0801b550042cc8050060be4000416df94001208000890800107026b81001e,
  0x6cca80002c0803ee700393880160800de500a8fc80200bc40400e80800a570094bc80ec05251c000a505500002a080b3cb0006fc804e0802f570006908066026c34001a0e5db00042084278700019c800613e9800406080127130e5bc817c0800a3d00724c803007c84c00060800503024bf0807e29d1dc00120804e5f0062508018022fc00076369ad4004e080017b14bde880f0070ab8002c0807993000400801008127df002be0807e07c8cc0324a82364002a7294f800140800419011120807c1823e80068080005908001cd05c709000605f6bc000608002bd29edc0801c2734f800544d3160001e080375d02121c805020d88c004808020c300a2c4801c5a9ce4005c0f304400125b0820008214648400ec040cdc0018081d3ab000fa4801e0823a7100021883120f4c4c03346464c4000c0800a6f0114cc8014,
  0x3a7818003a0802fdb00aac4808c0800cf1008abc80482835ec00428fcb18001605bc4400620282f80018080782b006358802461c9c001680804c1b0063b080e410ce28049c0800aed1075b0810a18dc0c000608091270023f0805e57fa7400501c8de400a8873a2400a20800133012e608018040a50000a0456cc002a0809d2d0006188018450b58009008026c9007368800e0d9b64006a60a2d80084185100001817433000060f981c00780800c5f7d652c80480333fc017004faec00b2080113943590080380deef0033a080032bda70b480a4ba7154004608461ad0001c881ac0800481be42d0811e081fdb900041480200801ef704211c802808014d52209d4801408011a702aecc8022083450b0000d880180800c7300c3d8804224891c007e0808ab3000438805408000b5c5142080420800557008f3480a8082a82900051c8006,
  0x801d6305f68c823e26d8d0000208006df0bdf7480160269a0000805ce90000a08a1ec000c09264c006032c1e4007208004eb0081c08020080737f00020080a60846b6b0001a4807a3fb5c0005a191e04000a0803925028248801a0800acf0f9c14867655a8c8003e082b8af0005e480300815cf1001c9c8016081202b004710800e0801fd30ee54c808411e9b401181cec9c003c0c600c00488ca90c007e08000b30b7588803240cbdc006a08000110dd340801e08001cf01e1bc8068080027700b04480f601f6d8000408004450225c0801e08789cd0001448020080d565001f548016c19fc801c408010fd01a71080820695c400260800a4924d6c0810c10dcb803ec0810d0009a67082401b008e0bc00120800bcf00c43880061e34d400509e6c9c000a116ce800382892b8005a08031db0123a4802201deb00014,
  0xeeefc002a0801d3508c4608020080519700256080641baa88001404bc70007875a00000160801d7b01fa4c800e080006b08000e905a3f9001e0806ff701a99c80160800b4701a3108062080030103b6848100020d540452080386f000c0880f40800acf0b8e00808a10292400140663f40010542b74010a0802fdd003a10800607268c021a5a6cf0011a0839c1d0000b4801e080042d0754e0801e01ca340044080fa13002354800608280990000d0801c09a7e8004412b290000c08008cb4a9798803c08184c7000ac0804c080035900d608800e080022d00da54804e080003b080080f04d8f100c008007cd01c79080520c1734001218a6980014082e5010002008084030ed8006a080009d3b96c4846408000ef01e8cc805a08020c500b69880060e473c000c025804002a0225d0006408001eb88081880c2080312704c45c8010081286b0006b4808a080ed8b003e108026080bb6900a0b480cc,
  0x2e24000e40802195008b28802808006553038b88044378020003a08000f102706c802005f62c0094080e2c9000bc4810432339c05e037436400060832cef000090801a0801d0904a084804e080b579000b20806abad794005c01d4d4001e080070912d1f8805e1e35dc008cc51ed400825319000054080b1bf000498801808000c73ad718c0300802359029fb8804808057af00db788032080052701476480940800511310c2c809e042a1000062ec244002408026c904d1d4804e289a80001808001a3d90d90800c202018003c0b80c0074a0800815d2cdb48016066600001408006a3005d3880a20803e7700182c8082082d6b900027080a40801da5004ef8805a35d8fc00a60368e800260802cb3038bb4800a080010d012d08800608001fd0cc7d4800c0e31fc00140d519c00340800af300816c80123354f000082d17000022080c24b001d7c8024,
  0x80214910d8988014080025908002870641f1002e15a8fc00480b9ab4006601edc80026080f2bd000154800c55e4dc008408057a100052c80a0081dbfd00020480124f642800500b07f8b00000881ded10ed406b00805551024b8480060853aa3000080802e0800e59017a54801e08014210193c8801208006a1150c6c805c08015cd01cd3c8028b5f53c002408000e9352b54800808010a30037ac80360c6dd8008a034b5c002a026d700010080664100e730802c08039e5039688800c0891e490001008022080f2f9000b1c801a0854c050000f881cc0336f0000e08018b3005f4480c0080e575001b44817e2347f801527529fc000408011390d59cc80b4080162500cda482660814f3b000338800c08041f903e12080040310080050517b58005808002a5027b58812802b748005a103d9c008e217758000e088ea5700001c803a23be4800244a3b50001802c0a00110,
  0x8000830800251055a5d00ee3fd7e80168a5ecb80014166390007072cf30060608022390017dc800e0881b6300006880644e64e0009208003df0cdb1481660805a4d001cb08020080150500bb10802408019ab12ba88801e0e9c8c004e08052c7010b508060196570001c0800265021b58800620e62c001a08bb9800588c69e80014080005304b4c0800608030d1064cac80420803be1002fb0800604efac001808cb0ab00002c804608001c102eea88044080042700fce0807601e12c00360800065080064d05a91900ae0800ae70193bc803e322850000a080080f001cd480660800049080008916ca7100b00800e7d007c9080063022040136080a3010008b880ce3710cc022801a26401b608338110000a082a0717020001005e8c00006080085308d56480962cce980074080017f2699e080760a32cc003c9803f4004a080010f0d2c288052bfdcfc003873ab7c008e,
  0x801cf3078d148024020acc001e29b278003008004c772cca881e20800241011834804608218b7000198800808020c3006e388010080391d002d48806693ab0c0026080008b87b260808208070f901da0c80060832471000450804a0800d6919716480101da78c0042080545f000f7880b608006fd00aaa4801e0801faf0265d080100800e273a6b90805007bb50006608006f1191d4c805e032c880032085ae45000124828e0b8078028e082ed2f00069482040b91bf5000004801608bf38006c4d9a00003e1e9a9c00fc686b0c002e0809e5300219080902facf0003c08008bf0122e88038080ae9d0004b8802a086ccc00222707b00090080dac90003f08090342db0001e080232f009e94800c084108100054c8036080fa51000390803849d560000a03978c003c080026501a04c803654d2a8004208048b901800c803c0ddc040042080010700e80880e009e3d80012,
  0x371e40012347bc0003014a6e0001c0813cc9003d388068027098007e3d98f400be080031d05e6e0844c08043a500d978800a081763b00078c82b4081d63300015480220800757003e2880060807091018ccc801408000b5019d5c801208025970017308018124b80000a18aaf4000c080163d00177c808a0801b9d0a3a408038091ba65000010803403b3580080081156f0001888006ab5a64006a080164f04a71881d00800a850099f880ea04f0dc004808001a500d28c802a0800af3016730804c08001c102647880b0080048b0078f8802e08031ed0010a4802a0806869000a68800ca76c70001e371ed4005011f914030c1971dc0090080a5c50014e4800401bfb4008a0801ec501e3c08002080ed9500121c8096a062100046083624d00078c80060230b80006584c7c000641bfe0000c035628001a081bb5100013480b402fe3c000427bc7c0024,
  0x76ee40030be09bc00aa2387680004250ce0005a080052904110c809e0800503009fb080540800de7299c78826a080094f02fe6c801e01b3e8006c08018fd0ddc208022349a34001a080277f00804880400802a6b001de880ec04ef70059e1fc20c003e059d080036226c84001c081cbf7001b9c80081318fc00a204a4a0005808049b5000ff0800c07a8380002510fac004008000d3077784801e080700f0003d8804a0801aff085b8c8064080026b00f114824ea03c600016080181d1ff67480140800f25022ab4803602bfa0008e1defd4011c09a9c403280805b6701326c80ba080657100d1b8816408004eb1f19008096080042d1019fc804e1cedd800169edb7c0026aad1c000100800065080011b8c05e10002a785640028080b119000744801e08002591fea5080c808036d1058480801602c1fc02241e46dc00280199ec002c,
  0x470940042080011b02e5188044080ffa7000770803c08021f1001c588010082c48b0000d8804402a29000160574440078080e3570004d48006080002908000431011490014ceedc0001e02c5c4004ec48d18000408009074480208006080089f04212c8024080910300051c8006080002508002e70a3201001208016e1001e84803e08001330ad2a0802a1d191c00060841baf0001008048080f0a9000230800a01a784002620fb90003408005110061f8800ecacb4c004e080067902f2d08016081252100080480969bf6e8001a05bff4003008000b305a6d4815a08016f70018f0803001a6100050034bd0003408018df000978833203de7401ccb12f1c009cbdd074000c080006d080009509a34500260a0d985000010800413edc800260801085039db4807608010210e3c7080500801e4d0f2c90804808008db209c208016080e2d90004bc80260202d80018062b1800240800dc96c4f30800a,
  0x80125308b7e081f80aa81001da137044000408025f700072c80327107d0010c080094d0ff618802071d62800280806d0d0092e8800608051a300347480060802b6902a1b08054080decd00094880960a84d0100000c80069e48100008093a76b000020801008027e300fc0080540800ddb004f68801e4a102400600802e7f00878480d40f91b4001cda739c003201afc80280919ea800ec08003df02804081c6080782b00071481760b3732d000008821c081fac500007080520942cc000608004fd259c2080088c08300046082473d0011ac803608002693c3fa880200800f4701eaa8811e07623c00320802bcd007dc8800c0a95a0002808081430012908080080254f0225b0803608002650341b4801e03c50800364ad6dc001608505a30002d0802a080800f0005ac80080800257195f8c8028080c59500021c807a3976a800880b4768033e09f67c055c22bbf40054,
  0x232c4021008b8ba9000014815c09658400a0080091d08805c802c080011500cc2c802808003370579248008080006b1a03748004080035b081a1480301d9e74000805bb4400b40afb0400120a1bfcb000008803603df0c00a80819bad0010f4800401c20c00140229f400b8080245f00450c8066080004f4c2cf082700800829012db08014347578003c1efbb00004080e189001e188002080044308005fb003f3500ac08027c502be0c84860ca80000b4dbf0d8004e080201b00f06c80f00800b3f02c4b48066080903b000a5080180f6d200014080013d016478807208006ad03346c80220803979009f30800808000a3048bc0803cae0cb8000c08080ff0002b080484fc460005a306d0400940803eb901725c80ce080038f0041d88066080094300a85c805208009f50034c8801208001a30345e481045d9db401680801bd106ddbc80d608004bd1eacb080a404b298004003dcc80134,
  0x5cb2a002be081c20b0002b480b28a1b00000e0800ed554c2b4802e0800eb7002058803c080636d001d10804a081cb4300047c800a080015b4b8d48802c0539b0000c087df5900002880223c426c001e04d5980042083c3400120911a130000308014308d58006408005b3078de080ae08057b500fe94802608003b95021488148566a480176106ff402ee08002094479e0815008d4c0019c078d98004406d280001e04f51c000c03c884005a029108001c08000df1aa0c080600800b2327528080180800e2103cf30800234673c002837af64000cd0ef0c001e05212800261276cc00e808170e700069c8008080df6900010480040800c41664dac80620d375000162ab10c0038545a4c00641a601c009e081d3f50001f0802e081f541000f8481220a2292b000010801027a47002a608003b300582c817c081603d0028ac8090,
  0x8075e50182348006048168000e7525b400700800c893bb4ac800e2010a0002e01e7740072080008b06e8e0802a0801a6b1b3a14804a03e52800240277900004080040f004f688006938514003e08f8cef000020807e1abedc0028b4507c00a20426300080164bf000ae06c9f405bc0b70fc001e08077a7000f0080f00196e0001408006655d9b988022bfeee4003808002dd3b5754802a07de30004e08002c5006694802a78d10000308f02a0001e080065b1842dc802208018eb00cba0801a08013870d3f54801816658c008a080178d0053f880160803cdd00d4ac800608042e3001ef08048080003b08006410865e1000c08088610032b880560800a63001acc80340802e01038ba4804208019db002d908042114ccc001a0d6718002214bf44001ac6bb00004608007bb001dc4807208040df0299d081040802bbd00081882b892f4c8021c,
  0x80082100480c80260ab998002808005d50aafe880ba045d8c007a10000070800277446d81008e04ed740326080017506863880f40804db10214b081c8080bc1d0016e082c606f5440006225ed8008a0802c8700790c8030088dec000a0803ba7023280804a112694004e0d28b0000a1ebbd40078456f84006208077f90007a8801e3f1b6400121cab780016080007f08f0ac805a9195d8000c080042d8bb510802a080045d1c3bb480321449f8006401a7f0002c0812ae70001d88070081debd000708800e91ca2c00f0081746b0001b4813e0803263000e00801008001f71871a087e047382000240801e4d01aec8800e0737fc00100804135033f548002080568f00597880060804a0f00c62c80180b157400340c8fac00060803173001428803099b20800900aae98003c0805e0d00baf0805a255a2c00260802a1d019ff0800a080003508000530c4375000c,
  0x800869002cc080e40ff1b8003419c230005a0801d5d003114803c08aabc00241d940c00721c29a80044080010d08002810546510390080234500757080701b5550002c0804b13009db8804c08142c9000240801238175c0078080296f001e0c8096080000b080039717a00100480e283000240466680104082bdd70000a080a8080094f011b30800a58743c0038078784006c08007550a51948154080846500063c802005174c005e080018d338fd0803808039fb0009a081b40513d800122e9dc40050080098f64502c802e0802e1f033af880080805d050079d8803408014590029a0800e08009e313406c80b8025c44033c08057c50004ec81161aab5001f63cadac0026b205080054b169b0007e0800f530020cc80660802803000938807620a87c001e9706e000b4080001308001bb22b859002c0a40e0001c080013903f048802c01a510003c082d673000058800a,
  0x80963100040c801c192b64001e04c11000080801e0706f2208072080ac61002c8c803a08003f55ca4388092063f5c00e8080259302b944817c080030500995c801209546800043d5b10003c0802b1300af38800c08002832ff2208006080e005004f74804e01bc78001408016250dffd080460800a8564aae480420800011080023b516541005a16536c001208005170078a8805a088c40d000024802608018350011f8801c080006b051330803202a8ec00520803fd30147a880f008002e7415c08817408a4e000bc0857c802c40261e0015007e8c000640bf718001e080223100168c801a0803335039418801e0328840022080d549002538801205f034000608076b7000948803608018d1060b04800603e9a0003c0df69800a409a4e00042080386f018e6c80701bf774006c027fcc002a081553f0002d080620820f400ba050cc800f688b88c0156,
  0x80452b001b8480800858b410000c480dcb13e0402185ce15c004608042430151508066080089f69fb7c80cc08600a1000174806e0800bcb005830804008008e9280cb0803e0800ae73b0984801e08011e738411880cc042ee00022052674001a294518001253462c00060b10e9500000880600847a530000b8814475b45002a40802b4b00187880320f6664004c08000fb22c914804a08005bf0030c88010082f06300043880d20b43fc031829bb54031e0800d81057198800204b7fc0030080280709abdc801c080003d08001c9060ccd000e0599f0000c05e798000a407b7400081d1b8c000a197fa00044080009d01d308802808041cb000e888008ace598004c080202d009360801410d278001e080368f00677c804e080028734712080100801cc919d0408042080f6670009cc80e6080ae4d0006b0806a08000c704e0fc804e080017b019f8081c408001994918a881e081b75802ca,
  0x807edf008920806c0800cb92c12a8803a080071334ac1c80020802c0f002b70802806630000181000025080002f2939d1003c021bb800180869fa70000a8801408004a3003a00800a0201b400182a0924010a143a580070077ad8001ec60c3c01760801f6710dda080be08001cf0c642c803208019330010c0800408001610826f880a208029050229d4805a08005ab5472c080440802d9d03f8f880660800f7f001d2480961177400034053a7800500807d45011e88800c08004bd0f2b60803a08067790056dc803002f6ac0014081c44700015480a89d748c01908c9f6402160f454800c6388a4c005406975c007208002d700819080c0080006511c3d0808008026ef055f7080720803d7300275c8184080582d003ffc81680800bb700e04c80680ac324001853900c002408013df0010b4804208028610066588090809f780006278ef4003c20c98400b208014e3007920807e,
  0x7b3418002402a20000ac022f38006c0800f0d018d508014082b22500008880409377e8002a0800139026484801408071ad00e93c80be08415e5000090807e31ba1403f2c85a5000120809815000184800c080202d006734801c121644007202248800322c9a1c001e0801999073918807603afd4002618eea0000408000131bc888808a08031c704d5448030080ba2900240c809206c880007e0bcd0402160445d80286080694901ba4480c005318400dea19b5000125f253c00083972a4001608088a500e130809608001d361f80c8044080206300b0a4800c01ede4007e1a06c8002408003c704b5208046080023b006e4c8006080450500412880301172e800140800f25006280805a08383f300004480e237927800bc032b70026a0801feb00440c846008001c90b8ca4804808011450f9b948014080af330032bc8052080028d13d6a08080,
  0x8477e9000034809a13f5a8003271264c026a0887247000140810e1800013199de4804608001a3022218802008276800060833e99000094805401afe4003a02cb50000205148400520800679008148805a080568f00188480e66bc6d800c608001d30139948034080017f04d994802408547330000b480480801273122e8c8050080013308001fd0e8155002e0555c0002408009435eccc881fa08d2887000014802a7a2910019841528000180804b5901a39080e401c7f8002408001f7014ec0801008033eb0007e080303bacc000de119dfc02ca715e9000544eccd8003e080220f00cd0c806a052c380030080249b054a0881c220eb240014956c840018081f5b50009f4803c0800827002504804e3e32580226161b74010808001fd0126fc813a080078b3e0f188018054d88001e20ed540060a0fa5c0004334c740050083a8bf00014c801e,
  0x1a6c20002408001af080a3880040815a1f000cf0801e083d78d00009c80260800dff098008801845be7800280802027008328806c08076df0024f080da08033b900204481241b9cb401880803e630007b480220800071788d6080020807f130154dc8012065d680004080011b08001cd01eed10038080036d63dc00803c0801241001a4880f01327a8011208158b100063c80c0082808d000234808c08005811b9c8c800a21526800260abcc4006c080d28300051480b496d624032e080555b02e170807890db00003808000951a2b10804003d9b0008c1425e800060801aff03e7748030080729b00eabc802808006f73b1f248078084f17500006c80f013b8c40038854da4001808002590164fc8028080006728cb3c81680617f400ae0f80d0006ea10ccc00280800ae7101244800c0219b400080802cb700b69c80300800071032384801e08001d344f7a0810201a65400ae113b0001aa,
  0x8004cd004db88066d89744004e08000a30622e0801835f3100006080092f10c65c803671b06800480801e8f0db43880900a22e8001e0802c6900f5ac8024089fac007e54373800aa026854003409b010900000c8006332d00002c130328002808d3ee5000018805008540c7000158800c10606000942f944800c0047e6800260498bc003a08375fd0000788450080005917b2d881280801db3101a0880040801253004d40800e08004a90b6ffc802a051b300028080003bc4428080360800d791ac5ec803808010510e2d24801601dd78008c08001b70519e0806604e104004603d2180014472060004008033ad011460805a04e9fc00480804ee9007d648050080028308b7cc82be37c90000b20eb17c005c97e01c012c080441700ea5c80640804067005994801208003a100e6a084e6080689900d97480363ec2c8009210ab040012,
  0x8660a10000f480040801ab9016554801e08150fd000ed080240801c8100e3e8806c0800e9b3cc9308030081ed85000c308140080006708d1d0839608003b3217b7480c4351c0c00360d32f0000e040a3c005877ca540008140b1c00100a659c001208007370064b080e627f544003a08001397e81f080849152b8000808013f30853b880181968b8001c0c3f30001208003ad059ed480140cc3bc0028272cac0048080166d001074806c08001bb02c2a48116088e2110000e082f20b202c009e08008bd016e4083040800e57003498801401f970004608001010915cc803e0811237000db8804e098b240058080f74f0001a480d4c22264001619171800060800577038bbc801e08002410a24e0804e090804005c080115f00661c807804513c00124b76a801ce0360ec012613235001080800fd300a0408042023fe4004e0cdf60004c,
  0x51eac029a0800cfb36c3d880300bfd18006e08000a70159bc80361c9f70001c08002593de9d8802a10a6f40002080195b0023e0801208024dd000eb4801c08011e704239c800e0805deb00054880602744f800120825c3900019c802e08004c1cc5988805608000ad06f11c814e1b3720002c08000c50800269012b69002408001e70130c0800a0861e2f000024804401e70c00424e9e2000d6044ae400f2020dd000f6034e2c007249004003d202f44401c80364e40022044e680020081c6bb000bc88004087600009604ca940036080002f080006b17c2c9006e05e274005a0809d9f0038088046080a58500368480060800f4d0033c08020abfe00003c080e8e1000398801638a8f400060801b05007bf080480802e010030c0800c229308004e08004ff0474b480a2080071f09c2888044080009512afc0800a08068b100189c8014019fb403b802b2e40020,
  0x52aa800164615d4000c0800955005e44800618f0d800c60802d1f000edc80141c7494001e9055e8002e080071fb89e848054084891f0002048090525654005c2b0904005e31ad0002be01c584000216928000fa09c3e405ca17c778003c0802ec300b280802c019b9800780801d9901d198802a02f24c001c09956b900000c802408000c5080025901fdf500080b1a34003a08000c75bed20801e08008271d075480180aa3dc0036080c857000138800208006fb002864800408001d3371244803808002ef05bdec809008094c30006dc8004080042d00536480200982240030080079f8bc3948018084ee8100004c80420523100048080253d001180800c0800cf75d852880060800f95020a2c80880800db700285c80560800b9901b62080120804483014c5c800a02395801081d278801561d541c0050081548b0010fc81540808a23007dc481dc0802c0900062c8130,
  0x8001af1662c08084024738005aa5d314007e403c3800de080321d00786c8006080092b0141c0833e3b75bc003c2745a4000a08001070457c88074083749300007080101a26b00036080034706dc7480540800301080044500a65d000634e57000380800d2b116020824608229330003648196080031301891881bc0805b2b01209080260800065080008933494d001608000ef080059f016ae9001a08005db080074b003bfd000608069df01c5c8809408000e9263eb080060806209000324800c08006850164f4804a23f1880018029488002e79358400325b0b28007e08323d700008c806608005a7bf0060802a080011b05d88c80780ac18c02d60817c650009b0801c0802f830aa7188668943738007cc7fa7000023bcb84001e5738b0004c3f9fa8003208010c91d4d7cc01c0800d8d003a14805008026530008ec803c081c217000e8c80100a7676100000c8018027c9c001e08001cf008148800208010bb07e824801e,
  0x80040f1d036880160800ce3005b4480a49e1604000c080010108d34c800a0800a3d06fc48803c0800c5b0922208026029b84008801b714009c0846ee30000b480d203f228007208131630000fc84ec06cd5c0030066a8c000c1afae4001808004e1037b8482fa08016d301fd10803e080179f001534801209bf50001606b034001201e5a000140d0b88000a0800167030264802c0802ec1005e3c80400cfb4c003e4ed31000300800d21003f508042721fac00780a37ec009c06ed5c005e3f57d8003801a608000c08008599d7e00806c183d78004e1d1ee4002208003fb0a6d2880140801655000a608010080040f7fa400807a0800c7700f974800a08003d701d178802010044804f20b22ac00421936d000044292e800540ac0200020080804b000560801c01bb8800260826c0b00017c80340c6144005a,
  0x1da1c000408001cf1c605c834815897c005a0d1f40001208004eb00459c800e0805a3b006e80800a02397c002408145070001a48072019a4000445396c8001008021f5000cd8802c0d574000c60800bdd00d78c81da0800035637000806a1000035080008906f66d00440800a6700d2d48096080152b0b85088130085cd290000488020022ca8004608785a700009c8012036918001208003c78ed7e4805a087a50003608006790362348006081148900043880aac091e4001e0800419008458848006a0780198080dfa3003728824c11e78000060800c910011fc804c1ea4c4003e0828b530001a0806403b1d80024080ae59000cf0800616940400247183ec000c080c9af000414802a08002c500621080720804b49019bb4803c080264b01983c807e081e38f0000d880180801669007758809608005ab017e2c800e0845c0001c20b63800d4080293f03bae0804e08005994868a48066,
  0x800371006da8804c2964c0000e01c114001608005510143e8803c080002f080008321a20100de05efbc005c0c001e90000048012056c08003c053b30009c0817c57001f58802e140c4c00140813fed000e6c8108c992a4016e0800f7f03f4788312080d4e30002bc802803215400140800b0375731c80640805789002d3c80360800b5d029688801e71b89c00060806b390004b0804e57560400b008001b700a004812c0fed0402ee92ba00000408646d30000d8802a07704c004e06c648002a080007108000b30a7d3d000208011f505ddf0802810f26000060800139021edc80320800d13003550802e08bdf2b000024804e08079a300379880929b71040004aa0694000608091bd0006c0800608038dd006d5c800603a5480014080005308001af06f681000c043b080076039e0400a20824e8003c7386c00098ce407001120800469005fc4812808166e10003ec8108,
  0x800fbb092f2880083385e800b20800f7f0015cc807a5e7f30001001a2b0004206b8a4000626ade0002008075b900602087ec0815bfb000ed8809608052eb0002bc802206f7c8001260d74c0006080ce990024a880240fbe2000800801241410ce08006080244d000c7c808408044fb009754803c080015d02f684801208420070000d0800a34530c002a6fce58003008001df080023b08c9e9002a0800fd1173c3480de08008cb0d02d880783419e8001a0800b1b3962d4800402f25c0056080d433000940805e1284fc0038082f1b500074c801e08000a708000b3017a39006408009773bd930801e02118c03ec0800409122624819c996c6c014a080041b051210816e058c8c002c0812b81001dbc80362e715000480806c67000500805a06dc7c0054080110b0034ac803a0808fad0001b08014269668003001c4a8000a0800b99005d0c803208002c503fd9080127ab97c005a,
  0x3afe4003a085abcf0002588008083b00300054880060837f4f0004848136080005908002e7089281006e0800b57082b3480401b9a5c008408007bb001eb4803203db5800540800035ac09f0800408edd43000018803e0806217000e9c801c1f6734002009801610000148142105ab00156cf90fc001412ef8c0036bedcb0000c08000530953a8800c01cd60016608019490da6c480360c4908001e0800ab50035dc80122fe6c80008080279d050ed880160805d0b00027c803c080509300126c800c080002b08002c5078bad005608000977caa10800c080010d080017b0108e9000632c23c006a081d6db0000a8800e0800493154d5482802786c4020008002e3080073700907500c6756910052e05bf4c001808003c700e26c802208003375adda080a81c51b0001808168c5002220801e18309c003808002b32e1b84800a0c80a0000836ca3000240801e95000ff8801214997400104895940006,
  0x8002570699e480380800f9554e96c806c099f8c003608018fd17f450801e0ea814000608015b50027b88006080074f7ff414800a220de800321610e4006408003a90800641007f5d0012030f18000c8010c000080812f49002bf080be0810f570002ac807808027770029ac803e036ae80006082a19700010480cc0828cc9000074805a033f10034808000c50144e082520564bc0114080061701111c800a081c85b000180802c0818271001af8800401f260001208010fd00e484803208013190067e88070d5007800300800a97b7abd88078080a7b100034880f2080026903283c803428ce84005a09a601b00001880ae08022f7000eac8002080118106ecf880280f2e68009860dbe800100257e8000c0928b00048080a49300174080302b30e0024808c3f0006044b6f000f424a788016e2d594c021e08006fd75f6d080b408001cd00aa68800a0ae9b4008c,
  0x11e68c00de08022ed000960802a0936f9d00000c806c0808bd5005a3c83b4798b340014080394d001dbc8004080748d008814803008008bf005b2c8014080128f0091dc802a418880002a0c27ec001002781c008408033fd001b0c80080806f8500184c8052025d7000800835aaf000050800c0800d3d003f68804e1cab4c00300800287015ecc80541c2364002a08005570417408006080001f1e1324806c0f670400045dcdec036e080022303978880ee0802683000dbc8132080040f0038e88032080035ba9d6b4801c0806377000d14800806223c000a080788b00f348810e08002ab02970c800802b2ec002a08010930042b88012080363b007024800a1583400014080014b03b488802ebe8cfc0008731b24004e080062f112790809a44be6c00f008068ef00a3bc802664c090003a0e246404760801c19040c1080b2080819b001d4c804e0251d00002081b2050002448004,
  0x5c198002808005090537788002c88c7c000c089001700001c8006080007f05ff5081062c11bc00ce1808480010b25be805d81664a8016c21b5e0003c0819f3300121880866f4dec0004080010d00eb4480060800469005058804a0803bb700ce5c804e0802485000b188030068098001608043e70059c480a4080067f009974800a080690b0007b0804a0ef944005a082c35f000148809a080330701ec5480e602af98004c0805ae50093f0801a4b99c40120094b1400240807633000344802aae1f000034139128003c08000ad080010103ea61015e3611ec004208003d7c7d3208006080016f216dfc804c080425b0006cc80e038e8bc01b638ad3000fa08019450015fc80ce206f80003c035be8004c0800e272deaf08042039f6c003638b980005a102eac00d221dc3800385bfe28002210ed2c00c22d7e10000a,
  0xa3b5c00034169b4800120ededc00600803c1700e4e48032364eb0000426f2380056bf3f2c000a0801ee300e50880b605b6e4005208000ad255df883189d51f80404080069d00dd0080ac09a878002c0800dc9016430804c0566280032b867d400400800869002dfc802a0800175048a80805c08000fb0446488012080146b002c74801208016ed00ab80807e080254302347c8004080001d080042d0bb86d0002080015d0607e880400801c091b6fd8800e5a2dac00485f6cd4001c06564c0056080e419000278814808006df00feb88006067824060e0800281080038b00b17101ec080038fa6178880a0085cfcf000078808a03efdc000c1408d40018080055d009a4480605d6984001e0800013080006718a741003e0802b3304e9c4803019d69c000401baa400547e6d44002c087c9f900002c807e56b160000a10c6440068264ca400520801ac90f08b88038,
  0x8006a35166488014080426100361080d003567000960800a1f01ac6482a20800c2f7875e0844a080055d25fbd4801e1ca1100012330ba4000442c06c001208009a311f58080480a39b0000c07c968001808098dd00f768806e021104001e3048b001001cf71000720800c9d03a3ec80204999f400300852a8d0000d4802e08000fb010a10800e6657ac000639cc28001008002f90af57880180805fa1009018805a08011630ded2c800e080139d039ce8800c1dfbf00012ceae5401302498f4008a08071950060188012437fac007e080042d02c5c8803c6da8e0000638aa2c003eb6246800fc01d0e000460803b1b0204b4804208001e70b7570867208020c50530ac81f822da2400561d0290001808322c30002e0804e70f1bc00f00800959004ec4803c0811f7d0002ec800608018d705e760807c080d0850001f880027bffc40012,
  0x2379000cc8e71d8050a0396b401680805f5d002a9c800208068d7000f50801c0c5928001a788be40060701ffc003408005a7072264802008043070032ec809602a59000b20800b5d059b4480980837387000364803a080df670004c8800808ced8001803dc28003c0852543000350801008006d3002490806208058f9006934801e080019108001a501e611001e080d1e3002ca48160080b5730034448134081273f0003ec81d809e034000c083574003c0817eff00027c801a23b86802d00806a69006cf882ee0812413000214802808005bf13fc14805c2d7e2c000408000a70800133028efd006256048800b2080004fa1ebcc805a909ed000440800a13224378802a056af4005a080169f024f4080461ceabc00720800ceb0241b080780817153000ba08038080badd00703080522574e4003e0807aed0045d0802e0813ab7000294808408055a901df04800601b360003e0930d510000148046,
  0x29040001e0837bcb0000b4802a794fd0002014539000300d4590002a0800dc9037abc80220801f390f50e8805c180000b16c240805210871401560800d79048810801227ce340012086dea9000078804a0800e0949919c807e054f88001e761bb4000a026688003e01c3ac00244147c400728b74e0000a01f71c000207931800ae022abc001e080546d001390808201ab5c00d808099310004a480a8756984009c6b294400fe0cf3e800f6942e6c00420803263006fe880780801d0900681882ac024700016808021350036d0805208021af01bb34802a034038000203a024007ecb400800040804bf70060f08060764df0000c12e088004408269000180801a2d00ce60801213ac84000a08015370478f88024756ae0000e08006cd017044803a080005905a2d0800e0dc22c0082,
  0x80024b6397a480ea0ca29000840d19e800ea081b15b00096c80320800d3d0012b0805a0803b71000fd480ae08007c300f4a080220816d3f0002dc80147b35b4004225f6d000100803fdd01a55081521421ec002e08007270044d081560f8b74003e096db8001e081a17d00052c80ee2c3a3001ac080083f112618810e096aac00f4080025f0c3a7480b00c656c001803787400e2080402105b6e0800c0801a7d0523c8808a2f96c400020802ee7001810800a1a8b3c0020585b14007e08001f735bbe080d81caad0006a08003290150548068080029302215c801c0286ec006e084711d0000e8805208069c50005ac8024084054100003c80d2080013308af48812e1353040102080045d007fa880128b11740064080021d080035b00816d062c35cb4c002208004fd9fbe80807e0cbb5c00500800301005e1c802a08069b5003430800a083b8970003fc800c0429540012,
  0x82563f000720803c09a81800306aa328005a08091f90003b481981634c4011c080dff100377c80cc071ce4024a074580001e0802501050e1480560800d8b008ae880de2653ac006a082077d000108805015149800b40806631000700812408001eb007d28808a2f97cc00b608019b1008c788064185d30000c08049e70004c8800808000b507fd78801808004c70aca98803a0fdbb4009c08164a7000a7480680a8ddc040208038b70080d881aa1a356c00040801c2b011f64801e0800fef009900800c0802f75006018800208107650002cc80060805e31000fe880521b60840036086bc870000a88068504248005e080c8dd000edc81040530b402b00872b1b00003c803c8673240048080760f001aac80926dbda8006a05ed4c000e27d778000a22b00c00180800a81124014806c08018d1000fb4808a08022bd11b3c880140800b150043a08024023c38000a,
  0x726f00002045d3400c00807b350007348004080314b00ef7c801eb52e28000e080eb3900029c80be7915b0001e082c4fb000984806e82e0e800fa1f88640008084a1bb0000dc80284fa7cc009608000e315b0588090082308f0003d880ba080430f007c7480f8080dcc7000ecc82f802580c00b099629c003a080010fcecdf08080a8ed5000461db71c00540708e400548c54f40006080378d0587e8808c080130d0065508010080003d32c670802c01c508002e080056500dc8c803e0813115000160805808000c130c870804a7e7a440022080115f0bc4188020020e18000a080019104eb4c804e08df7800681771e8017a0804dc90180c4803a0808159001890804838586000840808717001c08805008005573ce578803a059484013415efe4003408006ad00468c805408002770182dc801808047050017dc805609dd9c1000010801208025f70009948016,
  0x4f47000120ff42c002c080f27700020c800a080008b08001b10dabe10186034d1c029c08011390270ec80120800409006a5880883b8c68002601a42c001c3199bc001246be4000429ea56400260800373007f10803008227050007d0801e0800259080038b01d89500360805bf1000b7880420804bf1002e7c802208065ad0052e0838c036118026808054fd004878805001bb6800180b2661b00000880821cbce4009c081c04500192c806093e55c003603ea000056077ad400106540b4006220c050004808004c109aa60804e0810aff000b6c8016068da80044083f2cb000130806a0803e290089c4806e692de000040801c450050b8801a2b6ff4004c08022030006cc8036154b6001be033eb40582080007f08000a70b7161021608018d703581c80100802b690301748036080205f001578800609260b900003c800e0847c9b000040801c2bf51800268632240046,
  0x61daf00018080016f7d7cc0807e0800ae50428c4802667c41800b8080051507c8d880244944c0000e082277b00010c802a0800287066b30801201a5b4001608002392c9880801e4b70d4003c04a97c001208038050015a88026d8357400dc0800d3f2fa6fc84580800a3d0024bc83c015d03c005209b5b0001e080013906861c803608400b1000468800e4550cc00520800bb7237708801e080340f00144c800e04a93000220801d410693cc80620801223005398810c21fdb000740da1e8000a0803cb500fc0c80060800097080011904882900440571a0002808056f300e070804208002330423b480126c4368003808002d72b9948803c080be21000580801e184dd4004c0801e9500cb7c80360852ec1000240808408366e30002588072080f02f000b4c809234fb70005e0a04dc00a808030a900593480ba08003b313a07081fa080332f002df48028aacc1c00123ba798006c,
  0x1465700082080089ba20a8c80142a05a4006a0803d330003f0861408003f516b0b8803609c26bb00001c802e0800aab09b760807e0538a400260804b1f001148800a0809185002cac802c03259c005a561838021008008bd7c96d8800403e1300018080562f0017a0801801aa30003c705ac8000c08005cb008460801a1aece400b25b48f80006048f0c001208000830a7a488002080038f2ed4c4803a48a6e000263584b4002808065fb01af7c8012491fa0007a07ae040054082090f0011d480581643ac000c08125e7002acc80260800d1f007270805803660000020a44f4000a046ab80044459ca00246260fcc03f00cbd2c02ee080061f0095d88022080fb7d001bb4801a15d7e000160800955004134801208026b30a767080440803bff016228801008024410006a88012099104700000c800c080bf0b000c84806c084e93b0000fc8012,
  0x80a7b10001b4800a08012fd023ce880500801ee300297880840431500064398808012208007576a612c8006080160f005bb8823e08001c10cba3c811c080005308003d1037665011a08093b3000eb0807608098830004d4800c080676f00828c801e08003b995f9708002029ccc0060362abc0024ad0ca40022093ae0003e0818e7d001b1c80e409105af00001c82d65734f0022276375c002205f148001408003ad0043c08022080862100114c801e0801aff000840801e46c3ec0006084d2a90001c8804e0cf21c003c08000df0e181c805a080118d002730806208042550098bc80c00acdbc003c081270d004624801e2c48780010080244d09598880060800dbd007e0c803c1b3edc00ea080046932bd40802c267698000a07c71c0066081d86d0000a8813208082c700030c80a8080cbdd0039cc80208fddc4001c08001a5110064804a4241d800163f897c0018082ceab00060c800e,
  0x282ea400120800dc7001ca88018080236302b65881140329f0000c6ce91800363df304002494537c003a085bbdd000030800202a01c00700806b1100b034801a08050290014f880de0ef524003c07e7fc003a08d771d000030801e1572fc001a08075bb0002c08028080035532745080d208003730066b481a4083479f000054801408008832505348024080068300ba7c80120800b51014570802808012230838e0804808003fd007e908008216f8000100802ec1001ce08014082682500071880b208020ed0e432483bc080030108003ad00883500e80800a13007e54803c08257f50003fc81ce0800fb500226880b401ce9000981ecca00012080e2c10076f4801c019974007a08018b300d6d0803c0801639007e98804e0803d190198d4807c0f563400240823a8f0002948014080458f00e164809004949c000608140350003e8805208014a1146a84804e38dc18001e0801ec108c60480183c91740008,
  0x80118100eb2c81260800aed26ed88816a0803ba5000bd4804c144dbc00720d64880068491c480016081862500030c8014db6d0c000a08003e503a3e080500802b7b00adc080ac080524300184880560801a0311bd3c80fa0800f67009f78801883cc58050c183680000a1341840008043f9c001608baf350000308038121c40003660fb74001208015c50b5970801c080069d00ceb8805a0800137080077300c15d00a208016f90a1700824222874c0036030a30001c3fe74800a80800239008b3880a413d8c000060804f2500d64c800a05b0e0002008035b7003fa08034020ef80096033d8c000e091dd9100001080420596740024088371d00008c802a08014e716e0d0800a34bdbc00560bb69000100dac70001ebf0bec00ba080269f0016808180082855b00018085be08000bf57c21c809c080a72300bcac802a080055d02e6388014a95a900012,
  0x1aee8003a080025f1f8d44808405c85c000203f11800822a11dc00180802e1f005844800e05f4080034080097702bdd0802c01b89800100fcc780006080006b08000e5076b2500c2080243d0016d880a01972c803b01eed880028080359902cfe88002080005308002bd03e405007228a1500036080ef630003c4802e08005b3003af8801a0659b401660804577000648837233624c007208000955a60c0807e85fc8c002023b8dc001e1b810800060849ba90001fc8010069ccc00420800aa90227b880085274c8000a08060df00453c8066057cd8002a0800757a419cc801408b37a300004c80a80c326c0018080a26b0018948024080051103db1c80180806d25004e04803008070cf002c54804e1fe66800a80255b801060b3fc40014080302300b414805a08000a324a180801c08009a9032f58809808c2ddd0000288108081518d0002d8823a04523c0130,
  0x800359041514801e10257000209880700034081e557000a68801a08001151dc9148054265edc00120806df7006b18808e7705a4005002609c0040283d340018086b9b9000084806208003b32f23a8800a080d97900012c802060dacc04d8080064d0e297483fe79ef68003027e34800ac070c800014080a213001268801c080253d081360806e0623d40034026cc400060802395001ef0802c08005270043b8801c080005908000890ab6c1001a0c2dae3000004807e4d38f0001c1e1188002408019a90470d0803e0800eed06ebf48004294d44009e4353b000640800bc3691938801408059030147e0801e0900f4000604f378004c0802ba3002700802c23b8b8046c0801c091e8610801404e95800120801b59001bac802a0800557010450803008013f90a71d080cc0805ae50002d8800a08004c100de8482600806aa3008aac81ea08006b9088770806e080002b08000a39d894d0066,
  0x29c940032080110b003ff880040802203013110802a100001d08000fb087c6d003008024790571ec802a080184d0502088054b9b98000240afcf80020080038b0060e880100801da5083a48800c08001d349ee40800e080030108003a10196fd000608011d1064898805e08003556a62fc801e08001376b1ae080cc08005ad996468801e0a7bbc003c3b91840002080143b059e70800a082d96d0003fc80021b41c8000a1b6a4400500beae40012080016f05ee208012080a033008edc80065e429001000800257007cb08036080188f001884808666525800ca0828b8f0000b4800e195a58003034ef9800163f64ec00060294f000f86a228003e203e52c00c8080016f0233ec81183fc1bc021c08100f10020048182080098f0655c080340611e8003c07dbe00078080017b1288b0800208d03790000348060019964001e3432b00036080b03f000f3480065d49d80016,
  0x3997ec000e0805e27000298806415c990000c779088001e2b0d34000e080a28300790080241bf568004e19f664025e19c2a002e611a42c002a0800c6d04224082f40800989049d2882ca0a2dec004416a92c002a249c980012048224000ac2a330002c0b2b2fd00000880060800089074fcc800a080cae5005e38800e7326640004040adc0006c23868000e080800f002e248018081ae3100065c80580800425ad30048054042f2400180804e1d002b14805c09fad19000014803019fb8c002e1d904000260ff20c003a04ec00004440c598000608007cf3fceb4819885f9fc013806831400720804d41001e98801607e7d406560804aed003eb0801c08013eb011b988080080065599ce1880280800ddb3b12e8800c36d1700018029640004a08002dd0198448004080b8c7002b2c802a0801de1094950805a,
  0x8001bb035a608042093f02700000c804a08001eb1b8a88800c08234190001908066080e747002254808208203330004e08008319ed0002808001f3163c80800e0800a2101ad1c8010080392f0015548002335ec00028196cb00096080109100dbb480666c4de80038499378007608004cf14745c803c085ddc00ea08001d30147f0805a7695b400024360a80042080191b0011e48054082bffd000a7c80240284ec0034080010d01487480023e65880054080297500469080f60826621000254807606f2b8002408a9b4d0000308072019e3c0014080b50f0029ec801c0800517003264802608002832b8560805423b08800a0080062f83653880e674b6b404600370bc0080b6ee8c000a2e1b98007802839800860801105013f3480e20804451001068819208138a7000ef48008080127900ba048064088287700003c8086393470000a0800a75005814802c57f44c0028,
  0x2c14c04fe327bf800460800b65028fec8014082db230005bc804e080006b36f718805829059800423bf01c001ec0f3d8006c1a259000800800dcd002530808a0800c07412a5c819c08007eb00d23c801e08394fd000258802a08024fb00da1c806c080723b001fa48020047a8c003408003fb21c59481500800115016134808005b514000c08007730049848018080006d0f15bc8030080ad3f0003bc8016084167d00018080bc610858015a02340c03e002984c001e0e8378001e092ffd100001481e402d204001832127c005408027af004cbc804208072f5000c1880480800427007a5880d208002bd08003a100eb15002608016c3000b9880180243280042080092b03a874800ca6ac0c0016080335b010f8080080808ab5001a9080be46dc640002080f2b3004ff080640800e87004098800c03a650002608023b100079c808208032990147c081c41d9968001202f0fc051a,
  0x8001f30391188040080035b046638800c0800acf3fcf90805608da4ef000014803c080397d047eb480580800029080007f1089cd010e0800c31013c208002042284006c0802333051bec802ad509d0001c081f4d50000d8800c1de3e0002c0800c61029038801e0803db5009d0480220d7808038a534f0c01320803833009ab08032080013335b02480580804dd7002e1480f6080014b02db7080320820e0d0002cc801c04c26c01042805bc004608000b3080017b03d1a1012810e2f0003c081514500038880100801f51089ce880380800241043648801c088aed700003080380891a590000208058113310003008269410002d0800e08004a9018f34814467b764004208165050004288006083771500006480962a2e7000d20800d1f28b46481a83131940006080016101e4b0800e080eec100064c80364991380070083f98900007880aa080364d009d94801e08015b5001fb880040800175009870809608005fb00510c801208afde9000060803e,
  0x80557900731081980801afb03a2a08028080001318fe70802c044c48004224d114000404e8ac004a15b938014e080090509c6fc80240f1b0c0048103524001e0cc948002005a1480444084a1890002e081002065200066c11e440044080013d08002bd00f2bd002a08226b1000518801c08002f56624c0800c5c13a800126f0144004808004eb02748c8008a43fbc000a08012fd388fb08084080013908002a5018709000613cdf4001403626c0040120f3c00f00800935006cb4801a258e000220080061f1df94080500e1560015c0800985299d9880460bb7c400120800bb7002fe8805001c3d8003408001e705d390807a35228c003c13f6e402ec08045610003fc8062,
]

theorem S0 : RSFrame.seg 52065191000000 52065191997452 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414500000151550514115554511500515514115551555105555414554514554515115555554555554554514514514555514554154515415510514510115555555515554455555555511415555555554555551455455555555555551555555555555555555455555555555555514555555555555515455551555514555555555555555555455554555551554555555555555455551555551555555555555555555554555555515555555555555555555154415555555455551555555555555551555555555555555555551555555555555551455555554555554555551555555555555555455555515515555555555555555555555515555555555555555555515455455555555555555554555555555555555555555555555555555551555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065190991808 0x0 D0 7635 = true := by decide +kernel

theorem F : RSFrame.finOK 52065191000000 52065192000000 52065191997452 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414500000151550514115554511500515514115551555105555414554514554515115555554555554554514514514555514554154515415510514510115555555515554455555555511415555555554555551455455555555555551555555555555555555455555555555555514555555555555515455551555514555555555555555555455554555551554555555555555455551555551555555555555555555554555555515555555555555555555154415555555455551555555555555551555555555555555555551555555555555551455555554555554555551555555555555555455555515515555555555555555555555515555555555555555555515455455555555555555554555555555555555555555555555555555551555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065191 * 1000000 ≤ n → n < 52065192 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065191000000 52065190991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065191 <= b) (hhi : b < 52065192) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065191 52065192 RSData.cov b hb hlo hhi
