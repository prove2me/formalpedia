-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065307
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:55.238255+00:00
-- url     : https://prove2.me/submissions/3aa4be62-569e-49b2-a560-b19d02386c6c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065307. Every even n in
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
  0x5e59e804180802ce304e0a8803c08003c7004620805a0a41c3100000c800c0800c0b239844801e0806d99002e6880480801849062508800c080049d008970809e0802077105b0c80240b6f9c003c0803c1100040c808e08000c108004630156a900fe026f9c00d0080c9790062f4801207843800180a3ba8004a080160901370c8042169e1000040910f4700001882480803b21000bd880c61a6314000a415b1800120800c5b13d994800c0632040026083b13b0003d080483000005681580801e08163d90000dc8040080d88f0008f482d804105c02ceba394801100882c9d00005880c00cd8c800360800287028534800a08003fd719e38802c080056500650080280800fbb006390801e08a63c0002080663b016730800408007131e7ea8800c08087a900ad708048080156b0027c0801e08176cb00032480260806cc700eee8800431c050005043d5700004084331b000108804227ec34007408024df0027c495d2,
  0x82481d0011f4801e03541800060802b6f02daa4802a037cf80048080023b0f6f488006080077912540c802a080c8db002d78800e0813dc50001e48004082bed30007148066039a08002a83a36c0006080008913f9f880c03e6d18022a080a9bb00096482a60653c80010755e380032080044308f7ec8048080007142622480340810da5000114803c03204c009203698000a2080003d6059b4801e068b00000a0856ec003001abec00240a581c00060802cb7042108801822480800188a6e58003c2d4aa000201fefa0007808005d50061d0802208001f300b55c80060367e0001e080040f003b4c802a083f6850001b08014080fb75002c488016c9f6b4001a0e3698008215e60400b40801073005eec80300800409022e54800c084bb0300003c808c08045110009c48052080028333d9f8808c0802db501c150803ac253bc00960800a315e67d08014,
  0x4db65c00960804c8d00e238801a085e3550000dc805e08002d700ab48805408000c73885008048080030100d4d080507b40d00112162684003c5e74fc03980803d43000d9482a608841800780227d8006c12dc7000540801b59034b38802e0803e8701449c80b40800493765444800e08108d90001d8800a08039eb00063c80aa0805d47001d0080600800013080008334e041006408017b301df88800e080034700ae44800a06d338002408037a3000f00808a08033c10029c480420800239579ca88006080026b1141bc800c080195100618c801e3bec08002603947c00520809b6f00256880d4080020b082db0c06a0800bb926f4e48018116604001a031df80130077118005608012bf00472c80cc03ab6400ba1679200054054e380028158778000e33cae4005208005936557e88078077e98004408007b5100eb0829a08006a1121a5c803a08001610800259087b59001e0800d0f00ec94803c,
  0x8004eb0f59a0808a0633fc00fc0851fcd000354809208004270122508264317ea8000c0296b000580800a130016e0803c32f50800781f4c28001208017090141cc806e066e6800180a24a8001e0ad3e4005e0807151008fd0801e0804be90181a4801a097b0bb000020801c166e78000212aa2400d008006b9003f24804228134000140aa3029000008803608fc54040608002570061e0800274bf84003608643970002508028080615b0004e0800c7764d80062081534d0009bc802e04d028010241dedc05640c6774000c0bb1f4005608c134300002880180803f67002f78801e01d5cc000a0800617072618801a3eac74007808005bf013d44800a080115f3ece20801e0801c4f00137480440cde7c005a08103ed0012b880180806ebf000638803c082a4190004c080462023ec00080800529002e7c807c036e7c005a01c3f8005a,
  0x2dcbc00469e3220004408057a10060e88072154ed40064088d7c003804f234001635f07000080800655014600802e08009257ab6bc801407d7a4003c1b8c540022080018500a44080900801237140d608044048418003a0800cfb0120b480320809ebf0004c08010513ae0005608002efa76c3c814807686c04260800083026fe8817c044f20002207512c001a080934300467880184bc2c800a0080092f005718802c0809665005da0805e08020b9000b64803e798fb800f055f0a800220871ec008c080138b05617c80540805cd100ad44801c092d9f700003c80200b281c01682b7a04008e080e657002a608006026afc00188ac714001803a20c00500802353001a148178081616500066c83260313a80004606ff0001208002390402848008133c9c003408003f5083e5c80260800ad94a24c880840b99200160,
  0x8014e7148cf880d20801cf30bdc3c802408046c900c15c801e0bc520005a08cf64001e08005b3017250802a343074002078ca4c0042080919d001e28800c080a985001d00800c0a7763100000881686b3d2800460dd604016e0800761849bd0802c080038b0800427004b99002401bcb0006c02bd9800060ef73400123935a800dc081048d00039080840920b53000048803808000a306b3c880d00810f730002e880ea08008bd39e48484a408150e3002634804a0800a2101503880b8347dd8005cbdf9200018080d825004ff080400800859016e3081220800a67001e94802e0806839013c5080627b58e4000608f95db00004080181df390000c03ea8800540e2b50004602db64002ace487000c8080079f0033e08028080269f001b308054449bf8002626a7c4001c08009070076d480020800851024b20828628bf24032601a93802d408021dd00b2e0807a,
  0x80026b210144800c0804e530004ec8036080179f00df0880080dce2800167de02c003002361c002a08155f50007688078080083f132198807e0800061080006b75ab8502fa676b48009e0de5e400120a4138005a0801da700469480160808e91000348801405bf40001602d57c003008103f9004524800e0aab203000008802201eb4c002c13f424005a08001cf0d6288801c757290003203140c00460800067329a60802a08000c1014a6c8030080e3ff00021c807806390c001e0803b39003fc0812008013c301d580803c3052f80282080c4eb000fb4800208041f3005b00804c0801bf7170cb880840800061328f20804a01c3dc0126080121d00c88080ac0800025080040f087439013408000c503b5c081ba15453c001487aeec002a03a8d0007006b730001a0e275c002a08018d90055d8813c0806ca1000b70800606a1c4005a036870000e0f442c0466,
  0xb2ebdc006c03a7ac00a20800c950b8ae8803608dc9c0122080026b0c61e880102d7848006008004930052088080079288006a0804e0b00276c80721f4c40007e080015d080050300aecd004a3fd3f000100804bbb0209708032080ad530050e4801c18c03c005a08083e7005040828a080025f00ce7482fa08009d9001948816c080059f4bfa20805c08047350075f88004080293f05b6208038037190003c082daf7000398800c080305502d7a0802479b358008e0800829003da4801408015290ca8648064076f5c016a0db9280028069be8003c080146b0ab150812e080014b02f144800a08002e71389c08024353bf8001808000d39405d8802605ecfc001608e40df000030801a081f6a500044c809608001bb0770b0802a08d11e300003480a808000ad080027708b8950064080040906e0648206080033b00ba28826408000c5080010704dad101ec080098f149ae8800c04aa400010081d6b70001e0800c0804fa90007988006,
  0x1ca64000185e79d000181cdb2000242a05e8002a080227f01e0b480846fa23c00f67d31f001320272ac00060800107030de08002051994000c1ed7cc00604f96c4002a2d1250003c28eff800420806065022e2c800a0800b2928cfe080840800a210045d8805a400e8400083181c40006081d9b70000b8801c08000e55f637080200a8f500600420a90000a0800407004e84809e0800b8923f200805ac86534000c08a7d7100008c8004030e4c0108bc457c004a31ddb80076028adc003608d816900003080960835440038039ecc000408027c500273c8050057824002408009491fab6c8034b65efc003ca57b3c006e074cf8000607031c0028080391d017a3c8042568ed800c6428c94008a069f7800c608000710800139076795001e03f8a0006608000470aa49c8018,
  0x804b130009f8803c019d00007e08054f700040c800a080085f00d95080263f7d9c00061b584800ba08000df054d7c80e40805f770005ec8078096ca8100001c82a0080020b0c59b4800a02d6a80024080198101f3b0803091e9f0004a0802ccb0109ac84607606bc0012080811d000258801414da700004080fc73001848805a0810d21000204807e49b2b800f2080074f00e624802e08019a302ff28804a801e240030024f04005e2f3268001485d60000044af058001a02c584002e080121d025e188072080025901580480320a4c60001c080019907ec78805608fdc4012608162c70002f0803c080055d00ca7881b0080236b002548846e1b08fc0096080808f0004d080ac1697e8001ecaf92c0018080933d00114c8024080431f00038480320800641012f20800a08323d70001a4800c348c5400660929b8007808000970311b8800e6e5454002e,
  0x800dbd004dc482ba080003504b84883b816ed9800020800425011c0c804208099e5001ae08022088e3c9000114801225bbe8003c08003d1025e00807404b5180082080091d00dd1c805017cd2c00049b847c0026025760005207ec6c000608070cf009bd080780800851393180805411fcb800480e5908000e03d53400a0080024b0ec46c814616db60000603d16c0064080aec50028148018257424000e0804ffd016dc0801008015b51bb9a0803610f80c0056080010103d7f88096080cd630001c4802208001192db5f8800608170bd00009c801447b054006a080273700537080682177c0027a1613c4002a058ea80516080008908000b533cccd00300801e1300998480f0033fcc00260847da90000408010080028101746080120800d8101083c8008080b8af00256c801c0811da7002934800e08005d503ec0880c6080103d00c13480663e41c00010080c5fb0053a08014,
  0x856cad0002b880124525a400480800043040c14802a0820c450001808060112ec000200800805011480802e083424005633ba9800360810d3f000fbc804208012d1003b48807e080014b0c344c8046080247f034800813808071ad0034508006080cdc10019a4802a08730790000f080200802b4f043e50811e08007e17de67480cc01d2ec00c613d2b0000c080166901f3688038364b28000a01fca4003830b0d40130082ab8f0005c4821c080041901ef24839e02b0f000b408327bb0006c8800604b974000a080097127f858809e080016f62d7f4801630804000f2b79e440102080107b02a0f880c60800e7d00a7fc8010080055109fe64805008ce3c00400813b11002ff48002080010d0199d8802a5b3b94001c0804b07000384805aa90a880090089452b0000d8809608003f103a9a4807404d9cc00040805071029514801a1dd058008e08007cd003b94805a0800511166fc8801e,
  0x802f5100343881aa08007790cee1480020803dc9000a6080120803577021c8c802a0800f4f0040a8808208018e5045174801208000ef0594c08036080057736f714806e0800e212e94488010080008b0f3e5880200276f8003c0481a0002a6ebe5c001e08029ab00199080d202756c0058082d95300066c816e08016d90020a0804808003f505a8708008080045d03bd40805a487bd400ca080006b08001190242e9015e1f205c0016080177b0029d0801a080007f0448248042081b48000a082027500114c803841c1ac002a08006d930c6808006083d4990000ec80de0800fa1001b5880dc7dbe00012201b544028227c5a800a2080f4df001b8c8004246d5c0054179a84001208004090a42e080b41cddd8000c08004c132ef2080120809133001dc4807815f3240176042e60007e0c2b3c021008bf40100002c80421a3080001e20704400d008055d9010c4480660811a250000d880a8,
  0x394d80088080064900931880320885fe10000ac804c086a8550000b4809018eae4000e0da7400042080080500fac4802425f774004808314e900095c80281d49cc0006948f78007ebf727c005008008a50ebbac803c08001854c465c80180802849021394802405938c009008066950011cc82be0824e510000a0818a080329901cbb480120806745017c88803201db4c0010080416b05424c803c6ffa8c009808004630165bc80ee01e660006008000c722ab20801401b57800b2080022d071b8c801e019908006ebe692400d211add800e432965000280818c35000f008054230328001a0474dc005208000b30ab480809607a96400d808059ff028bb480b40803dbb001d34803c12741c003256192000780b5030002e01d5bc002c5e835c0006027a7000600800b510a3bb080cc0807d330004188166380a6c03ea,
  0x800239006ac080460f91bc001e08033c1005688803801ec080016080d9f1001f148014c855a4001008003b9022b9c80060800c610046688030a417c80038041ab8026832f088002c08003ad2331d082c205ae7c003801ad7400720aab780028080246701921880bc08003c7158bd0808810746000380a9c1000ba080092b001d74804e083a9070001a080cc0517d8010208016d9001d24801602be78000201d42c0018080089f010c24800a08008053ddc70807408316790007788094095340001208003fb02d384806c082373d0010748096080bbc9008b088078798438000c08021850037508078081a4e30001e0808a084483300006c80b608003d700d16080944470d8037e87d47c0240080794b002a0c824632feb000260b240c00180c2fbc0006080103d07d678800608233ff001184807e08000bf0316a0802a033944001e08051f7036d708024,
  0x2943c002c080658f0002b48006080095f003890801c080032936a18880060801eef012b348018080015b038a9c8060080c4330037a480c6080125f1263f082360e584c02a0610364003008011a706aaec80100802353000d74801e0dbc4800560818f590008d4800a2314c8006c080038b00a2f0804a08c434b00001c80340801ff30026dc8056081b4ff0004d8801e025f94000a084288002a0525cc0048214a04000808007f71b8bdc800a08006a30e2dd08048080073711b9208072080151f00aa7c80780d50e4000e08020b100cef08070080031d212d30801811a42000021fcd2c00040805a3b00365480da05626002ce7e1ddc0536029cf8004608010c900a7dc803033b28c001e8e44300002080d081000674801219fce800a80800dcd00782880160adb1400081af89c00040a2f24005007f18c003c0811b6700038c800a74da680104,
  0x86a6390001308010c4383000180c2400002c0800d7900276880a2189f5c00b80263c401460a8d18009a08003c70aac7c802608120d3000298803a0800af32beb34801e86d468002619a5f4001e6ce5f000040800841005658801a08008330214f48088082ada300018c807e080ee73000ca882304de4c802c408003f1004b8081ea080f455000f24800e08015cd038fb0800a0804a23001074809e080edd900064080160333fc0020140c9c00069d39d80016152b5c005003625c00103da2a4001810866c009834d29c004045288c005c093a15b0000148012083ad8d0003a080d6021c24003807ee4400820802c8107b900821e080030527892c800c27c80c002412c4e4005208011c31c0d4080a83fa2900014bfef580016080004f53f994c0bc0800841213df4807c080146f03dca480b65750c001bc080010f01b9c881ba,
  0x80151100cce88006080026bb8f984805408073030008ec804e235a480016afe8c4000889359c003a06169800e4a9dbe0000608ddbc0026230b78001c12b1f0005008041150005f08040034b90043816a340045208035bf000c44801208163250009c880282f49d8003c08006a100417080140811a5f0009e8802e5138f400140809c2300072480600800eb114c4f4808403df34001c04994400620854c1f0000408024044498006a363d14003c100001108000e93073d5002a08007e1009d98801e2d47dc00440801a7d000f6480363b3098018c080163300127080940800f43011e988104080170f268be0802e2f9094001e08006790095b880c608010a518041483aa080161304b8988304080059901bd20800c0800053080010115f76900300fb988000c0807019000d50800e080015b0621f4805e0e6cb800020837bc001e20d4480088050988002c,
  0x745c8003808004d52e3fd88022080698300306c804e0800067080006b0bd1f9000608161830005ac800e338db0005a084c30700031c802e08004a90048c081d60d5f4c00040801d39001a94816a0abd51900000883d2080133700124c8246080021d01b21880062636440004080011b0ea0e4801808012fd00170480ce3b6e58002e7fee6400020289480012080cc4d000334805208010691ae800802666209c003a080402b01d7c08006080120d015f248006087e20b0000788018045558003c40bd8000746d283800640780f000c2113b3400a608000670800133032a010090080006b0250e0801a0804a7d01cf34804804645c002e080011901f5c08050528f20014e0800761005b8c82400800295040cd4836043617c006208001d300b180809008099d7002560802e080002908004a30e36ad0008d9406c002e01a50800363464ac00320369880018083005b00005880300811ca5003d188108,
  0x80ace10004408010080005318a1a0804807311000080800713021e80800cc95638008e080070909d704823a080122b2fc5f8816e0811ca70007bc803e0847f99000080801e0808bdb000b3c800a08009e301b810805c02d128001208003b92cfdf4803c059c8400100803db5010efc801a08172bb000748819008016af267d38801204a3f400202fccb4000a1011900012080015104a8a4801a0640b80018059d680034279900001211052c00500853399000224804e080560f000320801e08053f5000974803c080a1fb0068ec826a0801a2d0019b8867694e69c00120d4238002c09c9bb50000108004943ae8000e0802f27000cf4804c3668f4001e0fcd380006080cd15006aec8026020f60001610034400148c614c00240800a13013ed4801808118bb00028c80580a787400e47f9284003e08000533965608078080230b01c7908030beb9500004,
  0x8162d9000ccc8030080cee30002c48026086cdeb0001b8805208017ff0c711c805a08143d7000180803e080534500266c802e08040eb0254b8801e080cb87001e3c800e01d89000060801ab1000b2c804008638690000e48018092db400420efe500012080061105a36c808a4600c8000c4896c000320806e15001b648084212aa4000a2033400006080006d31860c80540df3d4019a2d326802f202e1f4016a08011390fa460807c0289c80056889d0c002a08068ff001268802e08016bd071eec80907a6a6c003808f333d00005c80361d3e70001c0245b800360296ac001e0802ecd004c508006080465d00549c8174080118305c21481a008006239d5dfc8060058f94000408004c11132d4800e08000df011ed8803c0930a0013e034fe401ea0801bf7131af082be042b340026080006b08002b30a976900280802419001c98803208e6f7500001480ac0807c8b00a2cc803e,
  0x10cd3c005a057ce000308aa3400064239cb800081474a80046080a765004b24808c080169f01027480ca0800089d9bb108158757f0000a0080016f0867c080b00c49a002be0804b0b01167481983dc30400948e76f400060800251009a80801408eee800102db388001e025d640012080380b01e9a880560251a4009a0803b53000a98800c0800bcb3926a080300808b57001c808042080269b003d8c81640402f4001e08023590a4218800c0f6aa0003c04a6f8002e06a434000e9007d0004c08d73ff00001880386f192800ccc4a6f006e40815c310009c8804c38f5b0003608000bf080013308ffdd00240807af90032c4800608031990024f08012091d4c001a080010f0429988010080f293000f18810a08009f53f39dc81ecab38740066172c00000a083ad8300006c8042305fe80012a5f51c002aa9f2900036,
  0x8001b17cd178803c04be70004e08003a100e7cc80ae03c7c800e6081073f000eb4806aa1a79800960204cc002608c7ec700004080ea5b036c003c08016331a3c3c801208000b57663d0803a74dda4000204b6b8000a0800f53002f94805a044250004408052bb0003c880a00800ec3002c288038199798009c08007eb123fe0816603338400cc0801a110147cc80200e28a4001e08d940013cc34c680102335b8c0036099c35b00001881a40441300038448ba002bc080425b006f78800e09475400300ac6ac002a080018515854880be083f98300006c803859521c0036080025f010480800a5cbe9c00560bce4000100806a3d0008a0812808036110228d0803a8b2e9400420db1f8005408003370bbbf0807208132eb003b1c80960803c5b0007e0804408085a50010b880721f65a400040800a3900267c80020802af10509d8802a,
  0x45fb4001204a280001e2d6384001e0908659000048801a08bae2f00002c800408108d900011480140834b650000ec802a081e77f0013f08010059d3000660802b99093e64815c080b087004e0c815805e19c0006025b70003497d95801b00800b1b005b9883ce08146c5001724800a035c580002080008b080017b036d1d001805164c007e080003b045f3880408a2ec80030080383300196880380249f800700800eb10233e8801207e8940060080018d0358bc801a435d00011a06fe24002e0802eb7019c5080502b045000c00812475002e90806ccacb8800f622f564000a0296b8002c5da4e0006685f44400520800115c3c090804871e6e0002c08024dd006de8805208000d30800509015c0d00261adc880108055a9805704d8508000a082153f00054c802c0802a55000b44805e0808b09001740801eb9c19c000c0294540012,
  0x8204fb00098880b2080585b00dbcc80c28a1ea00030c54e000106080114503228c828a15832000340ae5b800600806727000d988066080010f1ef774800c147924003002d78c002608006231cd428804e0800fe900106481e6088bc3f000040807801d8f0005e08008db002574801408021fb00703c8016080008b08002810459c1003008000d3080016f0469e10042af722c00140808aa300068c8042080064d005e1080d6a5d20c001e0801ae30089b8800607e144002ccdcafc001208015b501ed40811e08023c90007d480720804a7d00b4608020080011b02ae6080460801ec5063cb480ea08008ad01c800861a08011a700196481183f4f44000c3040d4005c0816a400240804d6b00df34800408004070159fc80500daf8c005a09ceca3000008804c08160b10000f0804e03480c0006080010d0169f8801a03bdbc00820801cb5033090805a08020ed03bb14806804993c015c0c58e400e8,
  0x6760ec04b20802947004300801e06565c008a28fc30002808005290050a080200800fbb01b820802e080008901cb3c824602aa080014a31e70001e080078d0038a48046022f3800a821ba180014035770006408065ff003678806e1fbf0400ae080aefd000b30800c08004192be718800a81b25c001e095568000e064124000c04dfbc003a080149f014ac0800208051a700466480b8080e47100333c8078080389900651c843e0801c4509876080bc0801aab0028d8809c082aa43000770802e08079d9010be4803e0800eef0360e8806a03a344016423159c01504eefbc0180080471700b67480821ccd280026043afc001c080017f00e484800c08052930034d4801a032828002a082ee2f00058c809a080036d09f0c0801203309c00020a6318001801f28800340807ed3003c00802a08016f900314480d20771d80254080285b003be0800c,
  0x8000bf01aaa8813208018fd02c844812008003cb06816c823636528800ae01b31c00420ac1f8000699aa840030080033b01a744802a08c258002208001d300aa048014170d440012185b480042643064000408011a500590480145807240058080074b59f40c800c082a0b90000548012b94b2800fe08adb5500002c811808c1e404f4082bd4d00021480586eca6c001408013f3000c44800408028bb0cc51c8036080095f3a1a78809c161b800026080169703821c800a0a09200014080c4f70004a880120804c990026fc814a0803cf10508c0801c1de9380090080b69f00049880420800989a2b0c480c0032d0c00bc04709c002809a426900000c803882d8fc00123d95f80010aa18580002135524003a17c070007811e200000608007db31ef248006029658000818e5780084572fb0007808000ad0800283034b2100be,
  0x1f9148003c025630001c08f6d2500001880420896aab0000fc800c624bac0108081003300048c8056082f7df00032080220e6afc004e23ea400020960d000018184450007c08003cb005e088224145c30007208005db00b5ac8196080009d02aa80803e15fe44011e08002956c5028802c87713000340c1c0800782bdf28000e19f3b4004c088c8c001408011c5001e948064081bc5f000abc80380a139e50000148252274a60001008002f90c3b408078053070003e08219b50000a4805a12b9e0000a08025b1083454801e08456290001b0802408001390d5108804260fd14012c0800419009c6c81d001b44c017e080008b080019104fdd1002a08003b37e3cfc807e080205f001140808470fd2801b64f443c002c734284002e0a870800201fb8c8004e0806ca9001fdc8010080457f0020dc80441f7aec000c084c72d0000bc8082,
  0x81efc100010c8010080c92f0008348066063d38001e08001b70c729c800c0807a1b002ebc8120c9c45c001e1000017c38f5880380bc468005208025930086c4800817ddb4030c0800a57126874808209f3780086933d2400640818d1f0009e480500ef1ac0016319b78001808000b5015168800e0c5b4c04cc0805707000a1480aa082c573000230801808013870372a0801c100003daf3848801208000350800059078475000e05c618002269e0dc00180e39c4007e089c1250000d8800c08002c509e520800e081b8330016dc80040804ee900b3ac80380800d8d00592c804e080006703f53080643c69d8003e02eba4009a50c9e80096030b7c023004aad4000ad556b800320829f3300010c800a080018d0dc260808608f5e9100004c810c080067900693c8104b072140090242dbc02d40a46ac00e60802f4b0009e0800c32df9800840829965000bc0800c,
  0x80064d002f4c80724a2db80110081c6800cc08088d300985082e008043bd002df080120800821004a94802a1bc0d8001eb469b400ae0802a1302d900805403d3f8006608031ff03654c80e00290bc006c74038c0052945ab0007419737802aa0803cbf0003b4801e46e19800080d0d180016080006b0800455040c8d000c0805fa10045b4801a080076100bbd0801e0803fbf002ecc808a080017f091c00805a4d05c4002a7b27080004080279b069db080900800481026eb0800e08021c701bc8c8082080037705b4d0805008012c10084508016080132703c6b48104222184004004e0cc000c0802231000e4c817c08016eb003584834c0476f40008598714002808000e501ce84806e0801aff0045c88046080166f006564823c08002411576fc80ba15a400007c080164507aec8801a9772640166024be800140800cb90041e080100377400050080042d95b2a0801e,
  0x80d50b0004f4803608002ab009bf8800a0802173000bac801e080056500550880bc059600003a9748a4000c09a8e4006e043cd8000a0403bc0062d115c000601891000352388764004e05f7c00198083310028203ff6c00de080028d396450801a0800d030017fc805a3fd1a8001817c368003a08429df000444800608005fb0288d880140df1500006577ae40018080007f080020b082c3d001e080082723009880482f8e38001c034c500096080187d0393248048080069d099e1c80125362b00032080ef6b0007fc802a0800a8581c248801287485c002a08000b308001cf05f3c1003008029e90aa620804808001df080058100d9d1007208023c502500c833c0838c0b0005548028633dbc0044027b3c002a080a52b000248802e0801e0109bf7c802002e48c005a15d44800580800eef006eb880f0080457700faf8805008003fb00daf8800408873eb0000c0802a,
  0x14e56c002633cc280054ce24b000300800a9711d9d0803a081741900198c805c080a03f0007cc812a02d2d0037202b884044012e9cc00a28e5f98002e0805491002fac803c1bbcf400183d5f6c00320c1e20000608031b1009814802a080041917c3c080d2080016717ebd480160850791000090802403a8d8002c0804f6d0065f080066460fc00160801ab10009d8801278b0dc0098025ea4000a08000b308001a30397b1005c0c26f80082075a2c002a0ab8a000186669900014086ee57000098808279c29c00480800f0700425487bc08001df01ae148014035944000c0808047005df4801e08060f5000340803a0823bb70000b4802c080692f002cb4800403feac0104052c1c002a0803b53056db080dc08015910086888044081abcf0009d0809c53402800040804451000db08018173ee0001e41b70400323250c00006,
  0x41a90005a023db400e6082504f00065080120801541004e34803442c6cc005611f848004c0800061080007f08a96100cc080017b0180a880d40803a6300046080580800445011af0807a0526840046080007108004070854d10044080223913bdb880ac0c2f10002630a84c002e081828008a0806e8900078c803c0204e4007a080472300e73881a2221f1c0314032ce4010607f4d000020802717003f8c80640352440008182e9400acd2decc001411504c009067fccc010e3b23e8002a0858f2100008c805808004b196384c802408018b90031a480920804207000668803408001c9174180801e08000b50501e4c020080230900221c813e037828001636b0f4005a4f360800380273f802320821e4500032480620803be1020530800a087744002c08072d701454c800a08097870004508024080009d0800139039dc90044d9bbc00010059220004e,
  0x31a0c0012080004308001193290f9000a08025cf000d1480f834f81400040802db3062d0c80a8082fb1f0004bc80120d5e5800665092bc002a1675f80036085c2f90000cc8216080022310fb90801482763807ba08002810921e480180804c6702ff3480382c2b4400220830bb30003908012231fe4001409f11c000c0804115029c74805e0801aff07d130802008005932ed650801e080cf190005b48064080228708460c800e082dc8b000070801e01e52c0012081489f0022d080161b5fc4005406c2340006083544f00009080080820885000c40809c0803c0d0042288028b7c498006608054c500d6748140080020b12ed8c80cc0800373011eb481f2248710024c080038bb3b16882580806d0f000fc881b008001d308003350136d9001c08033d3031a10804408031db04b6288004022800001e3a48bc004208012d10024c0805408088a50022c8801e14ec8c002a0800cc700b41880180805a7f00d9c88054,
  0x22074002a700de80032ceef1c003002060c00e80393e4029a08005f30044a080143399e8004c080017b11f0a0802c080496d0017f880840812a730002808078075cb000c00b60f001b0084d31d00007080120916fc00103a538400f2082e075000b18805e0807e67017f7c800e0873547000170813003a9500020b074f000960800277017a74800427bb44003e4114a0000c1d516800f08e823800100802327000888804808006cd01c9f8800c081ad890017a0801208306a90007bc80a2081b1c9000558808402b830009c08002f908004d500994900a8080739f00490880c0185cb801d0080082101d63880060805a5b00f3ac85080804337002fdc805a081b9b9000378800e29bd84011408009ad002d34806008d926d0000348006080def50002f8801c0801b7300171080de080013d020b5c800e08012b300edc8802808007cf01df288056080521f0003d4800c0802a25001b34800c,
  0x1a51802140812cf70001508128080008303388082200270c0016ad1e6540004050cac0072172f80006e146adc001c80c6f400200819e2f000274800640f9a000640800ed500130880380217b8008803f8b800084e6e080036065e7c0024080022322bf4c801001a5140006080137b079158801e08005930837fc807a080a3b7005b8880a6761874010a09446cb000038819810d228020e36b7cc003e11585000780801a1706d0608040070860001a084904f00026c803c08002dddb99bc802803e81400cc0465fc001e080ed3d0026108380085a0c10002308018080028702cb608018030230000a0a4964000e080458f0007c0806408001e73775388060691a880020080454901bff8800a08018710035ac801208010a30168c0800602edf40044035cd4003a08038ff0063d881a40800d5500ba90801408073bd0116488046,
  0x8000b301995c801408559f7000314805e08155d700081080200814e5d00059081140802ce1005ed8800403894000320801b4700d16c801c080050303cd448062080410b01dba0801c35cec8005408001330800287083d01005a080279d000aa4806208000650800115073b6900ac53835000441695b8015602c594005a0e67b8000a083364300006c800c3117fc004e08006d3017580803808014330017f081da1b53740580080037108e224802a0800bb7001cf8802a09aa42500000c801808f1fc0018080ed37000b6480480826263000b1c801e442f98007204386c003c08019fd0009cc802a0800db70029b880080807703000968800419d7c0003e082f19b000a0c803a399d50003e08046f901d924802403afac003608002390094a0804001a3a000380800de700d790801008007378a5f708012ab45e40122080044973d8588024081e2f50000e0810c04cf0800e4080035b00ff0080268e0e9400de,
  0x80bf6b0001e0805002ecc000be111b4c001447b68400b20800d210036188056080ac401aa0803f4100ffc88004a1eb300024265ea800080d5d880052080118100783c802a0801087004620803e284084005408030fb01ae6c805e0800089080017b040801000870b110000a02a864001e08001af328b60806e0801ecb0d34b48028080a5df0001a48014365d1c0004248d0c0096080047f0d8738804e08048470015fc82600861a450000dc801c0806949002d6c800e080547100032880460800a750a3524853c0802ce90030a480460808c47002448807808003f50293288008080fa7b0001b8800a0803be3001be4806e08089fb001388803a08047510006e4802a0800c4102d1e08014080007108000d3488399006c5c852000345c8ed800660800e87523584801241d5e80018727758003810000490e44a8807206aa3c02b608dfd802c0081b96500047880c608100490000dc800a08000c7027fd88012,
  0x8001cf0a0690804008002ab006c30800e3547840042080046901fb1080060800b89003f5c80660825b5b000bc8808e2c9f1c0056080153d024c708054080013d080021d0313b9001802de98005a08005990ba58c80180809247005f5c801008001bb01bdec803c080094d03510c80020f0b68000405853000180801b41022080809202a7dc001097d40c02dc25a1e402f41d0acc03600ac0a400420800347013d288068080006d070d088016081b2d5001b54800e474f4000242bd54800a60802c09001dc4804e08020ef0008d08002080076103cc1c8022256f6800141eb0200030633ec0008801be10000208002bd080033500ab2d001e0800f2504001080a217f4a4002422e434009c9b02c4001c0804723002b2c81be035d08028e0b00140192087058012c01dfe0001019f8c0000c0802f0b01ce48804e0800b9b00443480501f598c0046,
  0x95958000608057a10216fc803c08013af034e6c800626c0b8007ed49784001808029bf004134805a0908e800080945880012080042d0207ec805e02b8d800ec0dcdc0001208005770037e480184e3c9400161ec540006814359001d808000890297c081f401fdd8037e0832f9f000214804c08011d700b69480ae0800c5b0f004880080800abd0061b8802e08191110000e4805c08000c102254c814208000ad08001c104d641001408025bd0022b8800a538e9c00b68a7178001c05c8e0005c1007f8001c08029ab001e30803808000e579370080100800dc7022c20800e080021d01207c802808e2b2300005480aa080360500832080e8080031d017f7080a829b20000a20800359029f7c8026086f01100007080d20800d2b0dbd9c800a08013eb183e8880240eba10005aaf850400780e38ec00541082640192080010f176100832a1a1b34002a0800bb91548788044,
  0x8016db142bc480040e1e94000602cbe0001408004c73849c880300aeb98001202941400180801b41001abc80040801e3d13de4480140fac0c00ba23e720001208071e100055c801008e854002a080139f1a1a08803c080020908003a901db51008439835800e408002e71a310082a2060c7c0040af470c002a080194511b278806812eb18006c08002c569214080060efce4045a0813153000a8080485eb390001a0800445018074800408071c9006f848030080059521a3d480200a0db4006001b31400520803c9703d4d080da0800dc7089684801608000a7024e70808408043b50097088026019c3c001208101ed00075881c2080ba0700193c80a861229c002e03430800da39fe8c026808024050011ac800c72188400a8080af750001bc8042081b9170008b880062d86c40014080ff1d0034e4809a08008e1001dd0815801ba600186080079d007acc814e,
  0x800185307cf8802008025f9017c3880a806aa18000c01d90000a20800a614946bc8102084ef35000088808a0803c6b01d4ac824c081d0f9000a9c82e808001251246b4806c0800b2d033bbc807208001c10800313045c81000685bc7c00220ab7b0001e134c9400140804067002834801c0800265065b148084041ed400e413d6c40020080580300b90c808208007f72a9480809ca2d7580078082929900016880120486e4000e4b9ae8003408016f90532b080240810e47001068841c080fb2d0001d08028035fa0000c0800139080015108515900140800b931d4920800a082dfd100078c800e905cf000880802335022aa08042084a1bb00012c808408086ef00afa4803e08007270099088118080fed7004728805606179c03ae080332b0248e080162ec5e4001e11a52800181d26c8003834f4f8000a08a413b000024800617d4c8001e0801f4b0012fc805008007b50d8f2c80280811ae500396c802c,
  0x813b610004ac800625e308006408021970072308056080010701a23480585e0e9c03d421833c00ba1c2638001e54bb9c004c3bb17c00080801de102c44c803c08029ab030a64800ad0a448000208001bb027f4c808207e900002a09c184500000c8044a66a6c0018081a34b000464802408337f10001cc801c072054005c0800f5b02bb74807c080014b0d590c80720805e730002a08006298f2c0038080b62f000e9c800a041550008c080089b0dac788016bd4eb401dc34e86c01183423840216689bc80038090bd800720804043000d0480065c4958002a080451300058c8054080570702a53c806a67108802e4cf0800001c6f7068001408008db002660804c0f5bf800140815cb50030e0803a081e04d00014480fc080ace70031a4801403c874003a080022d0e0328801a08136790003f480780800abd01c36c80a01bb13c0066,
  0x81095d0009dc8318184714009a080065b2f61c0800e080050b04bdcc804011fd8400120801669000f00800e01dc6c00040949ec00540800fd910569c8026c07df8006608017e9006e5c803a080587b0128b880980802ed3026c98801c0800e4b484a40802a894dbc00140881cc00520800ec32fad20802c12a9d8006002a6b800a63d03ec00260a52eb30000108010080d0990052b080120fad940096080001f080028309840100b690d21401c6244e480090080325d0097388254253e4002aa24ba6c01100cce5c9000004805a0835cbf0000b880120a0d48b0000148016080ca690004c8807e0426b4005621ac60006402ecc800120801499061fec800c08034570791ac8012080051b007b78813e08c42bf00003c803208002e7330dd8803c080015d0b662080280800df30834f0803c2c37d80032082dd4900035c808e08036d103940880440306b001420804333003c848344,
  0x3ecf400922bb5b000160a723bd00000c80a8080027708613c802a08005cf00d440800608042cb000e04802a0802abb0005a08048077eb0005a01c974002013a954007e08009a94411a08046024324004a0802363010e40811215f924001e08005fb008b2080603b112000680805047000bf080060800fef09267480060808077002968804601a78400260806d7f012aa0800c0801ca3001c48803a0802fab04bf5480b6022bc8010c080069d06ea908248080013313a5c08106b861940014080ab0d000f9480040800bcf05cc7c80020800aa900a280800caf6828002e289adc002408001197c011c807e0c3078006808012fd058ac880040800443034fb080060812d61000234801809e9c4000e08006550024c8803c0a4da00052080045d018ffc80120800c95005c28803e087d7c0088424104000808006ad079124817e0800049055140806e095ccc018a1a09100356,
  0xbaa44c0024080006102f3dc8044875be40040036a2c00c6085ae590000f0804404f0a800d839d6a800ea08017410023cc8690080704f00241c80220539400006080044f00ca2c804808532d500003c80200805b6702d99480100801475008154802404803c0116080476f0121f080120800503331d14814208062e9001308800c600690000e08031a900065c80400872fa30001748012080176304ecf0800208005c91589e480160800b15116a608012080025700b154805008008ef001c7c808808115c001e080043f0100b080060c39e4013a77503000d60802e1f02c4b4805008236c300133481d8027e4c021208001c975b5f0810014ca30001ec526140026240e0800540802cad000ac08046080040729de4c8014247c6c000c14561c007e0396e80064a91eb000504c8970003418a57801280802ff5001d9881ce080044f027704801c5c02a403a8,
  0x8013f3022c08805008025e100cf98807e08001a500f74c803c0426ac00ea272aa0007c08257d50001c8803808029050014d881a801d988020008256c70001d8800a080e1b5001a1c80b00800b5744f5ac80182915ec00423bc540000a01e99c000e0800eef003ef0812007b71000dc08008230040c88030080009d03b0888008081174f000778800c3d53100018326ce0002e08001fd080041b01451500aa08001a5042c70801c86a558016a08001cd02fecc821497cd94002a08115d90002b8800e30e77c002816005c000250bb580028d625b8002606d7b4023e080d9d3005520811a0a2084000eb4ee900018ae76600024c81ef800166d36d4005c080107303173c809408000c5032c1c814c358abc00be080062300e0b8806c0801e13002760803c0800bfb053d1880020803fdd001b5c8024065ffc0048196f54002a43adb80016,
  0x80cc9b00164c806a02c5680042080329f0310ec801449e274000a08000c7080010d07852900840800abd001b6080500800bfb0847408060080f69700020081b0080006723ae60858e0800c310490f481b0cb3d7c00242ea1440018c4ca5400908d166c009a0800a2142be3880125189ac005a01ab80006c080555101a238805c0807f3d000410803a05be9c000c02f274002a0804c1b006c3080140803fd3001cb8800a7e1c44003828d6cc007c0800f5b2316fc801208001bb06448880200ace307000008800a0801d4b00270c801e021738006608223a50001bc804a0800be9008be8800a240bc400cc0cfce401a608026ef00086080100567c00048080040f0076b080088c992002ce08006c500225c82284f7d2401b6327a3800f007ed08000c35b470006201fe04000c0805bf100512c802a307060000c0802159006758802e0800a8b012c3c8012,
  0x298df8004608001df0c8eec8072131a18002408023f3003b1080200f763000640800d8d004db88242161c8c003029e394002a080069d0151d0800c080037700b168801e080047f03ba948024082a8d10001c4800405202c00380800bcb1258ac80489e04bc0036d87be0003c08013ed008e28804e9de01c007e08001c913237080ca0800511002f1c816a030d78001cb4e010002a0800a6100d3ec80020819a47000128801870e2d8002e0801a35038034803608000a70800185062a6104ec08015f702efc882ee080011504488c804224cbb80086c5881c00180bc404002a121f2800240668f0002808044ad000780802608033670020748006053948005a080152921656c801ec5a158002808001b70442f880121a8f14004409f4551000014801208023830018f88028a44288004808026270190c880320800a7b00157c8046027df800202531f80006,
  0x55f23c0026080244d007b98800a2748cc002a07d3d00012080099b006dec8062025a38001e0aeaf4003c0a0b74007c083ee370000e4800603969000840821d15000078803268ea84001802044c001cbccf34007803c264001208003f10442c88018083c6050001f880a401bd90005e32bac4050019fb4c00100800f4d0027b48054082e88f0002f480fcd9269c010808007e11692e480c20895057000020801c080c979000168800203c01c00a208036370014e0802408000c1060dd8801c080986b0080a0800608005510dcb8480240801619132b1c80180802063000c0c8050083ab6b00013c80425a3e08006628453c002a08008691ee338804612ec34001a08000ef0b89e8803451b55000de0801ec7051774804abbebe000480271f000340cfd380240080472f0023b88168be300803a808008150f5688808c10000256672b08024,
  0x496dc0070bea514004408011d7002744800c0800da3039a1c80660377c0035e0800cbb0165cc81140800277044bec8020080155f0025ac80482f2c64012606afc0013c3e8218010a0826e3d000e74802a0199a00030080014b346c0080460a7d3c003c080017500e7cc8044080222b00254c80280fb15400321b1640000c08002ef09ae9880a80800a390050988042126604002808009e303c87c80140665cc00360a8ad000480803ab7020c608034080af430005e880262c815c000a08002ab177528815e08036e3002684837208050450012b880460198cc000802ecac0034080122b42d0bc80d801b09c00600c04d4000e0803c970010d8807008098b1005f28806c053a90001e02d90c002cabcbcc001c4ee5bc02120800d3d00c1c081261aa0ec009a11cac0000c0b3ad8005409a680000e510e240040,
  0x2f534009008010fd005e3c800627aea00004ae77b8003c08000130800043587a61006c08000d31877e8805a52cac4003c08026830009248014080240508384c800a0800bdd00d3e08048080016100c63080f83b83a000780801d2300c670821608002336440b4801c5171f400327bb82800060866b4b0000f480700598bc00140c56fc00048017ec00c60811881001200801e081b7750000e480780c9a740012081f2df000a50805a092acc00c008000e908001c902fa5500200802dc5001384801008001fd523a6480e4080062b402e0483c20804633003c5080ae0807807000a7c814813119c029c080011504ec1480280800d5500119480080800223013dfc8010081a885000e1c8062080388f0117c8801e1039b4002e1f0050000c08003770e93b8803e0801c8d005b3c80101d4894005c7724b4000a080c731001b3080180818cc5001e6080140801e130028b8800a0b08d400120808209006240801a,
  0x7bf10002408001cd0510b8804e08090e900029c8036444dc001b0080254b0939a080b8677d300074082951900005880580811e91000108804210000473fc42c80a472d444013208001e70a8d5880de08048b900afb4801608003df01c2c0802a0803a1f00b58c80d80800db731428c818e0850a0007e2a57a4001c080092b03ac4480840802965072ef48038080063d3204ec811a4b01c0040608000ef5208cc80121396b000260807b770002ec801605c7d800020805dc10152cc803a08001370230a08002066a340034086ed490000cc80cc08086a7000264807a080020902546880ac0801ef70337b080e48177e800145ddea00022081e39b000a44802c0812407000e8c815a053af001760800125046864809039ec54000a6bab10004e3f97ec004a08001390478c0800a08041bd0561248026a7eba0004e08045f700b554801612b4180020080a2c50001e8804e08039b30043348678,
  0x1685b4000a080392500d7a08062055ff4002e08006070cb1c08090094c2000180800757a86a50802a0801dd70b8c148018385b0c0032062cf8007813694800040800e7d101f10832a08041770047dc80b60c6fb0005408011053887d88172195a5c02120896ef3000020803408007730799c88090080037121ffa88044bde7b000d008000c1081330802608015bb0cf5b4806608030bf0014c8801e0800c3107a15c815c081039f00047c810608015830361c880180413580008081cd6f0002d8800c5a07000082080b89300026480080800ad92c50f480460801709000ae08024080132d171258803e0802be7000a3c80181e79dc004210a6f8019008000e9011aa880900800d2d095028822e0e643c046206e358000e22ea3c00220800dd504eb28803e4f4e7c003a083f28001a4aebd4004608093b30004c8800224f4640046080002f080003d0aba69000c2229900020,
  0xbb1400002408214cd000078800c0819db900012080f80832923000050808e0801a8900b6c4808c0b051c007e207f80002e080061f54279c815808012af008f448004080949f00951c805cd184b40012096f7000b21f41cc04868f29e0002a1a26740008080696b000284801e56fa80011802c73000b4081223500130880420809e950007a4800e0803f910125388018356408012a01b33c0008080163900212c801608000ad08002690227b900c808001e71029f880120806d0d0064ac802a03ea8000341a95680024470fd0000222f7a400a22d9ba802e6080032900c57c801210002cf0bf598800201d5ac00720807a2d0056308060080eac50002f080244e88d8005e04698c0038085481d0002e4810e08090c1000fa0849e08001e714e9b4c01228a000003a082160700075c802a08007eb00b928802a1478ac0038465c2c0088080a187001fd48038,
  0x8007ed004ec48288080170f0c848c804210d408000a08031f700cc0c800e0853ccb0000588024080023b00afd080160801df50d841480b408001f341445c802a08032d1084768802406ed6000a409e2ce30000088028361f68001e08004a3013f2c80420b90b8002408002cf0d92008036080622100153c800ca32e4c001e08001750a7940801808005510074d08006080279d005ab4800c08033b9013cbc800c901494004e0800a93002a48803c2c1cc0005a2aedfc003eac75d001020805cdd0005a481b408014590e670c80360808333014568802408028bb001dd080543ad718000205d274000408435d90003cc821e08006ad00c08083520802141000a14818009edf7300000c8026d3cf10002a099c1c002e0807703001860800808013d9330170804808005c908aac0807c08001c90113e88032080df09001bc48042080280d0064a08012077804001096d0a400682bbdc4007e080031d0304708028,
  0x3067c001e25fbd001240801039003bb8801450084000360800c6d4f25bc801803ca0c00460de6d8003c08046c9004260816a08242e70000ac8162045c88020a05c8b401ba08000b50800329033a81007e75d7f400420801d7b16e3008050357c200090081045d001340800a08001c1057204803c08004c766528c80060801529000eb88078081e6970000a8821208010691f1c84809c1023a400820802e1f000528802c3f1f0000eaa27a8400340388ec003e08001e708002770094594006312f8c002e081683d0002a0803608021f10022a4800c0c78e40020080976f00a2a4801c0691a4000c08021c70124ec832caa114c01d401a264000608509b700004080160800a3988683c802a0800035058740801e03e16c00d80806c5f00183c8024081f33f0003e48018022374000c080006b08000df10a4b5001eb4fac8005408001990127e08080080441701fde0809602792c01ec,
  0x60939c00bac5a240002008000355ba900800c0800edb076d08822e0334dc00346166a4004e080006794c93880aa30742400e8083796d00063c80e60806d4f01ed88828208027b300918480722536300060085b4ef0000d080220ec514006608005f30cde60809608066b50039e480120800199a41e70802a08002b37d9a9c800e042aa0002808001b102769080728561ac007a080681700d408801608253db00051c805a0a8d98001e08a6b4001e08000471aefe080bc022ad80022080422f000534800e080a76f006c68802a08000df010054820808006df11d29480c20800e27008e608046135f84006008005cb004ca4801e081dd5f0008e880366a0884003808025010a0c9482a60800a1f668810820a0800aa90021ac81ae08013491a34c08026081f46f0001e4807c083e3f30001ec80060801951001230801a0803173028d148028080156b0306e4802c102334004608335ab0000a880060848d8500006c8008,
  0x8000b308001eb05dd2d002ccbe93c00040801e6d089eec80140829a2b0000ac801e08058d502f320801e0819b3d0005e48018286b7400460800827136038805a08006d9013c5c808403ef3400424fa0880014080944f0050008054080fef30001d8803625d6ec036602eee00132080020b014054800408007f70036cc80380811b63002bdc800a07533000120a526400d8080008b08000b3037d4d0090080703300291c8350be2904000a08004cf003138808008018850009c880160800c1107704c801208005d5054738807a069ab4000a08439a50004b08044459398000a39483c003e038608000c186800024a021384023002251c00180d6b34000608011a101751080ea080010d025eec80280816f390009e480060804dd70370e080360c8e440012080a2290002d0800e03757c0090080711500bf0c80543b3d34001002228401a43f06cc002c0816fa500075480dc,
  0x94c89000380a630000723d565c009a0801b2f00cb58802019eba8004e3083fc00120813283000118800401a2e000389ba7d000340800cb5001848803e05b97c013c08009e30d9b0c803e1906d800dc08005170071a081cabbabfc025c538f7400c20808c470003b081545ab538001843e078006e086a14001208088cf004718802a1d818c000c4fbf1c001c0800c2f0cc594800203cad0001808002f90057e08088a9a13000c8086f76d000040803008324c50003e0802801d730000c08006d3003078801204dc04001a080a1a50009a0807e0829baf000914809ad56e100092aa5094004e254d50015409a201500001881f2b1752400b4261114013e08008338fe2c0802048a300045a08028d5009324800e0800115072350803608042290005a4802a01a350002e0801c8b010734803e02a308003a,
  0x3bad8000140800c9104b488800c08002093332c0800a1dda5c00300800125035a848014055fb40004912ffc001a037d98000a080510d00030c80180b373c0008080041b016244804c0225e40006080010704b6f0827c08012cd0eb758815808001d302ce5882e808006c500600883ca080332f06656480ce9f52280006082563f0000dc801c071b5c000e361aa8001272c34c001608010510085f880303aa2c800080801b4100090880100801c81001de8807862cb3800260dd794003a0820dc1000078804408a6acb0000d0800608006855f1d9480100248c400cc233d3c0012080c179003498800808e77550000288040080868700244880f6080026b05f58c8294aa600403140d700c000c0245a4000a08002a53e76f0809e33d1ec00160a7aa80066062604001e5dc900004e080006b2b0d7c80847f2e1c00de08014d500bfa08018,
  0x1144ac00100801843008bec800c26b284005608ffc2500004080a246b3ec007c080268100867c803008004cf055cec805a08010bb12879080065b4e2c001e051048001e114c540036080092313e300802a080036db35404843e14b950027e04f82c002a08006cd2c7fe0804004026000060801f990099fc8014089651d00006480120800fd1046df88004181800000c080678100187880624e37040034085fb7b000054801209c828005601996c002208436d5000048800834451800b2044814001a0801ec708a4008028bab310002c6531e801420801aab0025bc8266080b5990004a883300baec801b6034714000a0801a2d0112988032080062b027eb48042081075d000740804208011e70187cc802801bfe400260832c4b0001608046083495500033c803208012730031d0807c0801c4b18c1c8809608000539eb5cc804e0809af70004b0804e080094d61ce3c802a,
  0x775d00040080040f005790802a080002f28e09c800202a118001c08003ad052da0804a10fc0400a02ae64c001205e758001e212874003c045d2c00ec0800fb50742e48108080c9890006d4801c19e72c00024b3410001e08795dd00011c802e08008a5ade3988020d61f78003608001a501415c804cbf177400c63b2728003e3bd92c0094061b540234080007f08000830c983500a2080a32b000cd8802601da5c0006081c98d000f808022d0194c009e0f640000520aec9c00420817b93001728803e08011a100e164802808001d314420480c27ab0b8003c020b3003420802e0d0008e482ee08000592402b0804005ead000484fc3e0002631f444004e04503800345975d0000c65b5480044080ae8f0002f0804c080010103d0c8800c08000b5a41000800e08007cd00dbbc80120801fb50cbbc081c008082850003c0800e,
  0x2b5f00038080102501f0a080b40804d1b01fda880d205a614000a08000d3080013d02298100600800c6d0168c08054080003b118e18802a8d840c00140805a4d01ac5c801e08343270000a0808208e370d00003c800890517c00160813f6d0032a0807a0801e6d00fd6c801073542c00c0080425502e11c802a210a3800020801d950018d480580809995000624800803172c007208042070347908030031e5001725f507402960457a00120037f6000be08006490625bc807e080044993c07880386905f801d409bfd43000010809c0b83e80066024c5c001608064c7000ba080485e88d000e0082682500095080160800e170c6f84800e080114739c878804cd5723000360a9f24f00000c80d808005fb8a3f54804e180b580018082de7100055880240801813008dc080060d2fe4033e080f74f0001588448028cf8001e29430c005008005b309fa4c804e0801625000dd08060,
  0x238048001656283c00020b48c80036325a2c00700801b3b00fb048002080085106ce3880341148a0000806f370004e0ac3b400700e315400e408010a50367a48084080326b00587480382d831400163a9c3800480800ae741fd788012086a43900003c803e06840800a8080036d008d68804811cbb801c2059a9400d293683000880804717005ca080720800f43004104800c0801b2517c55c80b03f8fcc04e608027af019aa88096080157f022e94801eacc810009a08011630801fc806e26e90000040928c8d000018807e0b80bc000208005ab305c78801608000e9154a7c800cc090fc003c28c08c000808086410006dc802e08001a500e0708036080060d0b8cec80300800851013b3c8078345ef4011c0d9b8c0012262dc802bc08012970096c0812e32c71c04723c3000004201acdc000208024c50098f88034,
  0xdc2a0804fa058ff40028095530500000c80720807b170033308002093b840004080262900fc9c8032690ee0001cc36948001a509c4400721ced90002a080de5b000b44805e0330c000060801c1900c8c48036128d48002c01e2b00048082296f00016080f4be8ee800ae87933c024e080138701eb808042080052701405c805a0837db90001d8802a08250e70001048034080096bcdc08c809608003b91979a0802403442800500d87d80046b1c954002c08005b30a3b9484260497a8011208005d507050c8024080229100daf4802407911c00c608000f10667f8800e0804997000524803498253c00240800c950013ec805028391c000a057af80002080881f00af6c80e4082d49300053c807008023d5005bec800c0c192c007e080002fc02bc8805028000055c180880ee08016b500b394814a26f80800ceab5264016e080f69b0017c0803c,
  0x7420800900802149002ad8807a91c68400342a327c001a080021d68e748805a0801ecb000964802a08005d102468080823efd3c003c0800029066a44803e533ff801142d6e20005e2ce4640038083ba5900029c80220801639005b508014082e5e900090880160800301258d8c80f60832b990000f083560808f9f006b0c81f20e9da0022608006c50035f480560824173000458803608362f500004c80120788480012080443b002b4c807202eb1000301d38f000b8cedcc00054080035b013518802002a5a800787f33e8000c0837d7b0004f0800a080b6ed00054c800c8ae784009c0800a9742c2dc805008004ff00a5dc803a08002830c86e880d408008c3adec1080ac080162500db18800801a3d80034080032b06d6e0808a080029504bce48044af790c00cc08044a10004e4822e07b11000ea080010d02072c803a02dd0800300d41480030080157f2fd3d88048,
  0x80db230001a480020800761003f88808aaa46dc001e0812ae70027888082090b64005cd5ac4c00061bb2c0002e080ba6100060c8008080d32b00029c8352722190001405a728001c03c2d00026083aeaf0000bc80660451280016080276b001944806209b8480004081085f001440815809506ef000010806a1ba14c0402534af8006c1136a0003e58046c000c126274003c0d5af4001e43946800640a77f000a8c99f00004401d66800160800b658e8e4c801219a9b80020080238f005708809a04b5f401da0800115080017f02d3010036235bfc0092182830007c8df0480002081ab550003f4803c08077ef0002b4809006ce7400c40802e5705df2482cc09cee53000014829208016d9009fa8801a021ae4001811e0c4003c08039eb006a6c808e0802363004ce0804eb28a44002c0b1f0401ba,
  0x812f710002a0804a08036530072dc80dc0853777000054800608059750110888006080080f0a36bc801201ce7800500800923085a388006be919c0022080013709100880140803871000400803c0ef6a8000c37af30001e0800955001ccc806c0801b050121cc801008004a9079d1c800ec2d16000102e0200005022bd60024ab0f88c00c208e7c801180277c800205149d80034086ca8d000030801e084807d0002f4803e023678005a0800ef905223480e41db93c03e4621aac000c08017b300ac94801e08003730044208018aab2d00006d6cb440016080177b021ac88012611a8400720709b000180800dab002e8080c008000bf081600803c080070900700881380800b3f01a4d880fc01c6e000140b07f800060800fa105ad3480300829dcb00098c804608000830800595020401005a158e2c04b008000b506d79480020800665002878801c403ef0002a,
  0x9cb388000c08002514e85e0801208008dd0195e4802c237ca4003a0800335080052700f0f10086100000dbeb7c4827a2285700168080097100ff6082ea100000b74b784c028033f24006e477320002e143994001e38bff800960807be9004d1c804808001b7180f0c807a080f2ff0000f8801008070bb0009d8802009c058001e14bc1c001c05eca4002008018d712829480940803a27000bf48048032b8c001222fc68001808052450003d8803208aeebd00001c80648965bc002602b60000a86aa450000c0f83980030080058100bb58802a0bc782f000004800a03b37000a8080824f005280803c080b477005b688008080402b000a5880182662d8009608082b100023c801208012bf04ec2880281b1f980054080181d05ec808236082725700015486b2392490001828a8800002551af400a806b0ec0022080055d0060a88012626ed40012,
  0x6265801b0080884300b658804828648800142acaf0004609c303d00000c801408000c7051904808e08416ed0002a0801a07259c001214cc68000c081e305000af080360a5dcc0036082b55500008880ae105334004208001a5080023304e1e900280820363000d6880546e034002a0032b800032027fa400540806f3d00b8ac801608019810603d88488626038022808007db04e8d8802402c860004808006a300b450803014df5000245ffe58007812c788000a01ca040026158158003a08004ff01ea8c802a1b2310000214dcec004017607c00180e35a400600804c5703383480de080024b4ab6e080620c72ec00de080a3a500992080049d7ef80092138c4c0040080070904b81c80141bc1ac003c080040f04384c802e0814a0100043880860a8f1c006a0800329009df8801208056f3007b6c80062dbda80018,
  0x8085b700057081500802d7105cbb080322ab20400d80363f4013e08005a70083c0814a069d04057a08008f5040758800e08012b50055c480180e5e94001608005db00f84080300802dd3048360806208005bf06bfe4800c05ae540058279624000c1a759400300800e6b008dcc801408e4cc000a0800061075120803c0806ceb0008e8801808053e90002b88012d397f400082ca8bc006c0674fc01ae08001fd00c57080560266fc037608003ad28c968817ca3e58000520807a270028bc806c02b14c00c8363ea400460801cb7000e888002080015d047bc48084080243d02b1548010080030506eb2c801401e49c000a0ef880000c080136d02b2a88012080048b0167c481ac1443f400c008013c303b77c801c0800fa329dfe4800608039bb000a088080080059f014c488010080d9f7000108800e0813c69000374804604d2e000c808008ad04ba70830a428754017a,
  0x8001152475bc800a080035535c1c0802064a000000a0804e1700be8c80f8232c0400a20801a4d020e18832201977c005c0863e9500002c8120c63df400462c36d0003c0800679bd8b688006081285d00084c80240815607000264803c080247f00660c812c0801979026784832a80910000380ab8b0001e080017f0483dc800a01a7c0000c080899b00c2e880120800607009ccc80080800fa71688148048322ea4000a0800161080025f018c91005a08001eb00e04c80023652480034290d30004a6a898c00188c851c03ee0705f001c2081331f002ba48006080032b08004a900f601005008001150800137022a21001e0802c870006ec8010082307b0006cc8008092745300001c803408103bb00021c8018ae0804001458c62400360b15ea500000880180aabccb00000880120804067009574803c08017f301999c800c080022d009304800c0803ed7047ca4801c0972e40002082314700025080c40214f8000c,
  0x80763d000ee8803c2c1750014008000c7080021d064df10286080001113d814c02a083a69f00021080020a2a34002815f3e4001a0802fb30040888018d4538801120800047080008306771d005c080009560523480b438190403520800823002fd0802015a4b000100805fe70007b08002087306100008c80480800c1102852c8016080017508001a501be1100120800095049c4480120800fef0082c880021fed1c000c08103e50010b48030080187f22ef04806aa8205800a28f5c1400da08017410036a083060bd10c017263d2f0000c08001670bf2c8803608001c900b01c801449420400108fc30400a8080013710be64801a75b4200054089147d00005880fc18bc00021008008f507196080c60806e1500268480a205b1b0003a083cb9300003c8014080793f0001f4803a080001f7d4c0080541560180024081948f000150800608011f5080154804e128fe8002008028bd0cec6880880803a4b02c8088062,
  0x821e450002f880041262a000068878a4000c86e74c00504c208c000a61de680048080671f01f278816e080065514c1fc80440e751400e80801e170016bc80fc1b8cdc032a127188005c08006fd00d9c08006193624008406ed04000a1c2a9800080a62e80018080f7550004b8802208002e700597c804808003a117fb74821c080480100909c804a0a55ecb000008805e081a3f30009e4805c080009d08000e92aa01d0066247fd8001e0bdc34005a0ce768006014d268001808067e5003cf880160800f592b92cc803808c894500001480b22a62580056518d34007e0800a99003bb081bc04ebc801020804219001cb482c20889d89000090802405d7f8000e135794000a02a048001a1cdecc003a080442300345080480800bdd0138c080320d8c74001c0800a6f02f604801a036850006610000f103f55c8102027460004c,
  0x800ef901fb3480360971500042734cec0036080006d080009d040d01002e01b9e4006e08000df4ffac880820acdc6b00000c80020801247000dc080300806ef90063a08052080018d172dac80544a1bac0014080074f08008e900289d008a0811c9b002338804233f40c001603847800540800b6504de80800e0800e571add8480e80807b19002b5c803003b25c00680800a216bb6048294080af33003b6c86f60469700004056d18000609c737700000c804e08de74b000060804478eb780018080072703731880040801e2f035ee0800685a13c0006080599f0008e8800817def800227c1904001a080045502cbc0800608011d130b74c802408000a776ef44802a0802b970080d88076080007116f38c80140800c9500706c801c38b2fc000c05c6ac001808005a700284480382f6854000a042180006e0800b113e44dc801c0800d2d4bf11480060800e6b0019e0803c08052bb037218811c081a73b0021b08264,
  0xb320c001608149a5003048801e0800d0f0734c480360800f29001c80801e08003f11423bc8080124534012401b50402ea20ad2800fc088fedb0000d082dc0800acfcec84880cc5d5ae00066053354015c0801db7148d6c8004286f8c000c1a56ec004215ee38002001f5c8006a08003770171fc800c080759d009d448014080033508006b9008b2500124cccc000040800907153c48802008005db0080688042c366bc000a080280300db6080308a5100003c06b1a8001e080044f037be4800c4e4ddc0044080267b0188fc805e0801ca30bd5d0809e08005b35bc534800a085406d0001e0813e08004bd029d548086024bc8003a4a2d4c01380805149000bdc80300ade4400f02eeb04058208008ef0031b0801401cb88002a134dec008a0800371028be080120802bbd001f0c801ec610000004081141f000648803e0881b270000bc807e08067030002808012,
  0x10000590796e08048080043f02f5b080548d64f80038c70f2800b404fa30016c08012d1001b4881040800c894207108036036044002408014e709da2c801608004492683b0801801c0e00026a22dac005808066b900c9cc800208040bd0004a08010821d00000608002f90be68c80140800fb5208aa480dc080448301617c80d208072d70081308008080057721c76080165140d4002c0e3144003601ab70004c08007e12f5de8800c080305b03da4080363471fc0266bbf1680610174828002a10000116a8d2c802410ef54007a0298d80054439df000280697e0001a080110b0f481c80121ff4d8007c0385b0001e08001d308006ad00a9450044b5d68c003c0f29a4004e0800949525a18804c6de1e000560800529af69b48012749cf0000a0878c400ea08027af006c788044080a3e100532080040808c810064088056b1d474006c,
  0x8004935855348048080a00d006b04815e7bb8700192079a8404568f0140005e01f8cc0066bb573800366c660c0018080092b07ec2480360800407671430802401c338003e0b3ca4005a08008f93b06c8807c36654000f802d0d000120803a150089e4808a0898b4b00003880ca04214400080800257290dbc8004413a6c004201b3180018080038f6dafe8803008021e5000ca8811c08001bb0954a080600802f57035a20807c084627300004881200801d3f0016388104026960041a0751cc0076082ca95000780802a082d94d00008480260811e3d001720801c0800053032568802a0801c55000e4c80540a1b20100000c800e0821ca30008b08006895c7c006a08000492fc010807a053ccc00fa0800c410054a880b687a24c00180725e400040800e3b0019ec8012080006d085200804409e403900000880ba08017c90029ec83e2080050b09d5c0800e02b21c0082,
  0x81682b0000a48048080002508001bb0729350004080236b00084c801e01eaf800780801a350071b8801e080006b03ae0c8012024b88001a1da20c0028038754002a08015f7009d80800c20b4e8001408006df1706c08028080051b03a650801e044424004e0812fcd00016880200803707008a38801c0800095043620801e080002b05a6548036168948007808001850125b8802c6bda900028aa0160001808019fd0164708066085d59b000114803851f3ec002a21db200010080099b00fa8080c2080f56b00027481ae0a22a0045c080503f00d308802c01f3700016041ae40014509d7c00dc08000df10497c800e01d618003c0800d130a16f0807c087eb8002405c610001408034d303a328804808002330087288040baa1e8015e0806b390040b480d008066e30039cc809c0800e21044c04800e0b0ec23000008802a020dd40024080138b07eeb480180806f7d000bbc8010,
  0xaa80fc009008003470bc6b4803007495c004208053ab00f9e8813c03dfb00396089cdd5000024821c082e13900026480200800ae5001d84802808007cf02e92c806208004a90030588006080195b006574807e021dd0001208003cb0078ec8006d50220000c03e698006608005ad0480f4805a072ec8006c08102230004108030048a10008e080023b0670d4809e080038b522e08808801dfb80030080033b004b18804408009f500cbc080280802ba3007e90806e0802225014104805808000c5027d2c802a08007c3037230803208005cb006d9c80940802e2d08b0bc80868b9b980010033168000e08052c70003a480c6057350015c101d8800ba08020a100135482100802a890023cc80fc0826b9d00025484028be728000a08005e700a53c80020807f1500b4d080167d0a84001e08663490001f8801e08010af34f11c801e0883deb00003080061388dc00780800377052134804841affc0074,
  0x7ca9400240800dfd013b54801a48b81800540b4ee00010080000d08003e512a981003008023a71283a08054d82c580008026e58010c1ed47001c42ca53803d8080008303fb78806a08087bb004614804e08000d33724c8803c0800e5701e750802c0f6f98001608adab900002480081648cc003001a98c0004080ac4f00123c8026080010106d568802808010b1001ff8801401c1900064099e880030081b10100043880d201dde400120800b1100738080560a06940036380c08005402c140003007a9e003340800b6501fc9884da080018d0097d480b60870f69000178804c2ce5c000120be2840060087901f00018c8008118ebc00520800bcf00187880080a4ba8006a0816cbb00105c80905d51fc0044a8d874001245c69800b413ee5000040cbfb80032635e54000c0f2b3c001206be58004e,
  0x8d2e0500005880302d5f48002a943d54003a020910008a422cdc013a04ce680108080512301031885d6735164004608000970800133074e81003c0262680044080025713c18080481ebd7000340802e0701546880121c1d3c00b04ace34002e08002bd7b9528801814bd2800380804d0f009208802251d7dc0038080045d09638c80360802d6500050880dc08088eb0142b0801e0815da900014480140800089094b5c806a100968005a0839dd300072c803005453400620932600004103ab80018ab8fe80084080001108008710fb5e101760222640388b346cc00a20818aff002760809013248000240800af3373638800228dc84002a08000c18feba080a8080092f0c7b10807e083be8d000134803c0803b7b04cae480340800e95002c4c802a0e5320001e081b08900026480d2080055d02268081ca080023304f72c803c082954300026c802a0804bbf001ee0802e,
  0x8fd1e8001e08001d308002590081bd0028082ee950004a4800e5bd690008871718000560809085000284806c2d6904000a08079cd000468806e23ed54001e302bf000760800de7102f84803008017a500750c80143f1a5400ba08004630038a88102080cd1f0001c481f20802897002300809a0fa614001806aefc00d84cc3ec00424adbe8001e08100c300120c8018cdd8ec00140842d2d000554821617b19800e827ea48008408001b108003b9033e7100421e6cb400b6080033d1a3ba081ae08012cd364e6c800eb0799800460800bfb00c114804a0804325000ce880180f6d4800c08c541801002b522800c0080438b00283880c80aa4a2300000880e80801edd09b958801e080022d007c44812608004fd0800611005bb100325515b400040800329154c2c801e2daa58002603ba74001808039af00d12c80060800059226f00809a0808ab500222c804e025b30005c,
  0x85bb4002a05c688004401e2f0014820d3c0024c082920900010881bc13d610003e0801d4b0b6dd4803609f06800460802ed300291c800e080f26500026081ec25a4e8002e75ed9c001e080149f04ddf08002080085901e43480c6533fe0000a08003d102c04c804428f8c4001608016af00115880186e2e4800540803e5702220082040800469007f3880aa08010910091248018291e6c001808022e50473b4804c08159970000e480febf50d00048080586d000ca080c44fd9b800c00aacb804200801f990766c880064b8604000e0801f7b000a90807808077b3000f4080100804639000420801a4feb9c000ad7f5c800960373d4005008010fd00319c804e0802dc500ef5080041ddb8800502000007282748802a05e42c001808002cf0b833c8006057bc8002408038990009b0800a0c60fc00bc0f127c027a08004eb05571081dc,
  0x8013bb297be4813202ddd0039408005db007848803608016070836f48192229cc8007a9f3d0400fc02aff400040801ad5044ab48002056fe00036997e0400960e80e8006a08008cb16e93c80120805a6701989080720802b3309b0ac803c811944008c08002230395cc801208001eb035a98801808017b32a3f688040026f28000208052190024f480d008018d7009174801a1a2af00018080011b5350008078079a30034005703003c80804577021b008004a777c80050080007108001395639d9001c0800ed505ffa080300248400036bdf42c00b60802a4f0007e8808a0230440028080098500efdc801a906ef0002808002e7015c008002026444006603e390000a081281100221481a608071150083b08036180e8c005209a74000320802983010bbc8030080175d001994807e814d00001808003ad717bf0802ab52f5c002a0bc4c800be,
  0x803341000cec802e08448250002e8800c08001df00c4e080ae080067906914481140800b6f4e97ec80a8777c6c0036080944b0002a0802a14a3cc00c24b03580048080001f080023b250be90084022f7000302118d0004e0879f40036082d733000068803008002dd03f688800a0801279014dfc800e080922f000358801219a09c001e032338002e080048b0036b4800208002412245e8804e092bc404d80800053080006108b97502360803661001240801c08002930e5818804408050a1017c0080840263780058080c06d001608802a080678101521c8012080d8e9000a50802a080521f01b1448026080021d032e10803016ea30007208004bd01f81c8118080046339762c801a08099290002c880100c53e800540800fad48d2c0801e0ead2c000e0807b1d001318800c0803a6d00b21080300c2950000a0cdd040032298208003024434800fa080066516fcec8068087b7010000ec8018080649301244c8018,
  0x8b05c000608000f1080015109c469002a08000970e121c80323fd900008a0801807000df4802e0802e79005df080260809319005cfc801646f158000811292800481d031800040800755008af0801a080214f0040cc804008038a705ff34805c5fe8bc002a83cdd0002a080017f030be4802808a642100006c8006080048b10c200802c684d7800120800119108e148012026660000a0800c0b01730480080827d3700059c864c080341b00111c808c0801e8f00292c826a6f5d0800180808329002d6881060801c8d1cb4bc801a08071330004d880345567a0001420793800060293e400600809f91001e7480100801da71213bc80a20800b1b00fc7880240dc2c0001808076f100a4708012d5a5840018080006d08002c5049615002c080a30900e6d4807203218000dc08005950175c8805aa3e6240042086e791000030803e7b328401660800fb3193c0881748d5d6003240af7e80062,
  0x69b7c800245495c00004080003b093498801e141e3400cc080184d007eb480ae20f478014a082ef330001d48188034a540190080434f001bfc82e208002d7011b80803e10532c00e45d47fc0012022cb80046080ad4500675c809e374d5000e80801bd7051180800c2bd20800d40800445025fc0800602b6c4000a080024105b0e0801e08003cb3cf834802c088959100009480222478a800200bb828001e403594004008005e700509480860890df9000040800612c68c0004080316d0041f48048080266f06b2ec8032113fc800dc08000df0438008032044f0c007201b668000422c4d0009219ee74003c23875c01960802519007e188426080085f0601ec80140d450c00420800773007e508004084d0800300802da10606a8802c08245c5000070801008200b10000f080a805b740002c08491630004188046080492b000dec830c,
  0x82013500041080720826579000c148022080bd610001c8800e3b97a400420803be301a0c8808408021350c9a40805208993a100009c802403cdec000606e568002c37f01000040fa638000cd35690009608007270599c4809004406400024b9100001808f96bb000010801008003130662108066098549500000c801e084cb970001988104282860045625bfbc03ee01b40800ec68c9c0000a0800d5546ef548056260980001c08051a1000588800c1a77500068a58320002e289524000c080025900f00c80020800f29174358807c08000ad080035509a3b1001ed93c7400140801e3d0bd62c800c08083d50019dc80540806a8d00029c8010d6275c000e04aef0000408000e30800265038329005c069910003a23f31c002a080006125f788803c038c70003208014b70039948084035b34011aae4210008a47ff240028080d4e10004448002,
  0x22b65400182cc904006c70620c020008255ef0007ac804208003a100b360805408033d3000d58807e023a64000c9b634400121ffb8000160802c8101c6d4801e081172f00121880200800a7b0067a880ba08008210b494c800c08034810013f48024039f5c002208107db001440804408050350183f880121299ac000408051a300c30c808036392c001e0424f0026a0813ab70003ec83c4063084003c0800a390922748048856974001402a11c007808e3ac007c080025f4df3348054080391d00081c801a0800d5500aa808046068184001a080e449006740801c08000717aefc880c0080f5c9005ef88090080150b00478880020a4164001677e0f8002a0800e350a69d481040ad45c005a2dc7a800724528ac004c0810b8300014480620802b3f000958831201eae4044e019cf8001e0350ac000e080358f014930801e0bfb0530000048042,
  0x805e2100ff80805e0a4f3e500000c8078080006508001cf035f050068080042d030cc4800a099db0003808000b309ed80800a08655010000248018080121d01d3c480d408006f7002f24806c0804ecd0011fc804657ccf007a00803a87007a50804658f35c000e080254f001058800a0800301251dfc80b648f96800360803aeb0014548088080008b023dfc803608012b502b56080300800071232c808014085b6bd0000688078080bc330003688034080033b3f0300801a081920100213480280a7274001214a948000613aa54003c084ad3b00018c8008269ee4001201f72000ca099004900000c8012080035900b388802609334c0018870b74006a06c0d800140fd8700018080016f0322c080a64dd2ac00200804c4b0003d4808e5cd9a800429b56ec063c18f7bc0044080266500fd24801e08006cdb8db78801008012974138f8802a080003d080016110e99d00120803e23002c408014080187700a9588016,
  0x4ccdac001e08015250126f0802a3cae8400861da550003628370c00280f450c0026080011b08005bf023fc900a834c4a8002e469644000608002a1074a9080b4080003508860880300985380018080d6850031f8800810dfd8001c08ad675000030805a556c440122176ca8010e0800f0b39f0d482460805213023b90801e0800bc3001e6484c20802cdb021b9080220801669278f4c806208009590036888016c450b4000c023e140032080c4f1000ca0804608140770002c480540800db727de6c800208084f70002a8800408022090232e08006080c8ed000e4c80480805f4701b30c804e0f0bb80068081a96b0004a8801c0800aa901b960801a082349d000d6c8004087dec000801c0fc000a1800005d4c4008018080115908b23080680802a8b000b0080100ca4a000604079a0004808001c908005ad00849100068c697c003c57a9ec0084080041904df1c803606bbf8008c,
  0x802a550014208006090d9400280832621000564804802b79401a4095d65700000c803e08000d30b6c30801c15bdd8001208000e94120bc80200800ac100718c80309a676c004808203b30000c480426a2da0003c080006708001394ce359001e08011d700c0ac80101b28740018080085302577c806608b470017608000e3a9e38c8736080227302afa8804e2c3394002019ce2c00340203f4004e0805723005208803c0800259010c20806206cbb4000c0d5b74004009bd3c005403de6c002406c8dc002c0832e4007e0807a5f0053808024087bab70001188004b328f0008c0800be90462c8805a083a6a9000224801e082855b000cc8802286f1840014076c9400c003550c00d0080060704032c80fe43a320001210000170800065855b75006c08002dd05122480e80eed0402a20636b000d01fa610009867c04001d40b31c0d0000088046,
  0xbf6454000c04c8fc00060f7bd8007a08000fb16617480160802795006828803208003970240148096484268001608016970018b4806c050fc40012080013d381c60804e08006cd038a0c807e026b98002c90e2d000b80800b57102a8082720830d690002a4858c0801615001b9c80a408005515eb11c8046297630003808ddc0001e08007272572ac8052080080f0d2d20802008002410078208064073788005a080008b024c3c80441c89dc00180801ef700a8f4801807dedc00163f90300030045d50000c0800b234c402880200e1b38000a08075a700270c802a08015490b535080bc08001671dc84881660800aab18171c80c6051120022a088414900004c809c0800115079024819602dee8002c08070ab00a79082d0022c7000463b5b6c003e08b16650000288022080045506a10480240802627000e4c802c08001851451fc803a080a29b007650801a08009a30a633c807e,
  0x7300c0010080206311a5f4801a080006552f34080a008212b3000c00806e08002a501795480460800b99005cb8804e080653f0035948174a55fc4002cd378c4000c661ebc001e0dbcb80066034bdc001053804400200803cb501886c806c080bdbb001114805a2b7ad001080800a8106f6a0808e853a6401c2342f00020cda21f800163676bc001847649c00780808617003684807e08130450001e080bc021268007e0800a9302b34c80b208107510000d8801e6b2ecc002619eec0005a080da5d00097480360c2da0010e6ea6ac012c11e06c00760800577005c4080026de1e4000a734ec8005618ec1400b40803067061c9c81860a827801860800a31001cac835a09c02800180801733002bd880164a9eec001e0802b8d0647708060080017f026d90802c08033cb037558802e02943c007208010c1008dd8807e,
  0x80158f00455880304eb4e800400eb638001e0800b23004e3c8072030b58001a0c34e0d000004809a08075910198f0808698893c0030080614b008d04800a24ccf006bc080c8290006c8801c0f90c0002a06371400620804601017e2880102a9ac8000c5aed30005008024cd00aaf080e40808911000a48800c080c5db000190800408016f9000d08803cdaa3f00024080015d68242880020229e4007008012370014f4803c11214c003c080390101f1dc802408082f100029481100555bc00427a7728004c337b30003215268c004008002f9004bcc8006081190b000720801a08046c700062c801c080386f042b04817c087d1d300002c80700800469104154869c401ff400606af974002c564c74001c0800f53019f8c801e080013702ccb88026487e9400520800edb56bc38804804f248002a080118d0b0cdc808605196800240800293014ef0804e,
  0x40ffd400a4085c3bd000044810808003d703deac8010080127300942c833e0801763163120817e0804729046a648048080fd9f0018b480c62ff148005a13e0fc004a080121f00de408046227b8c00900971ac000208000e902f7b0806c080421f00aa4880040800fa3014c7080922770e4000608000d3038080806a0b1864002c0807e41000364809a080033b009ae08092082cd130009d480602ce534007c08026530d7cf480da3184f0021c42aeb801143dcff002c802c6a0006608007c30044dc806630c10800f8d87e98004e0a4c2c001e0831315000640800450f3580054059bb0003608003fd00a50c807eaaa5e8003c0804d81000510803e0800cf10043e48004055fd4001a0800dab0476a8803a080014b0204248002308680003c080b2a900174880340851e7100006080026af83400be080020b24906081a40806d2b015fa8800ec0460c0072,
  0x60440004e0800c890763cc80340803bf500063c80420812079002988802a0803c8903ed3c8018081f73f00057c8060080040f04284c8050080395b00094c8004080115f00e70c80420804717000348801e060aa400627af4f8007808003590055b880040801a2d228270803ccb719800301a0928004e0800a9305dc548096716c70003608075e500c63c80e40800071115f44800203e21800303c9c68010c08051970019808362c6b53c01981e6ae403224e73c8002c0800b5725a9508070080044f292e30804e01c38c000c25a79c002c645bb4003a08008510e83b0801a7e2abc000c08001cd00e90c80640800773006fcc803e0800955017f00801c080001f0800223138469402a3cf72c002608001f7009e9880484488b8006a0817c8f0003e4804808004a9181e9c803219dc50003c0802f2703ea08801c9aba2001140800cf101d9b8801a083e5970000dc81cc086bd7100012c80cc,
  0xd99880076082e3c1000234800c08000c7022e6c807208000e9080016f108bd1000c08000ef38b4b8806e5731cc00480934d2500002c80340807ba10005c480080b4e5c002a04b3400028080aa35007470802408011834b133880cc08005272a8e5080900802b3d0008d0801e2cd054003c02738400d40c9d9c007267e3b0006c030718008e7629cc006e08005ab00b12081442f4d7802c80800a9f0bb4b882d2155e1c00164e53580030080169f00e6e8801208001c1093f6c805008004a30bcc14801608000fb080067f00e2c900020803c5305dadc80222ff5e0002c0801343027a288012899914005a1a5e5000e4ce2b5800640ad220002a080125f31842c8066080002f08000430dce01008401c3080032080037320f1648456080011971099880060801e170333ec840e14e0c0004008a59df0000c080241b1578007809f2e800200d5b38005448eb600030,
  0x22a698001023da38003e093a9400120c25e8004295575c00d6064a88008c080017f28a1a0804008001f32caea080ce39956c004c0800295bd14dc819a081a123001288807e026d04001803d57401900800c890015e4820c4a401c00e808025f7000a14815e096ca4d000028815408000e3080041b0238210086080499703ba7c8024151d3c00400800d2d457d3480300803bff0013148084b97324000808003df008aa4808208002ef02031081280834165000080807008013ff2083208002026b7c000a08023f301a9888024080016102cdc0802401c1b8005408009d9d0c470802c08f43800c40e8c5000200800a57068bf0800a0d7244004a0a38693000008817a2d3e84008e491c88003c080026b209d00808c0800eb90ef2e88342147c04041e0204780048080ff8b000fd8801205987400081585c4000402c064001808018b32263ec801a,
  0x8001bb03bf588074082523b00037080480812b3b002420803064e380000a080010d011a6c804eccbc1000360834e6700006c805a08003d100fdb080d4026d3800540827c9d0001a08006080021d00837480240802fe701151c8016080dbaf0007e08066019e0c000e035b28001608002f900873c81200ab864018608f880016a080006d29bef481fc0bbc8c01100802f0b00599c80d208000c1083bd0805208000111292f4802408d7981000024805a0886b3f00009080480800f4707ddc080cc07e6d800085dbc38005a919b04000c15e9e4000a08046270048d8801e03dc44004a08001b1032548800626b12401200c36f85000004802425995400044bc9fc0026100000b89558080820802eb7017fac80c00d63ec00922376f800360800ec30015ec80e22a490803604a1588028208003d1019fbc8012080028100e940802abf4804004e086b8090000308014,
  0x583da800220800a61898134801a0a0b10003608079730003748054260ef404260805507002d1080582f38e00042080023b4c080c80660802881001b30806e067c3c012608003f501638880f60803551029af4807608006cd006210802a1cae44002c0c04603000004800a08021b50835508204056748001e027aec002a087ac990000a8800c080013908002ab029fa10006c3792c002c0882abd00004c805a13ca48002408008a5c56980801609cf24001a05cf2000a2080314b00058c801c429594006603f4f800200802da10009688060080075100f698809a0800137016dac804801efcc006c0800277005ebc803808018fd01396c801008126f70001ec88dc08007e18f268c8020b4f7f4002408049e701096480220256c8004a081e30d0016fc800a0802cad00fd808020230b400004091608d00001880080801fd300a328807008000d308001df0da8990054087ea000140800cc725b0088010,
  0x6b07c00960817d4d0016e08008077ab000160800f95001524801e62a918003e0800dcd0809cc80ba041fc800a8486c6800100800649111fd880620801bd700ac3c8010080c7bb00024c803601bf18001e0800251c525e48048850d34009e6ddc5000dc0800377145ab882e410bc70004251c35c001621e1c0005a10476c00bc1af74400fc08002e314c0448064302ab40032080006508000670365b1004821382000520800989031884819e0801e1318018082c008019a30dab0080ac08003290800355013519002c019f1000162eedd400480ae684001e1f6518001a067abc004008001df08009ef0079d500080540c4000c9e31dc003a08045a30016f880960800295080044900864d03f651a6b000c204f69c0048080252700625c801608016b50012f080140800295005ea8800a080f6eb0048fc802402d9b4003e08734bd00005081360800f0701cd04800e,
  0x187ad8007810c618001c080048b056ac0810a0801fa50c58848022081ad5f0001c88098080568f013688804208006f702d8848066221e2800f00897b8002403d6c0005a0800a67036bcc80de08210df0003708016077fac00069b743800180803ae501d778803c0876be90001b080440806b39004088800c0806e4500187080e208001af08001b10d7e2d01ec023f6402782892ac004608001c900ea78809808001a300ed68803a08083e9004c148030081b037001c5c801227e7300060025b9001080312c0005c228d78001e19e66400040dc644006208c4d09000080801203f32c02d008392d1000064800a080143b024108800808285df0000b880dc08003f1003d20800c1600080002080a2b30046f4805a0800d1300827081560ea25c017a4522100030080061f76ff70814808000e901f380812e08847ff0000dc805e088a6b3000048803c15747000064a586c000c,
  0x81e9cb0012908008080002b080022d108801037807c79001ce0800c3118fe748060bb66cc008408008711a4bcc80b208113dd002dd8805408000a73ea1e08006096f991000024802a080708d003fc08104080039711f5a881368d54b4006e1e7c10005808065f3000240809c06ebf80014080e54b0009e080460802bcd0059ac8086029768001e08002f902107c801661f9e000262392c400ac0756840014119d74009aa1b86000540800d850078a880060801795000b4c800e080068500e630802208013d510689c807a052438003602c924014e0801ca501b69082b208001375c38ec80500a388c001c080067900e84480260321c800660413d40106080a4e1001a708354080ae2b000198800817774800120800bb91dae0c8028975dec004808006831e807c804201a19000d40837531000118801206bfa4000c0f3a8400460806839006540801e08072d7002a6c800e,
  0x86a07f00006480786fd5ec018a09ed687000018823a01c644036e5948c800460919da9000024800808d33eb000014800c02732c00420831cf30004d0808e141b1c004a0806f4d000220800a080045d00665480500800833001c64802e080001708002870fc03101163d2ed40022111360002a0816c7b0002ac800e03aab0006008001eb017bd0805a025a84001208008bd007f88802808002dd1954f880080800595007fa880126e816c00060800623004e58800a031e240006298308006e086989f0000dc800a5657e80378042be803bada079c0038082388d0005d4800c0399a4005405e2bc023e08000b501c5d8800601cb5400f608006110e9070808655820c002e08002d7019578806202d134000ca795cc00182d0f44001008283e500012c8030080094fd9668c800e0bd9e0000c08003fd0f9b68800a0999e2b00000c80c20800ffb00abd08010,
  0x80001d112a8880201a1e38000c0800bb9274940800407b64800e0081278b0003c88076080013d07b08480a8080f1e7000dec800608007c905949080180804c7f02700080140b67835000008800cbbf94000126f9d9c00fc08007275c308c8016ba03780426032814005a08a2fef000018801a08dfebb000014800c08005ad004a44802e3398d00002080120d05e754802a08069650160e880600807969008798800a080121f09248480aa080d2e3004c30828008002a105cd3081a40800047248238805c080240b001f90804e80252c002a0800a673740608054082ab6f000a48800a080035bc4170c80900801e2501f50c800c0800a1378c774808609c8200012811bac005857d80c008c09d42c0028080103910881c802c08002a1017e0c809024fd34000c01e17c00dc0800cf11be0f48002080024b017798803a093a3bd00003c807a08002f5864c70803a0800049047784800c109be400380800265069f7c800c,
  0x256e4001e0de460003689701c008e42a158013a08102290010dc804c080006b03d554808601970001960925eaf00003c8246080689f001038802008c00800d0052cf800480802a1d0031c8802c027b8000d208053fb000afc801e080e8070011e08006b318e4004e080048b3d56e8800c5a4d200040080009508006bb01dd61002006982001ba080c07f003b7c802028d6d4000a046c38007808007cf0a1358800e084ca2100013c801808001af00d8ac800a211cf8004229f6ac005008002a1037ef48016a97dd800020810003000bfc806a0800097057f608344080146b0064a880361bc34c000a3cec28000e03ee34001603b190000608007d3057f6c80300800529080062f00339d0132580a4000e6680a8c032a0f602000880bf8b00044d48b580040080057700817881162522cc022006d04400243102cc001e,
  0x80048101ef24804ac9e0c00034078b580006164acc001208000c1080016f047f8900a4080061f0855a082269c6c8400aa13edc0048a08001910b39f4802c5e6d1400060765c80078021ba80030173cd8007e0837bd30000bc800c0815a6900035c80700800509003aa4804e08029bf082ed88020080009d499138800c0817065000770804cdae0080084030b70005c4c90180082080326f00275480120800529751590801a021b0c00d2081460f00012880be084b58d00008480fc080025f080032b00b5a50078080092b4abb54802a0802add000a80808a05346c01b602730001500808411000a20837e04f23c002008000e5191fa4800a15c39000a8bbfec0007a081bd5d00044c8018080ddab0018f4801834f96c00180800d69006a94803001d8940048ac378c0066136a800018080092502f5f08022080210d00971480020801e2b01af98801086daf80086,
  0x9c8c8002e080564b0002f483ae67fe3000fe020614000a08002576ea8a08026080170f0031cc803a080563f000d2080140800eef01b5a8800c08004070c97a0800c5a79d80010080006502bcc8803608054fd02d86480800540140034080d45f00044481b8080085d0360f481aa0802b3f04baf080120800595015ecc80160800067080006d667b010002080ffef00307c8082c680e8003c08000b507458080f84ab2d00034080565d000df8802a4df574004a0800d4f00d4c081cebfe8d4038810f1c4000e0800b8d3098d880160e5c2c002608016b5031700801e0802d890087c4809acd7b50000c1605d8001408176f30029b08076080040f030f9c8092050fc0000a08003fd35cc648042567828001e0800737011a54801a02f3780016080944500057c804801afdc0102066228018c186c6000aa0803f790003bc801834679c003408003b38d26048014b3227c007c,
  0x8044090021bc802a09b938009602527400641b3a14000e3a6e6800420277540054086a14d00010c80760800737133500801e6fecf40096080074b01ba38803c0800a490b62e080320b957c005201b2e800620803b8900efe4802409a0dc00b458fd0c0022080261501dca080140812c49002ae8809c09b80003240800581046fe882460877f5900004480b8089f0400680236bc01d408003df07b0ac801c080153d248fdc8006081aeb500030080380800c610054b080b24472c4003606ad40001e08036e300153c80b00800a39037094801e058a78002a01ac0c0028030e9400968cee4800508b6b68004602763c009608001759f7a4080440805abb00ffb88004066e7001ce8f192402840e9404000a038f88000c0871e0000e0800d030017a4807208024dd0009a0806605314c00a20803f6500323080b4,
  0xb54be0015e094850d000014808a4c32b0000a0843b3d0000e480320801d9513fbe88022990ce4006608057e5002dd8802408003fdc3c6c081680800679119c70806c080a2bb0023b8812e02f51c00720a64f9700000880ae08130d900013c805a080175d0030f880de0802683001414801635802003444843b800be05b08c000c08011ab0012fc801ea01a1801bc080094329b59080140807a2d00ad38801e02fc1400460801b730061e0803808072190025d0805236c02400661d0640000e0803f0d029534800407e7440042c02c88011c08115f9000da0804e525f44003419560c001e0803d6f0283e08038080074f1349f0800c08006230449088048080280d00da0882dc08035650008f084de1146e4018607474800080803afd0015c880040800fd30024f08044080245f009c68800a08034a50223bc8072080029323ead08012080152900aac480a208013ed1fd058802c01f490005a,
  0x64c21000363d19ec01507f5ae4021a08098f5002d9081d008bf3000b4085457700021880123ffc8c005408017b303e79480d80814ced0008848156080033b01ac6081720808c8f0004a4819208007c300d3f8801e082bdc3000144801208003ad0b53688024022b30004a0344bc000c08001a500b23c801e0803091004fa880100805dfd0092b88014ac5bc00016080123700df44803c080017b01040480c008002c501e87c81260f777004920800287006174802c780d7c003cb591bc004c0d9344003e0c1778001819e848001818ef38005a5c846c001e0f7e5800480868ee50000c880300243c80024ae23c0000601d984004605f3e80020082a845000068800cd87b7000105ce9500044191b18003c08006fb007910800c08006f7999e68800a03adf400322652a00018081d1770010708012080f59900013c8076,
  0x82183f00068080221ad0fc005a082c3c9000108800225471c00100b62ec00660800a8b001ea88030085309900007880200e0f9800300800b11007aa881480801ead01ea0880065a1ddc004a5c3048000c0a8610002a0a865c004e0802ea50812e080fa080014b01ee4c81fe080007f08004c702a7b1014408008f50dc09883480829b0700067880ba0801633013b3c80204da6f4006c080b15b0004c4804e08ddfa1000010800a08002f53d437c816408007f7043244809086b4e4006608060cd01c598803c0801b25000cd080220b139c001ea4bad000180804133040a40801aca84b4007c080008b08008bd01d4b500020801181019690805a0292ac004807198c006005363c000c08006d3277f548066081221100047880246b0de00018084d72b00017080100850b49000090801e08008a500dadc802008086b7000ba480224d54d000080801f7b0041c080c0b942c0002e02063400aa,
  0x802ee70592f080720abfd4002e08010e70374d08078450ea0001e0805c05000aa4803207dd800006021674007c0802ce900162c8006216c9000620802831002e4c802a0c7178007c080003d1da4e0803609343f500000c80900f8424000801ee9c003c14a58c001c08007d302e5e480b6071ae801020b15b402fe081d1970002b8818cc5ffd000ae01fe8400140800ad92449f48042076318000444ce80004e01a22c0008b8cc0c0082080fc590000f0802615975400040806817008b448012026598013e39e5d40032080fccd0005688024170cb0002e08006fd00fec480080802c09000a1c807808002830cb84c801608004250dcb1881743666c0010480e01801481233d8022a0822d0f00021481260802fc30016188088a60638016408a008100005080ac235f08005c7b4be0004208003d18bf22c804e,
  0x80602f0005d48046080b3e10044a0800208023030008d48004089d9c00180801cf3000a5c804802081400260812dcf0028a8801e0803841025654802419d8b4004c4cc5fc00363aab80001808036530026d080b41b1998000c1af6d00044306b0800d604607400240804d050125f4800c08235cf0000b480180800071031b548044083e8bb00056c802808020c5006ffc800c0800be901e3548036080007f02caf081405f69b0002414dbf8007808048970014d8812a0432cc00f885f4bc007c080010108007eb0179650030045144001a194438001e08d2c8300002c803c01dfa4009a08004fd007140800c0c34f8001e04a2ec003054e58c017c046f6c03660651c8029e080002b08000610c58d5005a08027c10159a880149871100052d2e90400060800c251fd100802a08125d1001e6c806e09013000100800683018210802a080098f002e2c8086,
  0x2561400560804451004d3080040800a6305cef88006021624000255d5d8000615b3d40034023424006208024f5010c0080ae080d4dd00121c801247a680001ca5a098004a08030d7000bd4801c08b389f0000b4800c6afb3c002a080028109a7108042199d9400620800071080040f0a94c9005430182005621d973c003c080015b021084800e08001cf02b62880780807825001e38810c028ec0021c0803509004cc8800628094400501649cc00420787b80022082db4b00081c8038899f44004208202930015e08004080468b027618801e3caefc00180801d5d0014c4804a08174c5002858804208030ef00088c80280800989b2f914803e0800b290136288082080064d00d7dc80801ac3140010080045d15621c805a03d7d000c8080157d0b79a080240801cb702c7b8804e083683b0000448082080642701708881be08014592d4dcc852802a91c013208001f71e04d8804e,
  0x1c32400180807af9000c7c800a01f83000382316a000280800737056610803808079ab007ee0803a021bac002c08a27e100004c805221fdb0001a27e2b4008e080014b0350a08066b3f0dc018e07515800700ae10803f00800b03051bb8820a05e64400500800239035a64800401c3740002080033b005528805408021f100097080c608009f70048d4804e20bb3800123e53e4000cc0673c0016080033d006a808062021d54004608011630039308020080df33000310803a0389640002080de6d003f68801e0800241010064800608005110c185080e201b564006202e408000a2ebb4c0012098fd00068344f60005e81804c00c008012d100972c83f2080008908001990f1b81005a083cfa300006481086f4784036008004bd00938c801e08001614e98c0805208000670800551025d650012195dc8004213c7f4002608034550038988016,
  0x8060110033b48024082ccc90008f480140c965d100000480a2080050b05546080280805c4d001950813e12c45c010e080586f00427880380803623000d28801c080e2d30016b080200800f5b0011f08036271d2400281daa8c0018021c54004487edbc000c0254b4004e086ef350001b880180830a190000f8801806b3d80066080328d095dbc802201ada800320e21b4001c08007b5015b3480080800d01001cfc801e08003fd0ce810801e08000ef047eb4803021251c00480bf66c010806ec0c012a08000350800623068ac102120f42440064059304004408069df0016e4801e080056500cfd0802a080055700509c81240803853015fe480380800493055e748084080269f001cf480280a1394012e0802501002f9082d4079938002a08003fb006d74809070d5bc00cc08001332023d4809c08001a502bf1480080802d4301e70c804869acc4004268bdc0002262202c0014,
  0x7f1724006004cc2c000201a810000c08008c30020988010290c58000ebe7e3400de07ba600042069424021c7ca90c03fc08a82890000648318171fd400240800c6100e03c805a35b580003402005800780802b3d0009d8800c1b645000301f3830002a0811c03000114800c0b90c4000e0806dc30012c88004084dc5d000060800802783000760800bf500540c801804a3c4002a080008336306080782acc3000309dcef0002425504800a201db140032083cb210000a0800c08043f90060288042084d00f00004c802a021e30004e08003c7065cec801e0e6c1800f60bd02c00a028db2c006c0800209080027703f8ad0186080ec0b000288806608065a10093fc858808000650800067029ff5002601eb2000060801ca3080f54806c0438f40012096a2800940802be70015f080543757380044080002f1004008016,
  0x89b92d000018802c08002ef00c520804c081a863000558802408011fb004380806e02434c004e105a28019606711c02540808785012f348064083dedd0001a4800c905fdc004e0800f6b00ddb8803c08017c900924081740f95280102083177d0000b4835a0860a00090087e481000180801ac90d1c002408038c9004c6c8006307e88003632395c004c0c3a8c00080963bc003c081b77500189480061d3fe00024080346306f338800c080098f5a5900802815387000120800cc700e13c803010373400540205140026080023302f4b88034080050b002d9085520800955080a24806c08046b101602c810a080052701114080a608003cb021dbc80440b10340006105560008808d2d001400909ea7000010804c7cabc800264cfd0c0010082b0850000e480740800c250edd6480520801cc90009c0808c08004093f410880300e9f4800b252413c0018,
  0x800dab25574880840800427005c3081b6080c10100016c802208004b10042608210021fc002d808035b7005290820e0878667000024821617daf8002a08005990a51a4802c96584c0004028f5c001473822c0040080319f0069cc8002805ce8001c0800209cc4830803208017d51db9fc800c0e560c00a008002e3019fec803002c18400620802b8d001f90808e4c95e4003202cf90002408066eb0180c880187b1a48003a080047f184d048044c9ef4401360d5f3001f8b80080025a08012cd002fd483160800d870ae72080240800161080085d00aa29003c080072709c360801e09db840014080103f03ab4c80540804eaf034f4c8024100006dda2a3c80721b8878005808071c90008b88012080120d02b5fc801408004430495d480c0080150b01d6fc801e0f88f000100800aed003030807e080040f0052a48054c308c400200800d692a2024803c08361d500071c800a0b63a00054,
  0x800e8717172080140809631000518804208234b90002fc808e080543b02ce98802001eef8000a0cc084000210000950ccd00808a0800be1005d4c8052c4ee28018c0800c730011d080540a1808033e08089230111f48006080e197000500808408026ad01d578800a0454bc001a08008211ec2f0802808009e30244e080381b0190002e080e79100189c800e0803341006d2880309686f8008406d990043c0800265364b188050080006b080006d048569004c0802bf90172e0803208017cb14312c801e283b400010054ba00002107adc004e080003d07a80080ac08017a514ebd880240233a000860800907001ec483460e1f78000e06f5bc006c68390c00280800419024fe480141234840028080032b042e3480740800a81177554803c080275f002bcc8016080141b2d3480803601e774003c0803be3000c9c800608000290be5f0805a082be07000bf4800c7fb39c004e080953500b2988008,
  0x21d200024080008b0232c88060019b18001808001a50091088006081af8d000384805408019970c98048074019c1c008208086990003488012095a55300000c83020802ecd0021e08064a786380050d4729801da0800d2100af54800a143c1000060801f490011ac80660801087040c688014040510004619cc7400fe0806371000428803c08006170476b080760801ab9074334807e080044500a5a8828416af00005808000ef205350802611d9dc0004080088300285c800c0836de7000114806e087376b0001a8802203321c0090085843b0001bc849e06b2f801f208001a30bc84480080800377b767f48012080136d1f7030804c0800a7b03c82880503026a8000608004a9004a2480660805f770013c0800a13d2d400029c2858004203dd9c001808024df002344800402388c00200806c310133e48052080510b000a9880021af8f4005808048130043d48038081a66b00064c8022,
  0x800dd300a4a8805a82b9c40004174c0c005a08019ab22a0b880060801e2f01c6bc803208028c1000ae8804c10bf3000d204752c01e2020038006403a0e0003808030fd00599080480800b9b0f91a080280800dd5795f90802a3f1cd4007408004250d0eac82e629ffb803726fedcc002a080e6ab005850806c0809809005418801408045bb0350b0803452576800123f5634006208003a1114f408034081861f0000a8802a080150b06da7c801a08c5243000050808aa5a3f400040800a6300d79480ce08005ad32e838800a03a74c000e7df51800160a25c40152211108002e1eb06400320801e3d003de8806614db74002a6b04880096080a11b00016c80c608263ff000a008004081ecbf000108801a3a2884005a08001a52f32308040d169d0007816aca0001a0784c4017aae7d4802ca08060230013e480c62492f8001c,
  0xbdfb44001808008f5005cb4802499943c00b80806449001efc804813e57c000e1fea18002a08041770003d4805a08009e3241d5082820f18140088181c5c046a08006f1195c68804004fae8006c08003370f7530800209c0dc001007b3fc0002d35c98005a08031b100062c81421cd01000246449580014089d80006608012af0041b4801808003df010544802e2cc478002cc2a2300064080021d09e358805a02940c000e16a9a8001004cfc8001e08033eb0124ec8012080009d080015d057979001a2b4af400165a3e5800c808017950b25e8800a083f10f00003c80aa080033b01856080b8080127109a0508038081044500028080ea151dfc003c03a7e4007e086303100002881eaca371c00860807bb3000c3881a4970e10001808002590216e0807c08003c70a7298801e155b2c00080800b5d04162c8048080c3b500194c80a2,
  0x804b1f009c24806608016a9000a98826008026d5035588808a05af8c04d80802113005e74800808006bb006e84801e31b088002208000e900f6e4801208006b900ff008008080170f006530802215143400060823d3d000ae08036080327b000594803caa460c003e08fab5f000040803001c060004208021e9021724801608014a1084f3080180801517029a0080124c4f7c0026080c011004790800c0f5428000a1509e4007408139130014748088080036d04e8ac8074083f3a70002bc8022080038b159fc081a0996b0004140bb5c8000a06cedc003008008272f2c7480b408006790055ec8012080003508001991308a900180801d7b004fc88024080c8e3001860807a03530c0010080041b01686c801e1b663000060c00cc0042080006d40038080123d260c00d208001af080023300feb9002a0854c1900003c80d2080006519d3408026080e9ef0006648082080cad900057080ae080055d04d91c8026080abfd0002a8804e,
  0x910bab00001880140823c5900011080a60800dfd008ebc80c20804bbb000b0080c60802f45018e3c8102080958100055080f408001af408e28819e080059501431c801a081af9b0000e8803608005cf02441c80164675800012081ae8d000e1c80601af5ec00362438100096080094f00435c81320802c77000ea081500800139080022d09ba0101d40805e8b0006d880140698300018022a00000605d92c001e080229f0150c880180ffcc8007e080385301b124801e65dad00016499b84005c8fc65c001608000430efdc080680812e0b000d30805a0988cc0204080475100307c81a8087df6f00005480600801933003dbc801a080247d031c90801e08004270196cc802808006110152ac801e080042d3c8d1880021282e4000a08001df080041b01d4f100322d3c7c0120080653f00026c82be08035770012d0801008e28610000308020080015d01ecd08004067f68005a03fe640024080040f005d0c800810001f30287fc807c,
  0x8002a500e53880121c1ba4000e0800bb701ee68801c91d340003008000b3022aa0800208005d114b07c804608020a10013b081e20803923075554800c0451f4006c01c40c000a08949a50000d8802408016690060c080380263b0001c10aef801be0800b6500336480402b047c045c081195f00447c82460803c71055ed8805a0800e4b2dc0e4800e521ba800185b0648002a08033830314d4800a033bd00020090a70001ed8d1ec00063faa080010020a48000e0ba8cc005a080e95f001dc8801e08089c300b3bc807cd2f15c0024121e9c00140811015002d4c8016080463d020508806204b91c00780808023000ecc805408cbe400600800f29001ffc819208112e500011880c0424cb802ec08001e701bd508008065d80002a04dcec004808073f3005a948010080624100e94c801e1a73c0000e080128f00731c800a08006cd05d8d0800c,
  0x803f3b00c7808128080103d00c2f08016080016108006f100e13d0026080154304e898805e080863f00375c803816b4b4000c071084003638adb8003a08214c00422db2b00002080025f074824801c469bcc00020800139a548d08054080c109000b9881c2cc1a5c00a8090565b00004486b44b875c0022082c72b0003d8803c080029504ec3080061452b4001e0810ff7001c38804aa7f62400a00947ac0066080033b08005950098e9007e08064f90029048018019704004e08023e3030a808008080033d006e50801c0e572800200802d430010b8801c0291c000729105cc0008021b9c002208000e308002870850c900180803e0f000b28800c080187d000b4080122a38dc002029fb1c000a08000c7b80308805c080306704c1f08066080b71d00163480900811f0b00250c800c08008bd162394809606f220001c0853f8000c0708f0001e0832ae50007bc80cc481af40042,
  0xa2984006e0800a21044248805e08022910d9554800c0801d4b000cfc804a08279d100007080ca080092b0a9fec801808000df012bf4806c080363707d01c803008017e90158c4839c08021a10badd482400803b5905562c808a0804a7d000fa88002080323506ef3c802a0c77f00028080005904b42081b802f890019810a680003a080082713a8748072075678002408019a90f0f60801403a2980010d4e7b8002c072dc0006624b3140004080277f01a99480260b41a00010080157d1c410080240800be9019338803290a8f4003a2b2a200020080069d0402a0805408002b3080033b0075990028080006d0acab8806811e328002e6e0c7c00147b637c0040080026b08004cf006f3d009c046b6c00360800e8f0026108102080003507e57c835a39970801e208006550111ac800a02166000a8080082900633082a008407050000f0801408fcc950000288028080d12f00697880023e6794000a,
  0x187ed800f20975a40028b9b7ac0050080a22300814c805a1445b000e424ec480040a7e7b800d808002bd0075d882ae0802d89000a6c80fa08077c5001a2880c60821f530002ac80060966097000030809066c690010a08003014e892c8028080224b01c71c800608002d7173580800808529a3000070803a5a88a4001e2e89c00098080037156ebd080e419241800d608008510059dc827e08002dd005420802a08005030440bc8024080443b004394803a5c8bf0001e25557c00180801a0321786c80380804a450003f480100800bf50012b4801e081bfd3000228805408000a35fde1081fa021af400c4099bc40030080010d54495c803c0801e6d02991c804208001fd00e4a880a4130630002222dde40014113b6400a208058bd007a60810808059e9000d108024715d480022244a4c000e08003770040e880240801127000e20800c5269a80034080031d0073e08006,
  0x85e54f000114801a0803d7901fe58803a081e4750019bc801a080043f19d000802a08000e908001f3013ed5003c0806539000e748036080100f0119d8804e0800fd105174c8160023c3400baaac328028208229c10000fc80440a1905b0000148066ab3fa0002a45cc4c00ba08006f117bda881cc080009d08001334ead4100866d5d5400400392040074080050b008204807e6d55b0003a0800e5701dbec804a0e7208002804df88002a08000e3012654806e080276d0a89b88064080768b01848081760273c4003c080020b23a93480220643c8008440c830000805e34003d208045ef000794802a08005cfb6ffc8801c080227f03ce10800c080154119630880420803f3701f0d4801e037548000c07dbe0035c0801d1b01ec0880cc01a11000785bb920000401f668002a02c934004e0801697005808800e199c4c000c3389a4001c081cfe5000da4802a080358f002a188018,
  0x12cd780034a0a910000808002cf7c9780804808092b900a0f0807004c71000c8080006114e28080a80800bc3005b908004736098001202e14c00300358a4006c098975d00000c80ce084496b0000d08474124e58003a0802cad01646480c0107c1c002408357df00029480262e0e40000a1d2b0c000e6ea310006a0800c9104ece480180800d3f00278480240800d0100ae3c80540811bdf00174c8020081190500262481020803275002c48809608000c5080042703701d004e0865ba50002308102088b07500004c80400802bf90099e480380806869015364800408003d1006f0c80420800025180f90809608006f7061dac80065490a801ca0cfb8c00280800d5504032c825a0538c0018a22074c029a5311980006082220b000e4c80720803983005358801a61687c002808b84cb00003c802c03490c002804d0040078320a6c00441b028400429faee00082,
  0x806ebf000bec802a08000a3067828800a425fac000e302a3801b4080061f24705081aa08a3db900003c80a408000bf080016f0658fd008208080ad000210801408017f30983a88006085cdc00900801d7d19fb5c801c0800fb500c89480440800b0301e3ac806c08001bb00ef6c80340824b9f000dd4803e08090230008e080a876fed0001c08139c9000fd8809808218e3000c08803a045234007a08000bf10b58081cc0fa48800300800cf10707e880500c8048002e080875900750c8080080a0d90026e4825808003cb0f5254800c080be5b000284800a080065bd6c6b0804e0dfe84003e086e78011e0470040032080458f012ae8801c0800061080013d05b4410024029ad8003605f5a40032081227100023880f00801c13024d788240081a551000ff88022081cdf30004a480ea07df700012080c7c10003848030020b74004808005fb00641480c208f6f8009a1e5bec001e2625a800980511a80300,
  0x253e280090b8ddf8005408428b700056081f2042f04029e031ec00002792b8c00e80801105007fd480380994401000014804608000a708004b10197d100681850e0005e0800de50580a48014080281f00653c800426a18c0024268fd4000c080030501809c80180802c0f015c3c815c1a1ad40056021f40018a01cc5c000208005f303fcf880243d19e000ea081f9090000ec800a08005cb32c688803c080020900768080240e4a98007a0849f3700013c80580ed2c4023028f424030402028c017c08001e700b12c80280803dc9000d4480200809f23003bbc80360815c1f00104880a2080201b0047cc80a20c497000120802db3017b9c800408007c9025c14801805360400180800cb50113348012080050b002d00804a4eaae4008808005f3004bb4811a08a40ff0000188014078d0000ee083408d000564819873a9640162414cf0015e85c13c003c,
  0x118a80007203bf6c015a1174c8001408097930002c0807808ea50019808001672ae620817a0807b01017d2c82d005f4c400160908a0003c08015290076688030080009d106788804e08021f102766c8042080017b036d688218adb448010608009ad009a8c8012d361e8007266863400301dc7b4001e06ec88001a080363103d0fc8010334a94001a08000e3017480800408a8e800a4094db95000010802e0800dab5e596c802c1e5c5c0016476c100008084a417000040802e0816d77000144803232c78000ae13e524011e01fe48019408010af00134080280800515491e508024080b2150049f881340801b230f68c081c008032ed00d5c080e403ce58003888ec98003a08000b5147ce4800202fef0003c298c88000602759c0106080075511340080c0915a80003803c9b00016034b2400ba0823c6b0001508164,
  0x82417000460423cc01740806e810006cc808a08004bd0042a880a20800c73004e0c82d081cfcc00320297200022080315d0046a48008080273700214c807e0800859db64908006080085100264480060803f3d0006688012315df4000a080016700a98080422c0e8c00a408003373021d481440801723003b44821c080079f01b7f4810210fe50001608030c7005de4800208031b1052cc0800a52d9f40038a572c40016080024b0075f08008080f56b000a0080ca08009231cd31c81f2080615500994881fed210a401404f8724001c0a8b6b900000c803c08083350002ac8020081348d001b94806c02b544000c096334007608003010e82c080c00fa8c001c44ecba8015a0801c2708ec2c80360800419311178801a08dab9f00007c800408c34c00260300700004080018508001df030e29000608010bb40266c8030d30a940048074c3400449e8dcc003612d378000c,
  0x453bbc003c0800e1747d35c818a0800e7102a900808008000650eba00803a06918c0006467880007e08006fb0031ec80840800be90030b4809809e924006c080f1210000ec80c608000e3080010f0c0d79018a1e509403960802a4f00dcf8804e033a2c003e0850f030001108030112150009408009f50a1cb8800e03c5a400063a7420007e0800a7500356c807e01bb4800be08451c005a080144d0017e8809626be0c00145206fc001c83f0940002055898000a10c0d4000e0d6b680024080fc6500037080160a3be400620813a1700014080ea415f9400584b6e34002a0b170800140802849008bc0801c0800a67007548805c08022b7001430808a0811d4f00137c804e0920e000160800517016f5c8026080017f00c3c8801e0801db3002134800a083a3ed00007880300802ac5002388807aada5d400460800017257da8802c08017270031a08018,
  0x82d2a100070c813cb8f374013208009a31a6b3880c80802777010288803cb9c4d00030080bbb1000dd0800c080127307caa880c408004eb063c90804a080064d006094825656fbb000626082540004080048100d2fc8054080602300843c8084d6601400320800053061c1080300800eed003e50802203549c00320800511012ed8802a080050900b51c80280816abd00171c81760800ec302cdb881a426fa10000c08002834f670881540800185021ed081e8080007102f8608028023c7000363b2314006ca1a1bc000c0800aab004a64801e080566b0020888006081352b000894802a080074b3db828803620661c00086af424006a7eda58000c14a870001e03e9f400a214d990002608013571e2a44803c031dbc0054137bac011808026650251c4827208000dfba5ef080120d25e400ae08022db058330804808023590077e080420803f670012ac801634d0d00092,
  0x8002e7070f708024189728010247c66c0066080004f04a0388684133d30005a080280d0c668c800a0d2018000c478a10005a91a24400120801e4d008e68802a08000d302673c80480818b3f00141c801e0779b800380802e070142e880180854aa900026880a00805675001758803c08008592d43208002229d8400280811b6f000354801208018b3056e98800c089e3a5000030805ac270240006081193f0015908048080cf6d001980809808009590338f0800408006fb2cdd0880140816a750007a0800a0654fc00cc0810ad7002f4c804e080163300133880180800e354aaa9881320800c2f04077c80208d390400a2bbb2c000ba08133c70003d4812a080fb8f003cd880de080069d03440480da0802f4b039db880be080a0ab0001748126080586d0018c08102080025909d4048174087c95b000024801e0800151012a0880980a3065d000008802207bef4003e1295080034084fba10000c0817c08002a500aec8805a,
  0x804165000504804a080016f05e288800639cebc02a40c9da402a2084cde30003e0801605aa8c000c11ce8c00440800a4900247c80164b58c8001e081735700015c80124e4f08003caf61d00090106fb000aa08008153d009c80e20801c8102d5288020080e135000518806c080187100af0080365ddcc40022212490000c0800251681168804408020e30008508028a9ec600002c0641c003a647988011c0309500016a8ac44037e0801391142b7882dc100000d080009dac93b140080800d1300a940801e4ef6bc00068f553800a63a418400200804ce700604c800a026aa800381d2af80066081c50d0001cc802a0803929000418812a083ea4d0005dc8018083cad50001bc80740828ad500015480a80812a51000c14800a34dd78003253629c0010082f3a700042c80780296f400122d89a00002080727700eb6c8040080074b0ebc8c8056,
  0x80c5db0010b48064087537100002482840801a3f124c9485ac04aca4008a0806791003988805e0274140026080018d10531080280acda000180809eb300b91080120807859002a9c804e0803085007710802c08005b339eb18803a0863b530000248042031f20006621bcf40002080006b0cf110806a0800ed10063548056083279d000850803c0800647027a5880c408029d500429083c003d3b00008080017501d000800a1a04cc003608004d518e58080020812e2f0003ec801c082e8f70007ec80381361e4018608f7f8b0000388010080f60b0002888012080080500ab248014028b34008e0800445b3184080061ef30c003e0b09cd100000880b4315910001e0c49f45000004833408027a70020c4812c080281301ba2c80240800bcb005d54803212e308002a066184000a0800773004740803208486ef00049c80460802135002a3080140820def0001b88030080032b0499b8800a5f0fac0020080146b00107c8094,
  0x8017c905d87080440800cb90155a8803408001070333008006084f6c001208018b902d6f080020810ed900134c8004ba91d4003208047ed01ad208058bc1270007a080007f0b1854801807332400900352ac012c08075a100284c817e0898f8002608bb2af00009480280800133080015d24fb65010e0722a0007803111000201423300018080007102a400809c080003538d778802e08090430035ac86546e94fc003008042dd000cfc800c03c294002a5ae328004e0801d951538948044087b3c007802b38400480796e40004080b2ff0001ec803008000c10ab8048048088ccbd00002480720809b9500fe58801a40c22c0018094097500001c80280867753000084800267f0c0005a04a77c001208000c1080033d03584900040c2160000c1bc8b800c80809a750022a880041aa4b00018080007f08004a901cb010048031d1000bc0800209016958801606696c008c,
  0x8000a70d3e48802602bd8c004e2668d0000408010f3000ee880145bb5e00030682280009c8414c8005e16e4a4008c09c1ac100001c80d00801c3d0268a4819a02062000120211ac002802a564001a0804f6d00e7e8800a08007613d6fec800606a51800020859540030080082737a62c807227e3b000640800a8b02821880aa21aaec001c08005ab49bc3c8336080083f335df0801a30dacc008e0804a41011b80808a038694006208ca5d1000068806606a6e4003c26578c0184cdbf0c003c080815300126c800c08003c703bde481ec04989c000829908c001283e0c0000c080448f048328803408005d59a14c08032c3adb400960801bf7000a90807e08126710001648124080060700434480122f67d80086083b92300005c801c080010d00de6c80800801c45002744803c07456c027608e5f3700002083520801af30012b48006,
  0x1f4588004c08000b51a17b08026080017b08001cf0107ed00ea12cd30002e0804fd9016e84810a08007d3808160804617fc3400182b8684005c091089f000014802233efb8019e080c95f0006b4807808c394002008004a905f4ec806467e4a4018662ab88000e36a19c001c083784100017480980800065080009d02bb050202080891b000660827808003fb0052d0801edb9fac008408008a50122bc802a0abb680054080076d00581080040801471014ef8806208035bf00053c80160af4b8004837c03800082313e8000c08277370002c0807e0258dc01387fddbc00280d836c00060a6ff8003639fd2c022208001370170b8803e08025d904135c8034085c5b10000e4800c0afdc400260802f4d00ce808006080092f3225dc80700c95f4005a0828cf70001e0807208006bb00266480d8080122b06e9c482e20858f21000048812805c098001c08002510117008084,
  0x80003b26ea88804a080c2cf00028c808a5690f005d60315d400600801337000e9c8016080007f02fc28804808000e90800167158329004401ad80002a0800a4900cbbc80463fd6e0000e08cf92300004c8042080715f000700806c0d9df8001c08003590348f0802a1ca31c0048042d14009083edf4006608001259985e0800c0808851001668800207d1c400820805c89012000800610d7cc00360800eb968e518800653e29c011608009f5002770805413e2a800782e698800161648d400307b687c000c020dcc001408015bb0016ac80c40800e2f0ff474801e080004f56a10883f20b5f7c000a0e8170002a56c874003c95aa8c006014e2e4001e030fd80024080060d01d0a0814601bbd4032408046010327c480ea26b5e800220aa28c003e2eadf8001e3c5ee4004002dcb400061b05700014,
  0x8036f700098480383ef75c033a09bdc0000e04c484001010845c00200803bff03ae2c802a036430002208086d70098f4800c0800bcb0107ac8012084a5e10003f080420800e875a7f74809208104f90002f8804e02356c016c081520300071480029a0810001c394ff800380802965000998801e11990c00180802b55000844808208084af0098e8805009ce18d00000880100ac578000c08007f7046e60801e0803d2100524480081ddc44001603fc78008430afe001140800599b609e883a42b63d00256083f5ab0003248006053bf800140802be7000bb08006080489b020314804e320d28001e08037df0257bc8016080004930cf008108076950003208007bb01529c811e08006df04cef080fe08458e10001348126d32a2800340802a550cf12080300fdec0000208015c502a97c801c0800b033e2a0480180800239029db4801208179ed0000f0802a7411a40042,
  0x80fdeb00026c80187ffe1c004e08003b33267b08006ad2d3c00280f13bc00020800a63027470803c080346d072e48804e0837f3d00016c800c0801837084134805a175070001c7ad7680068080103f151c588030a487d8002808000e30551b8808408001a50684f08008086ce00030127300007c08bbfa9000048800c080e0d70021f08024159bb8003ea9f61c007e080018d026b7080240b429800cc0328300196080146b09a0bc80360388c8000208002830208b4806419d0340170080a6cf00094484f22134a8006c08018ad141850801608002f902613c8018080059f006c24802002b124007009421e7000024806e0414b800c62be09400282d5ba4005a0964380030080ed3d0023b8802a29b1ac00080801da71509ec801608683a7000168808433fcf00006af4cdc00b609729a90000288094088b9cd00009080b608003dfc4769c83a0,
  0x80f53500040880060801f0d00128480480801777002694802a08094c3000e58801a08036bb0343b4801c080036d01c65c8002051fb800521ddd440008062624000a08005cfc4bf30801808002a11873808072397c7401b207c11801ec08003f5022d6080222cd9b4001a08003ad048c58801c08021c1000ed0800608d5b6300002480247ff62c00060800059069c30800e0801231002ec4800a022c2000360801ab9008c04812c342e0400cc7009ec001a080048b58a3f081da88b074003408b2e40038080050b108c2c8070080286704d7b4816808003df9e92d48060262764011a080026505b86080500800a570274c0810c080cd670088f88006080b16500264c8032080075550b86880400234a800021f912c00280801a1707128c813403b9cc0358cdae8c0198125934002601f310002a0446b4003c780e2c006c080085f1964148022029a480056,
  0x82ec5b00067c800407464c0018d4ae64004a08079d90004a8800610224400360808411000c5080160fc8040026080463d0034b8800c087711d000020809405d5b8005c1b4300005a9eeeec008202614800d208004932a924c8032026e4000c690ab2c00be0b221800f8080361101484881f2080143b0021ec80720800101039c8085740893091000018809c0801af3013f20800e053e84001013346400320802fcf00134080101b2a60002621a7bc0016080013d01d7188020081a465002318800ab4ce64003c043d4c006c07c8e4004a08135e5002ff080d205c9d400060800125029cc08028080007108000df1012b100260805b4900523c800a080e893000db081e608005651c584c806e08001f70cb34880ee4ec0fc00aa080130d020078810c88b8a000082805100696027904000ab34b70000e90f46c002a0803feb0030208004,
  0x1e035c000a080006d5f05c8800808005ad037568801643ecfc001808106450001bc804a0805b9700081880220801a7d08b20c8026044818006c545f5000a608a813100009c82220f23a001800837435000060829a0800c774b3a5c805c01fa0c007e08006b90558f880d204159c000c804ae40012080035b02b3d880cc08017c901a780801e08201bf000c648024084c01b00034480660764300018999b00001c08004e1030ca880240800565946680808c0801edd0014f880600802afb046358803c0816097002570807e089314001608007f7017bf8805a3bfd84004e0802231023e38800e08076df009e44802208012c1049d888038c2bfd80042c9c76400b25379000014054028004642fffc000e080109118d970808e08025d90063cc800e03c72800c40805cdd000630801208ca253000024828808003df0249b48486424ad000180801f85002100801230bed40014,
  0xa3a91700000c819e08013eb0278b88062080588d01f52c8036216e78000651af0400168cd150005009fe500016040c8c0026187bc800420806db70010dc80240803af3000a9c8010225c5400360b6c400036086df4f00015c8036080a0750001c8809c88071000de0804205001eb4855408001f7020adc802408003970047548004080018d189bac809e0d8dc000480bfd50002808009eb007920800e0806bbd00de4c803401a5a4006e080357d01090082e6100013302cdfc806608004ff159f18802c198b9000180804a8700c160803c08311930003f8800a0800a8b74d44480380639440006026be8006c7c3400000a082af4003c482b5c00080833a5700017c807629dfa801c4d3211002ce0803b71000f848146838408001008282e5000e88802cad4410005408525d700027880280199f8001a080003d4408c480284465440074,
  0x83cec80008080010f019d488058080f3190011e8805008011a5000ef8800c64541000307682b001c808001331b68c0808a105cc400fa028518018808000530402988010025e1801442dd800001e08012d1049d4c80304973c4004408008a50038a4803c080000d139304801e0801ad70022d8816601ad54019208043af029748801408000ef0228d0800c036248000608010c90549a480480803bb70011e4819047ec4400a20849457000198802a080040900423c803208330250001c080f408009a902b2a881940e2e70001c080013710f9c8801e080050b9fdbfc800808000b50800449017bdd002801c7ac006e080210d007b808016302244000208003f5193010808409212800f00816055000ff8803008051f5026c6882580800c5f00581883ea091c3c0010762b7c0084080a47500117c803015345c000c08029a7002c948024080ded100018c801a20d1e800ea0a714400a0,
  0x65c18003408000ef080018d143341003c0800c2f28813880440800397279c408024080033bc621e880060bbd3c033c0808c8100334482d603e9f800a8c8fc7801f206edd40034024534001208063410017e88018086bf800140808153004610802208027d1002fc48042c5446800601142e8000208e0a5500001c801c0970a40012c6ac6800cc0828973000270800c08001e703bbf88032084dd5900005c80f408018a7001c14802c0818b9f0009348012649e700004b143f800cc42c210009c080048b011a1880fe08073e500079c828e84aea0026a081dd3d000244803a1f828800240803df30027f080062bf5fc0036054bb80012080186704b9fc806ca431fc000c080a7fb0008dc806e8c24c80016080112715dc4482060800b29004f90800a080064700c9e480260805c6f000550804e02d13c000a08036bb024d20803c08007cd0098288036080214903495c814a,
  0x2276c0040715c740048081c4bd0005dc801e3820980030131ce8003204d28400100803a5b00d52481da07857003e408049d3011bf880cc0801505001d70824808ab02b0000408042080179f02558c801e08012373c470080b80c519000080800de7001180800ac65cdc002c0800f070485fc808205ae700086080187f0015148088080002b2107bc80140d298c001206ecd8001c0801c4b0629d0800ec77e7c0058080062f1b9eac8102b4fd20002a66627c0092,
]

theorem S0 : RSFrame.seg 52065307000000 52065307997390 0x410400000110500155040114111050415451055411155155451441551454410455555451555555551555551555551455454551455551555515451551514455451555155415554555411455551451555545551551055515551451451551555451555551551415555555455455501551555551555515455454511451551451455551545555451455555455555551551555555055555555451455455411551451455551551554455455455551555511451455455555550455411555554451455451455555554555455455455551455555551055455555551551455555555555455551555555554455551455451555555555551451515451555555455455451555551551555551451555555455451455551554451551555551455555451555451555555551451555455555555451551445555455551551555550455551455551551551555555455515455555551555555455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065306991808 0x0 D0 7672 = true := by decide +kernel

theorem F : RSFrame.finOK 52065307000000 52065308000000 52065307997390 0x410400000110500155040114111050415451055411155155451441551454410455555451555555551555551555551455454551455551555515451551514455451555155415554555411455551451555545551551055515551451451551555451555551551415555555455455501551555551555515455454511451551451455551545555451455555455555551551555555055555555451455455411551451455551551554455455455551555511451455455555550455411555554451455451455555554555455455455551455555551055455555551551455555555555455551555555554455551455451555555555551451515451555555455455451555551551555551451555555455451455551554451551555551455555451555451555555551451555455555555451551445555455551551555550455551455551551551555555455515455555551555555455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065307 * 1000000 ≤ n → n < 52065308 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065307000000 52065306991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065307 <= b) (hhi : b < 52065308) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065307 52065308 RSData.cov b hb hlo hhi
