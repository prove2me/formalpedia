-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999623
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:52.73564+00:00
-- url     : https://prove2.me/submissions/206956b7-5a37-4097-b404-d828f827a691

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999623. Every even n in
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
  0x8018b908f3c0802213c2cc00245d6324000c088019d00003c80120802c39003288803e08129b500058c8016091ef00002105e5c00105e185c000c08020c3048aa480980d201c002e0800d8121c25880cc15de90007808677fb000180805a08052270008c4805a080157d00cf78807202e2b400500802abb097a3c83b8090aa5500003c82a209262000c602b724002e7712880068b064f8000a0511a400127a4810003c08003e51b8c58800e23536c009408000ad18932480440397c400b4060f040034080179f03929480ce080b4b50002c080101e0720000808004a909d63080469bddd4003e08004c14c11f881084f7fa8009001a2b8004c080095f009540800c0804a8000e08000df014f84806408008ef4eda1c80361af958001e13a8ec005c08023d50f125c800a2b51b0003c080033502ccb880f881462814f8,
  0x946380014027fb0000453d8b800320224bc000a0894c4f000030801864872000b60812a01000104831008004cf016734809608030d700211880420802ea3000e4c81020801b4f0fdaa0806e0804e790003c48024948a6c001e0801181018200804e4ce7fc000c08000d3208714801cd30ecc006c080002b188364801408ffe99000014804e0802d07000ce880f4080014b08001a3025ef1018c08025730006788180869748004e081e33b000f3c802602d470000614a8ec001008090fd0004ec8002626ae0003a0800c31039fe480140653740030080832d0011b480dc08a826b00008480660800683137d608278081336300059080481ea36000060d3e64001608046d3008cb8802608217e700017c8072ac84e8044ada590c01020809f53000320800a01a69400120ac6c8000208b4ec500001480b8493a3400262e4b4800160800fbb01158c80863473900078,
  0x96bf91000024804e085770d0003308024085dac30000a8800e0802329008b3c801c69f12c004839d4f4007a101db0019e02e9040046c6d788016a4e154c017206bc1000aa0800199209cd48046080031d01b03080445aae5800040bd2a0005082aa8001900802b7b005b208050035b400028098070006e899ad4000a0800dd3001c80802408009a900f4c8801408984fd0000d080060802dc50015d4804008009f5079a94806048684c002c04171400540e1efc0084556ba40058080007f08001510a3d1d0026080003d4a2040801c0800971049d28802a081fc0900173481b28d91d0018a337fbc02781f771404180800be901896c8006080008b047eb0800e0805bf10138ac801808123bf0023ec800a10000293e8c5080080800b57015220800408004fd2157a8800e2157940034026d540078080246b00fe4c803e080062f01c468802e084b6bf00015c802a,
  0x8001f301731c802608015250027388012080010d23adcc80520801e89006450800c08074dd003198801e3f1e3c006208006650b5bf88048078298003ab98aac001208000e96f91b0807a0801c99174ea4803c0811999002314813e2a0bc80042d304fc0010080002f0efa2481da4db470056a080137b152bec801e08002236abe40812608027af010e0c8038080059504e4e48030080183703e62480423104e000280801a2d113df080180271e00050080025f008900800a0800061080033b07edbd4018023ff4000601c170002c080010708005d101b12900780803277001538809c2c09b0001804d200004e0808d910008fc804e216098000a0801e17000a5c807a0800db70e8e4080fa080036dbc70b4828408005fb0064fc8006090f253000028809601a8c4047803d88400444a8894000a06de00001e10b5ac00060800115051b28801a08003b302f05c801808265af000304807208334fd0000708052,
  0x80006d0c2ccc80400807b71000d2c806808063f500082c800c879de400120811f8d000188801e4f391c002a05ae38004e02183c0034080001f1f926c80449d4e4c00280803f59044c1c803c05f4e4002081c4b40058080064964db2c805a08005111a1f008098080040f0037f0806c08001df00afa881cc080023b0721e0806e7f5d1c004c0a040d300000c804e08091ed007bf080c8395fc0020a096e8401a208307df0000d880fca5165000c6232d7c00d49ba92c001209fce5b000008802408014bd351a90804c036dc800060817d11000ce48036080bb5b0005408042080946700783c800e07ef2000cc0802f0b00deb88070025a58001408002d7043a80801e0800cb506a39c801e080014b05f168801e08103490002448078325b2c00640886f8f00003c81c202481001760800abd01fa24819e08000e30119c881c69fe67c00240800cb300606c80022869f00016,
  0x804e3700055c821606a958003a08006d3bbae2c804e0803ad50025c880680800829024d78800a080d17d0006e480c60800295205968808608076b70005d480b80801f9d00405c8006080075502154080180da1f000180801145000f6080260b039c007008f7edd00002480320835acb0005b080c008e1bf50000108010272e5000020800a850545cc807e08002090186b0802e080005908000711c829500080800d8d01b8fc80c60800115968ea881f83cbac8049c08093c7006b70807808044290004e08006081e575000a8c80020ed2f0001602dabc00380808a5f00060480588ce89c00aa08004cd0171d080180802ee70069408028235ef00026dd60bc001c08beeb30000248020a33d74004608033a30268e0800c08000c508002410263e9002004ea58002404330001ea6d7d2401a60801a7b0016a08154083508014c080a351000220829e23f79c00cc085f525000234801e08008a504bab0802408018490e0b98801a,
  0x8009710b65e08024080745d001f68801408001750800223023d7100968bdd14000408003d117439c803cc6d4f40044082dc5500031480301519cc00340800061169c2c802005b2c4006c0823de900023c80300802fd103b61482286e992c002a1d4398000a02523c000608000ad11d8e8800c01c92000061c542c00a20809d550002d0800e080089f012704801e157918006a08001a3080035f046a6500140802f6f000d0c8028c8670c008c0825f070000dc80940800a99018d1480f61a6c40011408002d7080051b0105190008418ca800a00800de77b9858800e6890a401842ee38401d0089abb500001c801208026cb0059e080880803a1f005fd0803c98fe98000c0800d2b2664c08008057dd0001008c9700036050de4008c080146f10b84481680807415000d94823a080949f0009c8818a1925c4001403f83c003c4d621c00b477a014001c080022300e7cc8080,
  0x9278730000108024ceb2580042080f9fd0041b48018157e1400100814f5d003084801408001c901ba94801e0800af3010a9080900a1ab0007e5f6edc001858411c002e3049680008080095f006d488006080042d00a9848036080cd57003aa08064080028300b0e880420805d670003b48060080009d1f4c1c80bc2a7da4009c08bca5f0000ac8022080006d03d1a08032076784004208001a306f2a882e208183410027948058133b84000c0636e4001e111150003802a38000182dbf50001c183fa800800525c8001e024b3c00040811545000ffc802a0802da1004c80801e08000b3080010102b8b5004e080164f01ee288042080023901c044804808ba4c000e0b3698016c084872d0000608084080065b2d151881d03d06d8004c080472f0005a080de193b6c002050a4dc00100e2cd400c8082460500035c80d608082f90098b8844009bda110000088034,
  0x3c6aa400140286cc002a08000671638b8804606cc24007a5355b8003c0469f000100800a7f003ed080720800b5d36b5748036082bc000240847b13000468800817fa3800c406576001561776cc01b001bd5c007a01a9e0002816c4100068080044316c34080180802c8702b210804e0800c11007d3c801e08004eb026228800a08719dd00003c806608602800f00824d61000108826a08022a3001cd480a80832b6900068480b003dfb400ae01a8b8003601e9940028197fac001208015f70860888026080970d0005448036080016f00ab8080b2045204004a0802fb300401880060800bfb0373fc80120e61f800107fe438005a08171e5000174800e0800a1f72d078802a0800d8b13ffc480ea08000c7c11bc080a88c82d000e20bd5dc03d8036804025e080771b007d40804208001a5014c7c810e24e52000140800f5b104f088054,
  0x6cd7000100806295002a3080260394e4003608885800c608000a70800373034e0500b408078e500085c8012080017f2285c0802808021af00165080200867c01000050801c080531d0032b88140a4a7a8002408025e100191082ec08013430032588240080048b0240488114080ddcb00093080427bb9ac005a058548001e995034000e080f60b000ce0801c151608001a1afd4400485d7154002a7d1f10004208015cd1956ec804208003550049d8809003945800340807f31017340802a080031d005a0c803c0806803006c9c806e0801ead00dfa88006036364001e08001e712c11080360757b40052223ec0006e0814017000c5c80760807a59006a0880080805ca70012988550080015108001850106f9000ed8c0c402220c41a80004080464300162080181b0a500050080038f0c7c70802e0883a050000cc80b008e094001e0800503015f688016080100312b33480202452c400c4,
  0x82795f00016c803c084f36300004c836c082abff00085480100802e250004ec80bc08060d9016444805e0374b8000cb08d4000060800a6101ec6c802a10a6a000120801d530d014c81340802ccf0090dc81ae07bc4800b408a9d3300009080780802ac50797a08006080328d00138c8036063048006e08009f572ce448018080312108fadc804e876400003408016bd00b088800c0804807002e8080120812cf70006b480d408032750007f4806008001b100b8c48004080c9cb000a5c805008271d900007480423000005497788805a0b5edc00b20804b4301bf90830608174bb00267c804e09a9980002080385f0515e4809c0ce8dc018a090a0ad000018833c080006b080011b38c341003e0802a97000f048010082f065000ad48020036664001e1726b8005e82076400120800c830c93a8801a08e786b000044800c01ba1c005408004c70172c480540821e450007cc8024080a97f0045bc80189dc9e400060eecb8003c,
  0x8001cd01e610800a081a35d00015c8168083486700017480660c090000680800a75126fd0802a06becc04e003bc8c0202042678003008009710b2818804e0800b110b5a34800608019db0031508012173dcc002008086f500032c8010082c89100030c80201070cc00b22d2058007a05e55c00a208011452ad310801c0813301000a088008080dc3100011880840805701006a60804e28a564000a080028300bc70803c1a155800960800241746544801208006cd4545d880481aad38002a08010bb318d5c80200801c4f001a0c8004044b44003e25e040003a4b7be400561b5ce000be08000e337d814842e08019b50014d881a20801b2f002334802608097390007a8802808000c108001071df9e90020080864d0135e88070080457d02833880446fe240003a08005ab2436b480182b7acc002c0866559000134805e0800133080014b00dc3900120835a4001408009f70062d4808a0800b030030288096,
  0x8029e904815c802a0800a498ef518808c0800bdd16fb80803008184eb0000a080160801c8d010434806c0b9064002004bfec000a02335800320803419000cac8028080102b020244800c0800409019b2480a80202d4000268444800a8080204d000ad8804608003f5280dc4807808007e100aa048122607e8801b608057610080fc82dc0802be703481c80d808100730013ac80b4072df400180800101061334804c080548f000504802407139400a80802e1901f8fc807a0824679000178801008000d308000df059f89002c0801a170369b0805e067b6c0014080107922a4f48082316ea8003c080288100a71080243cd5a800600a88b8003608cbbdf000054801e77a7800024080006d0403f8803c080008b6741c0801803e6100012080031375e73c804208d6e47000018801e0803d9700411c801e08004b1008730800c0446880008088ed6f00006880240800859001c00805401e41800282e1688002c,
  0x808ba30004688092114a6c0078080156700551c80300c5aa40078080149f001d54817e080127d0024d881140802383055320800c08001a3600a98801a67a28400f0080feb30015ac804c0800503268b3c807208000c703235880060419f4001408000610458b480300e8e3400600b7d34003630e5280006121bf40006080252701e8e08102086943100004c803401d9f400726558300092080625f00174480b2080244d04e8e8807408cae0006a08113dd00135c8074080132d00ad0c805403658c0010080283d01449c80b64987f0009410024800440829fe100010082140501180068080efc50035c880f406906000a45f8bc8001c0801cf9004920802614801c004211a7f0007e0666ac014e09f96bb000018823432f79001446b45e8001a0841a3d000214800aadcd000038080101f2e097081540801fd300829880441bb7e0003a,
  0x5bb80001e07b7dc0012c0e9200010080075704e600805406cc18001a6c41a4001e01ac08003679c4140016080007f0ab4508152078cc401780802065010e6c810a084d1a30000c8810208383810000f4804008826e100008480080800fa3005adc80820593d000780817cb70005a0801406fdd800ca08001b106b2bc80a808001f700bf7c8012089307300003080b0080152505ab30807e08004cf0e5b8c8130080017508001e70099cd00ce03b6c80012080017bd1f2848018080ff2b00054480420807a5f0007c0801e01db6c004647bdb8004240361400ce080006508000bf143049026e083af990001d48008a07a1c007608000671aaf00806e09fa3c0100b9b04400545b704c0038080020b009244805e08037a300ce1080541edc98018c0829f710001b080a2081510f00308480e41ad384002008001af168a64802a184b70002e0800a39009684802008000892e42948076,
  0x8007b504b9b481a60efda0006c1079380240037fe8024a15e73c00fe122f9800704f6a28000c0800a971d76c0800808fa7000180813f9900010080060300340012728090006408011630082f88084080008317d90080320683bc001808003290800449007d7500100803a5103546c8018084c6c00a887c87c009e0441b0000a087b8bf00003c828207d568000890c56800783e40b800e808008e1010f3881b079a868007e3a9044000c080095500bf1c80021d4670000608735ef0001048018035bfc00060806c2b0073788078154f2800b20801231070734805c0801475009e84806c1db87c00522833e00026080020b02cb6c8048080003d0477d4803602001800100851a5b0002588134080228500ed50809a898314014aa40dd80134080279b03f160805e147a8c0032080018d00b0c0801ec5aa240042,
  0x8001335821e880100dc6c800920a3bc40048028eac000a493ec000800803e1d030d4080523cce34002437326c002008402430002bc801209b0ca9000010802808197bd000360802c080543700bb48804e0800dff00850c80a2031bb800121749a40012081de670000e080040805897000e588030041118003e080146b2022c480a2080031300f5f8867c625c8001c80275100014763b080030100fe80040081db6f000318800607ebdc00660801b310089d0804465b6b80024084d321000040801841ffb000246623c800060800dc70041b4800a033f180012080066505bd1c80720802203004860801a045964002e0802be700b430800e051fec003608019c71d8a788010806a7801460811fed0015d4802e5728800044034d3800240801ac9008b70800410bee8003c0805c75022350800e4adfdc001e0800337106e388136,
  0x47a54400824c18f8006c0aec9002b20825b401b6089e2000180322500014080136700af58800c0805d1901e2b08022081fc870004a48020080160f016b34800c08000650f7cfc808a080011b08001cd00e601007808000ad029ef080480839e0f0005808028bcae70003221f83c0048132c44009a08020270f3be88464173840000a8ccd9c003c0800b110079d48026080cca700188880120710cc00040800053070c5c801e01c800000808000970d0d9080300bbc70000c080034701565880706bcaa800b40863e0b00027080f221ea8c0130080078d0879fc829abbe828001a0812947000244800c08002cf80f71c801e081cebf00011080300801fbb0250308046080e9ef001914803cb1455400807a70040124080099b3277ec81ca028f100100092c10000608003f11202648014083e1fd0003ac800402b224001a6bf0800004080290502d7988068,
  0x8008ad91da2480081af65c002841eecc0056080930b00a8c8802408009a300d9008030080b56f001d2080420800329005edc80820802f5700bf588014ba5ab000a00800bb7231510801e2d1c8c007a04a380000c09218610000388228692c4800a608006fd0321cc800808007b50397e4812c0800e4b00304c827c30a814030c506d8c009481bd240026081b1f30000a0804008001b70304e0800608019db040efc801808000e907e17480061000011a04628801e12fd2c001e118aa0000c031188000c08014bd0460b0800e0313340004622b0c0044080102b4c84848004024eac001e0800d0f014b80802408247d3000348800c3f4920008008008dd034c608090087e35300010080d8080077307d41082d4120978016208008efbd25d4807e08007b500d0f880140804021039d408012082cc510000bc804e078500006608005090172cc80100f4b6c004a0804c99002780805a,
  0x647398007c0d93200048080009503a53080e6139b14002208040eb002c4080de117e3403600fa0a4004e082df790000a88014080c83f0002008088081685b001830800208021f10f4de480480860a6f00004c80de334e20015039d000003008002f900dea080460ed69c000e084dafb0000f8801e08025e1085dbc805808002a18e7394808c02f77400662e0558007e055de400220805a0100b2c8800208b145b0000c4800a0802d4303969080140c830800b20bf3dc00c6080cf7d0009d880f0080fabb000bb8813e059fdc003c080a6cf0077dc80020835adf0006e0802a0800b6f1059a480ca080e2f3000a68848c2534a000f05916000002080a9c1001fcc802a0819db90001e8800c09a3100076081e1490011f4805a080254b0024f080080800e8f10a36080ea083ebc7000044801008007f70042cc8044ae87340010082697d00027c800e02b71800483711f80022,
  0x802b550007a8803a081bb6900009c803608000bf08002e7016999000208018b300159482bc32520c00aa08005e70f18f8807c04a4f0002c0821b570000f88016377034000832cc2c004601af10006e08003fd009874800606d3e8002e08000c508007e101f075010832f8a401ce2e3560003c1f7d18017c0801e2f01bad080341d06b8008a0b9244003e080243d006878801e368ad400ba4f79680016260bec005c0802a6d000b8c800c07650400181f4ef400160801f7b00b13080200800d55004190806a0800167049e0c809001a1fc00204d30540042081260500075882740809f3b0003f08222080021d0c8f4c801a0801c2b02b598829e176e5c00180800955006d2c8008080038b1c0e8c803c0800f2502c71480600802c87000f5c801007d43c00143fe434007824b09c00544718440040098bdbf00000c802a0800cf1059d908008080a5430015208024,
  0x11008c000a080028104884080180817bbd0001b080027784840046080025104c3808062080061f00259c801076b5f400020817dc10004d880120819e91000254802a0801979053020800c02a3e8008a0553ac001c02877c0050231f8c0048080002925c9ac803665cea000fa8b32cc00d8080009706c53480ea08000a708001fd067969041067cfe800103767e800cc1deef00012080006533e934801231c608004408000df136400805a091bf0300002c80062decc0002e02d744003c16c16400080802f290007ac80100800821964e54812208042190004b8803c08034c900e78080540800209169628800c027c40004012e4c000081fbe300024188ea800a6084779100009c803668e8f000320805f77000e6c801e08001d31d9e70807010001eb5e7e5080f8080026500d9c0827a080074b6a560c801a0b9a88001808006c515cba880660807e4700a82c8042,
  0x800067080006d35d0e1000403e1180006080135d12b31c800808f3b4000666ca30006c1f42b8001608009eb9d40ac801808089f500036c802008002e73383e480820c73080168080015107fc38801e1232ac004a122a38007e8132ec0040080007106cf54800ec87dc00060080025f0e6a80805a080b22d00046480b20800c950af96881a6c8849c00120803eef0026688120080830b0014c8800c3f21a0000c080017b013a48800a1cbbc400381b533c0070078b94001a080056565acd08034080157d03ce888096056694003e08016250129a0804208295f1000164817e0f10e0006cc40878001e08008e10424d48018080003b080023b22f7ad00480803bff0004bc800e16d1d000de0800313010f7c808e0800de54ba5a88528080059933eb9880563a021c000a08aaf930000a8805408008db0056a0800237329400180807033002944802a777fb800ac08001b700ae008056,
  0x95433800640800527550530801208018b90047f4803608002f5d1f220806e36359c000a0811fb3000ab0805404dc280006043704000e1f35e00052080112701505480300bfb7400740be77401680800e7d02179480fa1f8ed00054080078b9b2428812c031170036c5201b80204aa1f90002a08011a50018848044082c7e30003d480c001bdc4002422acec0054049474004208004cf008180800691638400220800cfb18f990800c042e28001e08000c503026480200c893c010e28e680005a0befb9f00000480944854540036081fd8f0006a88026082960b000e54800c080065b00e21c80104066a4000208011d1376f70804808000a308003d70510a10036080059300345480720800d8d1133f080e20806df7000a5c832408038e100084c8008082dd40036080085313d2e8801e0e569c001202afe8004808a398000608016d30145b48096,
  0x80c9d90053848076080055100a620802a91a76c001e76abb0002a060eac003e888e80003056b160016802075000d2080019102e30c80de18e9b0008208006a3002e14804e08003470085b0801e0800fef154c8c806e03fa18048a25c0bc0008402a3c004e08035bf00ed0880220a388bb00000c8042080004f08000610a54b10068dc2e60001c080107b001f0880060bbf8c00380626bc002e080067f00f690800c048e28000c080096b20b0e080560804f85001784809602136800940242a000360c95c4006c2208e400aa08003a9014fc88082080048100b34c8018080202d0409ec802cb0f14c001810ad3407c20c572800040804d0f000540800c0803c710017b8800608043a5022344802a083f8a70004c88024080d00002a08b54b300003c803008000ad06288c80380801d3500c26c804208001f7080033d011289006c128c8000cc08004eb040fe88078,
  0x800a7f8d55948018080300d0017b480165bcdb8000e81cdac009a0800b11005ef88006080063d815d0c8086081f55f00020080c05b1f8004800800493d71c8080b47265a8006a02b5b4016204638000380807e2b0041308064080012527d098806608012df00648c802a082285500085880260b9bf400a20800e3b006988802e08207670002f4806e0800277029060802e798f3c001808011a100906c80603847d4002408453050003fc801e080664d0002d0804eb4b94c0042bc1210005068ccb0000408031ff000d68804a3c3184004c0800925057b4c805c080151701db3c8046080006d547ab880bc205a6002020f16d401340803ca7000cbc808208018f5044f708122080041b1ede94802a0a5238001e1f1a3400a00416c40066080058f032f108038080011508001cf011c61001c3bfce8007a02ed9c00cc9bde54016e9e458000220807a5f0010748038,
  0x801db3008004809e0803ee7003af08160083d0c900039080aa08011a7009d9c8150080546d004114807209c5e2f000008800408011c5291e708042080169f01fd7c801a082892d000118800a1908fc003c08000ad9bb98c801408033eb00a514804004a03400564fb75800186b65b8000408021fb001080804a15fde4002a0807bef00140880400800f7f03a9c8807a08012b3006be4810c080007f50532c81d636aa200130b0c400001a0ebb5c0022219408006e0803f590008bc810c786054030c651c9c0012080120d011718802402b3b0000608006f1158ed4802a35c1f000980803055006880801872a930000403b238002608004bd740f2c80a80818b350017bc804c08020c5086064801489b364002409aa13d000014804e080029305b268800c0905b0001c08042c5004b48803ea61c24001602cc700104080058f0057c880240b14c0006408001c109a2a8801a,
  0x800f25001304808e080cdc1000f00805009d3a0000401c1b8005455d010002a63801c00860808477004ed080221a4774001e080db310001b0802008001eb08a07080be6de9e4007a082b4c30000e08250672180000e93379c001808a38f100001c80d208009890cf3d08288b5928000ea0800fbb2f7854801812a3640004080011b119cc4803c16d5d40038080673700253c800a08029ed000c78801e080026b089e8c800c53415c00300800209080035f01be65002a0800e173a55708014080109300a34880520818a2b0000cc800808016332f95cc8424080034702880c802c0800305024c14803608038d70006c8804205ef6c0006080010d34410880460800b6f03834c801208004eb56e728800608007f703b424801a080507700ff28804e03b4ec01061305600138658d1002cc08047c301b838800418ac5000847015c8000e022a84000c080289f00060480ae0800dc71bea988046,
  0x2fdb0001c3a44d800c80756680250194328054e26033c001009f0b8900000c80660808c0b0012c0802008000df08001331ac181001008011fb0034e0802008042dd0137e080120258ac000a08182930001c8802a01e65400840809e0b00ad1c8044080010d03bca4803c080045d0210d480b4080298f000794800c09b9e400060803be3063200806008004c7076e40801249e25c0048080142f00179c805a058dd8002808007eb13ae68803008188c3000138803c5a921000260a2454000c06f7cc001c0800167027aec806c09594c007a289e9800120801e2f03689c8006080280d0021c880ea0668fc01740eb5dc015cd0bcac01e63948c801c2080701900113c819606c22800540427800026864b0c001c080fb7d0012fc80360826e570001b0801e08007b502657480120fa5300066080157d0011ac80302c343c004808025cd02df54802c,
  0x9462f000ba0800d2b024654803208006650077988096080007f121c1c8126044c80021a08042d30067d481d0080230905455c8010080394d001e3c804a6a7438004c08027b901ed20805c0806863000878801c08017c900249080300807b550010b08024080b6470013988074080e81b001360800a376be40014080242909982c801e0800dbd0f46288030080421f00045880160800251013ca480440800e2f001e5c80700803209038c34815c081a5af00009c81f8080be5d00081c80080824daf0001548048043f0c00240812ec50006ac818a01e9f001320800a6f008acc80d40847b9f00015482bc080023b00693c8032094545f00002880a208003b90359cc800a5274f000480800029088200800808058df0004f0803a02010c00080803c710013b4803408002f54129a4802c24b8f40010765b4c000808127130000c480d8080266f0017b480540872c47000074802208039790502e08014198058001c08017cb190c80800203559c0066,
  0x8000f101e6b8806608011ef00aa9c80340f7584000608000bf056298806602f43c0030b8f68c0170083ebd500023c80880806d61004824807808736c001e0800125c9ee80802c08005150342f8800408001fd0c2fa0802607303c0036084ba61000278803a080120d009b34803c02019c008c1f3ce400600800fa353f33c801e0807087002e7882fe3dc9ec005415920401da08000110d8f30800818a6000034034f98007a0800de50019fc80102647740302080000b080041b24d88100480c9b50013c02176800420941f4000803a204001c080046300675c802c02cb0c00180800107080058f017c55002a08410ab0000508028526980005c081609f001c2880b40374e0003c08013af0015988012027e840046080016f00a848809e0804f7500d36c814488d794006a0449a00078316a1000b00f96b00154080265301c78880382ef2980034,
  0x82b807000218801c0801945013ad0806c4ba6680062080728f00640c801697abf8001e08001b701737c80ae025e30001808005d104e6c0801408001c100fc9880222cd744004e71fd18005c080172703100080a6080075704bcfc807808035b70229148024369b1c00140895fc0004080fe75005c7c8018177d74001208019a301114880e4080315d003090801e54eb5c002c0800199026fcc801c08000b304428c815201de4002049ed99800880730c80036080690b00498c80ba080004998e8d880cc08018b3005b50819e1000281011c1c806e080467f0021588262092f5f300000c800208000fb0800167049d910016080051b00a41c8006a622b800ec14314000121a0f8c00280878c1900015c803e21e8d0000a08a009d000054806201f288005208008831b14dc801e04f338006e83f62400f6080060d0a5f508318080138b01cd20822208021a10c796c8004080025738d6848026,
  0x6e99a000060e5ac400da080079f01ec20801e0f416c000408023030083dc80020217e8000a0807ba9003eac801a1800029067ed0c0302079b0001e08008f905b8f4800c037dfc005e11ef20005014b100009c08a55c90000c880bed01ed4037e0801ad5021e70833c080785300064882460458ac001a08015830566f880049b5bf0000e0843b19000374802a023aa00034c6a308003e0269b400220a83a8000e0d0664001008005fb1f743c8056080002552c57080040806b9f0002b8803813dae800184afe2800061191f40018025fdc0018077e6c002e0ef520005608048ef00775c803a080017f08004090189010020040fc0009c05471800ee0800f9515de6c80380800a5701fdd4809c84d30c009608004cd007fa8835a4233c4012689e378009c0801e1300d4e08138522fb00034080001d08000650dd6e90020,
  0x14ee340046080043f0fa50080323f1a240154080571f0067d4806e01ad88005e256e5400b408002a516ae8c816e0801639023208819e0800199012f2480420806079004a8880e093ef4800c4057f3002bac7b50c002e37b9c0001e0802ce10580bc8032081c73b000b6080120402d40006869d1000240b7d28010c08027af002d30803803a960004008001df0e2e6080387cf9f000220801f4b00504c8044080027704f7a480d2080079d16e040800aaa0424002c080385300407c80420800c8300aeb0802a0800b570031f48082084c8370004088042113b5c00140800fd31501048064b0064c0006a84c08008c08002ef0439a0802e232ecc07ce08113ad0001388014080943f000740801008006a31f8ae08006b411940012a4dab00078080050b067e008002080277306c3a4801649ca700032080075703a54c803008002ab2b92ec805201b7980084,
  0xe26b000800800a570030b0800a05eadc0032be09b8000a490824002408001af080032b034075006608118b50000f0801e0800fb500486c805c08051f7000524805a080024b008be88082083e059000354808c190bec000a080061f0025c880062779bc004808001a5013fec8030080094967959c80200a1ac3f000014810c2ee6e4007405015c004008002e30e1c0c802a0d621800500800257045308808422f520012c080671f00bd5885a0080321d00158880e80801dc50013f880120bc724001a077960004808008f53470b0800a081e9a90012fc8018048444000808001f702f5dc803a0800199010f688018080febd0003d88038081bd930000c880400927bcb000048805a08009a9c50e8c8080030874002a9bf560005e080cad900195c802a0800095080052704245100480800c070165c08002085820d0001dc80223845e8000608020510135e48008080729b000c048024430f64001e080f2810002788066,
  0x967380026aa05cc003c12c34c00660812acd0003b8822e08000bf0800503012ba501d270d1d8000c07b750000e0824a3d000e5480040800a57003a2c8014080d4f5001724805a8261f000042b4358000808003370800593007dc9002a08000c115533c806c08000ad080035901bced03a0080199901c1348038a26ddc001208004a900a0b880100666780042093a8ab000024800812517c003a080079f03633080deb4de9c018c08002870f19a4806812916c000608007d39704e080102d7740001a041ec40012088a6f7000088807008118a900025881a408063670021c0809ed6fe8c004672afc8002a01fc5c002a1718100014db1958030003f958027008083510161188010c0217800080801d99000ab8801e4e1454000a1960f8000c08052e501329080e60200e4000c08002510068e4804c081654700011480b474334c0056080064711b9a08028,
  0x8002b3669cd080ee080107b002f94800c026e5c000808049e70005148058080019101329c807808031c3004134802c0800cc700218c8096034dd800240a586001140c58a8020e0802fb3001f2c8002046568008808087c700ae48801e0801c2d147fb48162023c8801b808604090000888006080b01b004bbc800a53a588000c0800aa9016620804a080011b08001b700f74d00461fa4c00038080aa810050f0804808669eb0000408082081c88300018c8014080006140169c8016428f280054080015b0e79c0816241367c008c01cacc003a0863c530000f080e0318d10002818b6a0018c08001bb01867881260800b7b7bc0cc801a080c5c3002eb880120801df50313f4810e1f18d8002a08009256eeb1480840b5c5400662bbca000be08003d1a406348008890f140046d36de8009cd50ff000ea0823a71001074801a080010f02e0888022073f2c0062080007f080011503d1810004,
  0x80008b080033b01ea01004616c52400266e2bb8001e39166c000606eea000220eea7c004a55c1f8000c081d0f90001f0801e08005290283e4801252a470015a901194003caa71a40042080003d080010703a9210014596c9805400800167927b68827cac1ec00012080042d003f04800a0e50980044109780005808001b71cc1d08006080029360696c803c0801aff0d1e8c803008005571bbe14804e06ddd000140265e800361280ec0006241030000c08010c10d5238809408024bb00285080900800be1002a908032606334005815078c002adc4d7800120819907000a5c806c09c2ac00840802d3b00086481b60857abd00016882000f5128002410c4b0004c08bf4ad00001880e08298e8001022744802fcc8e6c00070d89d2000440800f47004f58803c0803bb70087e0806a080008b0800551026335007e05d9300020,
  0x690e64002014e73c0042080c24b004ad88012668a4c001608000df1641a880aeac0a0402f4080018d11dce4801208001fd0800469008b21003e26071400183b756c001201a2d00006043fb4002a21c5500040080b3e30083d081a4080015117458880961bdb3c00440800cf1220ae4800c023b4c00600802813006f2c805a08007573a8158800a086cef500003c80026e55700088080291100288080020800281039d64802a0800dc9004528805a080276b049a74800c0801633002374807e63ede000de080148d037bbc802e231ac801b07ac17803ae01d12400380d7a440016080020b01b7b0809808006c5003ec080c408005c95ff14880ae07c23c007a2e2d7800127a221c008808005812249ac80500800e090b64ac803c0800751008b3c800c080451300049c809008249f1000094804208018130eede0805201ac6400020800d3f005af880583e09280044,
  0x803a13009fa88038021ae800280800d2b001d8880aa1471fc003608013ff12b828802e08008298152a48050080027700ba7c80b2080002b20a7688084080048b474b40802c019f5800a80800cb57df8a88010068c58007e0803b2d0063cc80120800241021f7883aa08302030001f482c454ab5c000aa64508001408032c9008b408138080993b000190803a0801609008fdc80020e4cc80046080170f005d84802008140f30032848006562180000a3fed9c001a0d713800a6c3ede4002a08026cb000a98808a0803cf7006aa480480800e590042fc804e08027b300dea8802608017770f4cac800a0a018800540800e4b021270800c0f7db8001432755000041ea6080002080a1a50018c4806402817c000e080683f000620801c08000d331fae8821008079730018d8820a08001511a1e34807a5755400018d368d0000a237144001a0805957000658803c0800b110c6770803a,
  0x2b5610000cc7e96800764b9bdc027808075bb003094819608040df0102f080200801da7013e7080181e06a0000605466400549dc46c0040080df5b00014481400653d4007204db8800e8021a08012c02322000785123d000cc0818653000738803e080b0bf00319c800c08002b300590c800c080d21100241c805e270db000740328a80004080051b747300805c14b798003615082c003a1654980096a275b4004e084f8e50001e0815606564c03c04008fc00080814c1d000334801e67bd58001295e4a4001e075a7800c018d058004ebdd03400666f22a0000408141670025388008080810d014e48800c90ac700018080269b000e80800a02baf40002080075105c0f880480825667000128800c080ff650031c080300801de1006ca08012085512900008c804808011f50037c4808807f68c00ba,
  0x80a349006c6486ac08012b901988480180800f0d002a24807808011a731946480a81079ac0026944af8003a0801ff30010ec8020080078d012c14800404f3a4000e0800067027b8080161935840002069430014804ca4000de3806f4002608123cb001c488016080166d1137b480260800283cab5c0801e407f2c00160800083144228801a081c52900010c80100428f4004a098cf00034095268009e01bacc00060356c00012083c71b00007480120802ba9000f2884d80803d2d0055c8801808002cf010878801212f27c00b00803ec50015d4801670e4c800f2080548f0004fc800a25509002d0593130001201f194011608000f108005f3017d81000a0f6eac002c0802a01028bbc8028080048b63462c8048081518d002934800e08286870000688040cc151800080800827028438801208043af00da14801e06c7d80046307944003e0d89a00078,
  0x80055103a18080100800fd30289e080260fbf7401fe209228021c0b09600046080bd6b002a5480669a354800085f60c8010208065930071d480220aaa900012080007f079584800c080a11b00018c8012080049d4facd080480404400014386f7800d6080062b013df481be080087101db1080402141d00018100000baaf340802a080353b001adc801a08187750007a8808a080043f22d11c8010083372b0000fc8012023a60002a7c7a3c00720800065080008b47b1290342895cd4001a0805f33003d1080a0080009708003a9057cf10018c6ae00006c08017f5001428803c0800065359a30813a64bde4006c70481c003c108a7c005a08020a1005998800c08002a134c220800622d60c0016080023b00fd6880202569880096af9e1c006404f41c0044083cdfd0002d480340801843006894802408001337063a4801806aa4c001e080946700cc9080140ab2d8013e,
  0x3bd40024c63e3a8011a405f1c002403dff400041fc734001e08001d3d6f908802608043ed001bec803a0804541045ee8801201b1140024080592100b36480085501840246080062300292083ca08150400265c7f40000630634c000a0828aa7000120801802b9b000ba08007c9004764800c08000a30256d480120803173000cc0802a76f14c00a40801459002194805a08523df0002b080581749c001380801ca3007a1080620be43c00e409badc00160905b8900001880240801525013f5080740de0880024081027d000320805e6282b40074d41b74004e0800a130305e082c2080007f12354c81a0085526b00008c8090763754000a081af170008888056080074f0029cc801e2b3b8001080802f7d00fdd080100800b6509c090803061c050006608000c198b674801208000b302d900808408006f701c9f880200806421013048804c080806500af208050,
  0x8018eb0099008006b58924005408003ad08003b3003d7500324ebb48003c08088a5008e7080400801475007830800c8666e8001e08002cf007eb480060800293093990801e27aca400cc127854000e080025909d06080ca080071f390d8c822a0821eb900014880184688380042af0f84011e0811449001518802c05aa1000460fd98c003c081b3ef001764800e080dcf90055d0802e3475d400920810cd300037080760800a7b0bc8bc801e08007eb003bb8802c080c1970002b0801e28b794003408010af00acec807e0d5b1000ea080922f0011c4807208003298c4f78834e0802273002694800808008bfbb7c84801e3db4d000460800be900a1c4802008016690046e48030080210d00a1bc8082080004f03162082400803dbb0546608114081c85b000a0880380800ceb319e58801208e2a8f00002c8016080004f06b50880020da26c001208046cf0019f0802818000055a6600c06e01cc3c000c0816d330004548066,
  0xbebe9800760809efb000b348008080055d01381c80163ebc800128070d90004c0815d930005b88030080a59d00019880020809f7d00a004804c2cc1e4006c70b12c004a09fa04700001087260e2f0c002a096529b000010802402a1e8004e44f8340042080002916d9988058080325d00b898800608000df031d7c802a36c108003008003fb06c708803608001cf0333fc8006080201101f44080842779c80110080028305f1f880a8080f18d0002a88094087444d000060802458aa1800060810f5b000b04800810e1e400160800107034170801e080009d080079f0176c5005410b114001a9872180028029ce8003077db88002a08793c700003c805008008cb142f6c809a1af520016e08000bf0925a481d6082b7930001b8825208000c508000c7014df5000a08058c70011a08036080017f01b444803e080b14d0059d880824f653c003e0800b6502bec8802413249000ca08000c1080061702aa45004e,
  0x800c9124a48080c6539fbc002808028bd00191485fc0212e4012a08001330cb0e8804a08926a70000ec809608004bd08006fd003309002e080038b6ed2dc80020ad99fb000008802a0369740078080010f4fd024806a0802849005be0802a0804111008a2480201201cc00280800d5504eb64804e05fb2000060801aad1c8bc480240551dc001411872400248bf4fc007608005dbaacf10801808012b90093c080140805b970006888010323da80018083378b00013880480800685003a088018100006503643880680806dcd003418800c06a160005e486234004a0804bdd007450847e611cc400da080004708003d104f061000a0801633001824804a080586f019b08801054d3c8001208021b500948c8006d88d48007416f1c002bc08002332586188002080063d0c8944800608a15800340803a0302f67080680800fb3091600803a0835ca70000548002050428006a08090af0002948054083326f00033c8032,
  0x12c17400060800a85050c58803e0804a8f00082480240801b3716336c8004c385bc0012080a759007968806c08040430004508002080317309770c80b4080283d000eec804ecf71080006382574004e0805d130003a08016233e5c001204ac700026080085d00e8e4802a080a3e1001fd0800c08b0b8000644aebc00340800cb92c1954806690e02800500800be12ed938804e080326300a69c8168080020b059564812008001070153ec864208034630033c8800c0800e710639d0803a02258400120800a8b27337880180806d9900c1c880120802c41011fdc806608031d5002ad8807e01abbc00cc05af5400140817abf0002d480220800557d6da18800e0805cd100043c809c2677540046127f08009c08001f30125a08024080210d037fc8802c080041b0059c0801e034e4c00060803cf1004d08803a0f6a44005c051004002808147b30000b48018080eec100024c80140ee3940012,
  0x462bc073e0804b130159b08042080da7b000adc804602f3a00018022770002c08b468000a080062f0c2a8480060800ceb031cc880360502a4000c0800e71456ec4800c465114002082402c00460806c5f0003f0801e09384cd00000c80f85862dc001e08002591f72a8800a0a947c0066062e38002c04f93000180806ff70002c0804c080794b000378800c0a45b0001e08015bb0b5284800c08079f700036c803c080026b00be74803208000fb026fe080280810d9b002bb0808a0801f990021848002080dc27004298801008004e1017178800208000df07d12c803407b93c010208006ad186e8880182d619800060847d3700003c806210cc580004622da0002007f420000408d4f80036326b8c002413c4f40074080221b0e954c80760d78b00012080019101ded4805a0800137080024b00f34900780802fe7009b2885de08099f1003fc481fccc13d40018,
  0x53a4400220800397005700801208019ab00120c80b40801f4b0029f4803e0800f67005858806008024cb010b9880101e4398001e080051b12ec9480066a4af0003608004e10d7ebc80060801db30007f8804808003fb0396a881140801297005160801808026530015f0802608010fd0e4b74804608001d308006d300f8e90026080035905789c80100266ac001a01a248000c0800653002ae0808a0800bcb0166848048a5f12403720801597004018848c08009fd758d40807c08000b3080037304d8f9003004d6e800141cc640005a0220c4001c08003a1015294801a07b860002402db68000a080085300288c800801f88c000a02586000720826005000144805a080074b01a8f8800c080a7650002108044082d38003a08107b70033cc801808106d90014f4805408014a12d4cbc803608017e10019b0802608207df0011bc800c02b57c003a0801c330019c880500dd97800be08058c10083f4800e0e9ea000ba,
  0x80130d01b7d480368259f0003608044f900ee2c80560800fa31104e8802a063fc400940806943001e0c80060801327002910806208016250eb4548048c74f74004e281de000100800377456fc0800c5b4c58004a08957dd0000bc80420807033000230870c06f198003c0802b6f042d8080420801cf9027f9c800e0a07200072bca404008e083fc6d0001e0808a08072670006e480060800a13002dc080060875ccd00003c80087cae1c000acce190002c0801e4f008b788042080011501cb448010080077910c59c802c08004eb0076c4800a0801ec1003fa8800e1a2d14001e048830003c08019a9022598804208147a10005fc80a6045af8001a0801aab074f2c80044769ac0060082884003ccfebbc0002b82050002e08080f50001bc80020800ce30996b08072773c44001c0802a550896c480b608008dd1ab26880ba0802d9d002c9c826a0801c4b07f2a082801a6460024e,
  0x8000c12dec4080aa083146500008c827405fe8c003e080ba7900a7088054087ff0f0000208018080058f3024d0804608007b501d82c80ea193f500056190114004008005cb02685c80380fb8fc0036a18bf800420811a91000284812409d5e4010808012b90020ac8068081186100046c80281a184c002a08054f7001d88802a08002dd79ee34801401a8fc004e022ba0001c0800c2f00892880ba080170f019e84806861c63400061300780028080568000e04e43c001001a19c003608004c7011e20806803d750001267b59c016803479c0084080f5b100023c80ac73cf5c010a08008bf006ec880723ae4e4004e0800115464cd8803008002bd01065880640803ca7063d808108084c5670000308116080139d0066f480c03a9ebc00c40803577005c94815208000b3080010d41fe49002e7aa96c006034542c002a063bb80002080572300082c8064,
  0x34e658005409cbd4f00001080120814f810003a4800a092e11900001880f20882c750000ec8028080067f622c14807e080001f0d7f28800203b50400121ae4600018db287000c6080049d0cc874802a0aac5000420d19fc005e0800b5d0160508348d7c700000e0859d5500005c80d2080013d64414080ca08191170000b4803208015172cb4d880ea7bce8c012008002f5013924803a080002f1890c0800236238400240800a750c374c80400806caf00240c807e080014b010758805008017bf00beb88052080b9a7001554807a08008db0083c0801e08378a1000094801e0800a9304301880b408008cb0a0760809c0803edb009f0880660813bbf0000dc800a319db8002a0800f5900ef34800613cff800b60a00dc02d408023f3002574808c1ea694015c200e84000a20a390004808009a34dc8208032080271900f59c801c33b2bc005a0800529009a50801208000a306d7f4800c210d5c008a,
  0x800119080049302cb61004277f17c003c28b5e40040072ffc000c1794cc0026ac7f00009c0801b2502732880a007fa2801803623e800923586fc03b208000ad89a30081c470ffe80060174ed800061f364c000a08001f700cca8809e06f23c000a03e028007e0c58740018084c5190001d4809e06d4200048866c900028080015b1c6800802008001af0d43c0805e01bad400420800fef105a80801209012c00260aad70003c0827121000f28807c080011b1f97a080620800337a50634800cace88c004608001670800257019549001e77e134025e0805dd701dc4082ac08002bd00a818823a7b9a2c004408117ef000814801208047dd0367b8800a080303b03d5cc805a080061748030080086cf53000181960c000300807eeb0006e080820a5b7c004e0802e030042c0802a0800623344bbc8014080009d08003770939a500720b6ba00024,
  0x800ce5005120805e08001d3080024b01041d011c0c3572d000004808a1aa7e8008a428194012c080a4ef0003a481ea08012370018188042253e540074080092f00251c8052080078b0025388060080112749a02880c2c4a9e40012081920000c3ec5280010080149f0eaca8805c080121d000cd080580800c251ef2408002165d6400281cb114002a0801d5d000f18805a080319101d9dc809601ac5800200800a6119e83880280356b80042080748d000b7c80680803e290006ec80462055d800300803b9f00f198809e08015cd0011448184080e1610025a4800208009ad0038e085e001aee0004e08000c101ad84801a09ff0bb0000108004c2cb98000c080363105f670808c1b7198004c79be400044045cf800180803d370004288030080002b0de238800408184c3002820800e66b954002e080043f288558800e082a8b30001dc804c0800647003b7c801a9f4ac0002208126410000cc800e,
  0xb92f68008405e380005409a69800248e2ab000a8080023995094080482c10f000440800f43004af880de080063d08006a1002b8500ca15f138008a080b5df0004ec806c080cb530053648182080102b06540883b40809e5f001880804c08014750166c8801803283800200801de10011c880cc0801ff3001b20804602e884001a0800cb908632080229d0074000e10a740003a1437b400c23e9bb8004208002ef01142c80c08db1c4001e9897c8003a0800511058494806608008f9004ed880060805bd500b30480c00800eef0141cc804e3f46e000ea080320900354c805008637400340802441005cc485b2080038b2249a0804857af50001808011a539c360802008043270056e08066081cbe30002d48006b087a8002410ea4000584e7a700002080010f080015d015ced001e0801073041dd0803a08004272537ac807e0632a0001a28552c000a022008017c,
  0x932d40012153a6001420803db50003b4806c22f68c0012080051103432080020800305012b9c80220fb9b800380800fd1024ba8800408001a3080031d02dc61001208aa0cb000024805a080025908929880082ff4b80034449a9000120964ec006c0800709019344803e080279d01f9788034080438d04bab08042c359f4000e26aeb0006008000ad315a3080040b8488006208069c000a08017e90103b0809608005150800517004ca50012028b60005a03bf34005c662ccc01680525940234086faf300002c803a0d3a58018e08025ab000cbc80f008003fb0093bc81260800313088d0080e45e77f800161c2f8400500800dd502da4c802e080043f011fd0800e12338c002208005cb002910805a05e47c002a08024c5056fb8803c0800107dd31f080180801517029a008080080004f1bfb00801c091c08002ca1f290006a20c7cc002609536cb0000108064,
  0xbb78ec00060800515031980807208731b9000054803e12e4e0000463bce8007e0db9fc000854ebdc002208001df0366a880122ae7fc002a042b10008a0800355007a1c800208005db1d34388052089004005a08187570016e0800e01bb24002a0800757177730802214c99400b00800bb9006d4c82740801115081e9481a6302cf802c855f5d8018c9a9d70002a08a549300003c807818036c00180800ec304005c8014027674000a0234c0003008001cf6c4c20800808000ef016c1080123a02ac0024b5951c00c6080018d0128f8800617c81c00180800859001cc4801c08023450a772480360c9738001e0801eef0012b4800e1c922000700a26c000182d8490008c19b178004602c694000e08320570002b081f808005bf017c60865a080bdeb000704800608016af001ba0803608427ff0001ac801608018672224c88002,
  0xc6f2f8001808005930fc8d880100647280042be48bc003e2ec2e8002425a8700066aeeaac003c0880bb1000064800c1ffbf4000a08048f700936080060800949041a24800c5de724002c23ef1c002408002d755db24814e080115f005c40830826705000180800c5b0cce8080240802f0501c4f880220aab3b700000c802408b22b300003c809e080f88d0065508264080e58017ab97b7400223cd5f00008080025100bea0800a2a22a40002353f78006a281c9400660b5ba8000c080f4db000150800206e13400040f02340006da68380008379b5800460d3f44003c0800c830221f4807410de0400a00802a25082824808642c83002b2245ce40246086a3cf00004081f03d40a0001806525000ba080058f2f5b8480c204bc38008a08020690353ec8028080019901bc84801ad86e20000a,
  0x80002f08001856ab6c1013a08001af00acac84140a0ea4005e0800f291a6e988026057d64009408078d9000504801e0804bdd00b6888068081a4ad000088807037b1680012080013908001cf0162cd00c6074748004808007db0170b8809eaa3ee4006c0a51e400280a7dcc0042081718b0002a0806c080139d0050e8801e0cacbc000c0800f470077f480261af6c8001208014330b24bc803a0800a21153210805c08001af059b288030882b18000c05bae000221fcbe4004e0800e2708604080a80ed5d0003008020c309c210803c08002830481c8800e095b50900002c801c09cb9400541986cc000608000df1dcc70807808002a5104be0802a080036d1de134802603a480000408005114a7d9880600800139036768808c08000531889e0804008005c90062a0816208089b30019d4811c27fdac006a13db5001620800115038a8483ea0800445127908807408003a1278b70804604ceb4000e,
  0x800871043bcc80380801ca31764d4802a0800f47017fb080303ab470002a0802a2f004f0c802408160870005cc80540801a350160f480d00805e310006cc80481c293c003e080063d0119008120080016104ce4080107129e00032080f2330046cc802a2b9288005a081f4dd000bcc8096080083f080548801c0b1390005a08050e3013974806007539c0540432d2c000201e668001c080007f0356a08002080017f60becc8052121de8008acfef7c01920812f4f0000c08030cd60e0002a0800611528864801a7d2588001606a0a4001e08011f5000ff0802016d270001e080357707d4a4801e38af58004e08012bf1ec2748004172a7c00140c62c2f000004803c08003130e93fc80822ddf5000e0919b1000060281fc002e1d28d800fe0802a9d0383b480b408003772f8c04815c0805441001ae48028080425b0009fc801251f1080026082b60f00019c8016,
  0x3292c004208046090126e880046253500042080017b337d4c800c69846c003cce71740018080265901832480060800107283d40801e0801d4b03375c8014080025106962c801e08003fb0190a080ae96c9940028080085108e1dc8054080089f02787c80240800b4787c024801804011c000c0800ad90d16dc80aa032f780028c4bfa8002a077acc002a08000a308003b302b83100bcc30448001c08043c7003fc0808408786790000d88012080db5500092480129d8090001e1685f4001408a0c400420800089080010107ffb9007c023a9000360b0ae402dc0800337430c8c816e02607000262466ec0006186f380024138df000040827157001008801a062e1c00ac1a208c000808013430065a48040080092f03039c8038080017b080055100f2bd000a0800161029298803207ba84001e0802ba300f898807c0809fc10005108014082847b00006880ba6b533c0040,
  0x1911540002080004f14d2488022142aac00600800bcf972ef480420c8fa000f29ab40c004209ee18004658f04400422333580008080046903b1588046080015d08001b10fabb5005c19965400cc768c14002408179e3000a9c801e0ef818004e9a3bec00c41093ec0006080095f0036a8806008001afc08e38801808000f108001f3030379038008b7ce3000028841e0361ec00560800b113c1db080040809b2f0002e8800610836c000e0802513003b00800607a7c40076800f280074080483d031ee0800484ea78000c080032b004b00802a08aaca50000248042083c9890004f880780d6e78000e0f3a7c00341247dc00f80805fbd00179c800c08187370003bc80100920f4006201bd180010081f1630000a8800e08039a1000c5c80060800047051f8080be03687c019a08736790000b0812c0805fe700351880ba0889dc016808242ab00006483cc,
  0x91d2340064081c08b00039c803c026424001a3b3fa800700801c1314044880ba081119700215481c80fd16400440807dfb008d4c80121130c8001e080a22f002f6c80760804025000d508176bb88b400ca08000c50143d082880800cfb0065a0806608064ab002034801a083959b000320803408003d70046388002081aef1000ae480d008009050633cc802008001f301013c8006081ba19002008804665cbec002c0276ec004e082cafd000098800c084beb90001f080420803f0b001acc80ae0806c31007c90808208066f500be44801408845c008801cb9c00a20800737de1710808c08ef88d00006880600825ad100078880060802d610455b4803c0802bfd010a8c8046082bd1b0000a88006030cb4008a08002f900b3e880320800fef00278c8006100006b2092d8808a08024f5001604803401fb84001414246c0010038a54009008009c7003b348024a0aeec054e080052700355080480206c000ca,
  0x8028df0765c080b65660540132118150020808031db0013e080480800ae703e490803008005adbd58508024080002f23db28801a7e5dec000c08002e7027b5c808208003f1174d68805008001b7033f08804231d34401d208004ff06e2b081da08136e50028bc80d884daac000e08005810b4310804c08d627d00001880260802e3f00a82c8028080078b0e037c801a807b48001e079ffc001e0b7fb0006672d814001e08011810846e8817e060ce401be08001cf0944908180bfea90006603f24400100800a9f0fb25c8062734c8000160814b19001824803008008ef00dbb4800e0801f910e5e0880a008013af0168d8801413a690004201f1d404500801da70ab14c805209f04090000188012045f6c000801ecbc00280cba8400c20846e0005e3470ac003e37a078007008000b3061c08800c33b370007808007cf01f0808018137250001a,
  0x8002e71319288006050afc002a161958000e0802203004ffc803a5ff658002403abf000320801093018b2c8010080035905bb3c801e15ec7000560ee9e4008208000f102e2c0827608f6fdd00003c832c0817e870005bc81d808004072061548050082db530001b480040b760c00980800b5d012a34803408027190099e480841b1b6c006c022fd4005c03d724004008284ad0002c4805658361800360800161085ef480060c9e9000040802047022d28802a080045503b934801408025b10fcb5c80303cd4d4000406368400620802875008020810e0826f402100800c7300217c8064b4eba400421bbaa8003c0801db3002160806e08017f514be9480403b76fc00c00a2e7c00e002887401660a7e08006c0801c990023a08104080e67500417880a002a558002c08f8a4f000040800608a0781000064805e020ef800729ab3cc002a,
  0xa73abc00400800f4d21c57c80da164f9000ac08079a3000a9880aa0b95c40262c74640001413b128000c0801421092f80815a05abf4000c0807ebb0003e480600818cfb00033c808c01a92c006a337cf8001a0814e0d00026c80720800f0b00dcd0800a08004190f608480c2025078007e0b9fcc01fe08000f101012080240801c4503fbd880d61664dc002408001157ab14c801808001331159bc80240800d8b05b914808c083f68b00008c8022080134f000f30801204c5e4006c080003d1704e480c805dbec039008068d701339c80f60805a1f002c78801608005ad0d148480127200a80002082a0790000dc80520806485003540800608841cd000084800603550800780803c11039f78803c02e44000741a4a2800523ae714001a5b9d80010e080d67b00054480100e3a2400241155e40066068df000b01baa90000659bc3400ee,
  0x8000c519b09c81fe085684f000198800e08009ef27f43c8052080038b01a02880140800e59001a50801008000b525c0b080f2bb8b740024080020b00fea480a208004a300a820803408004a9018bb880960800841002484818e0800071080018d28d4d100e8080082300fc60803808003a904aa5080061c961c006008005cb0d064c807202d7c0008808114bb00087080ae29b98c002c085565b000034802e08053fb002a60809c583518000202c23c00280803d85000cfc808a08000c103a200802a08008e903d74c80e608b2a000e416adc801e00803b5f014ed88112087ae91000024802408000df063894800c080075155c34480260800dc9061378807c0801a89002970800808000e3026d808078145010004e080118d047cfc823468092c003a531ac8004e080d06f0084e4800e0808bd9010760807c0582d8005608000c5055324818a08073c100127881040820c930009e080044383a8000c10000137cc380800615363c0008,
  0x4fa38000c01b370001e0803dcf030a6c804208001af00a9d080060ea82400363c0e6801cc1e0300007e0800665008bd4813a080078b0929308172028b0c023412ad1c00440800a6f4db444802889dbf4001e08002b38490908008bd4720000c080047f055898803608093c700551c800a080a0fd000fa880325e65ec0024120b74002a08006b90e726880343dd8e0011c081e18500153881d214bddc004e0802ce1005bc880020800281013f7c806c92038c00ac0800a4907592482e4be978c00060801951023320801c0802b99003ac8802c0804d2703721080423d1adc006a08043e70023b8809c9d0080010e080078b003f0c802611b10800cc08015c104a78080420805aa101b9748018080f7eb0009a480100341c4005a57e7180032041a1c0136080064d0124c881b071db58004a04c3fc001c08041350172a480bc1ba42c0058,
  0xb60400011a34e06c00320802a6b0010e8802208300bf00020480ba23dff0002c27c988039c08009fd1486a0801e0926787000034815608072cb0014f882043f0c50006c5b8f08002a0800805da6aec800a0800ac12076f0802629dae4000c08000e310327c805401b28400f40809ef500a34480360800b030bdbd08002082e9a900005c80640800d3d0d34f48042080139d05a3c08098080080f3943d080461749e400062625d8000c0801a69018ba08086b39864000a080025104d6408006080277706fc0c802a080031daa946080780800d8d5520f08030082035d0004b0804e0804d2900c984801402384c0100334c14019a080fd31000cb882bc0bec2000bc8dd1180024080062301dd20800615b47400240963583000014801c080962f003e7c80544bc75c003c0807b01006894802415737400367aeb000174080d469006e8881b6084bc6b000054806008016f90279b48002,
  0x1bf72400040800aed01461c8044aa818c00a2081be150000d0836608018d900640481f898b924025c3c552c00f21df2d80010080002f0eecc8801208006ad0048fc8006081d575000be8801a3851440084231fbc00161ec5a0005609d455f000014800c09bbbcd00001c8010080152503666c803608018eb2176b0802a0803a2701b41480900e736c000608002c5063b1080860804aed000644800c08000ad28d7148058080160f00b13c8036093e371000030805a0800e9b00150c801e08761ff000120800c0804289005b9880080803a5100222880a0b9c44804bc17cb800240080069d06450080201fec4000c009172e900004080423a8bbc001c24e1fc0144481e840002272ed80030080d715000538803c403820000a093bdc0012274ea800124d94fc005c080060d025b3480280800641168654800802779c003c45406400720b26300028,
  0x1959d0001001fb90000e085dfe9000044808e08833800de08001a513fddc823a0684d80020080aa35004b98801008001bb0117d880da04495c001e08343bd00024880a20803b53000b2c8430080d9f70003b48026081dcc5001b58804604464c008c080010d033824801c381c5400680800ffd007144803c42041c0030039724000490a74c00381dc7ac001c0259ec0006080142f3737b8800e08020ed0153bc806008052ab0050e4800608004279eb6008036080e61d00119c807e0805e6901b8c88054179cf000960802f5701a30c803a0ae8700012080dd9b002454802c08251c006c0805c7500a18c8064dc72bc00420800dd500489084a608026ef0031948040081e3a900027c8014247c240028080c893006b04810208001c901a65880f20794d40034085467f00008480560808bdb001270801c2f6b980002080092b017444800aa8d86000080806fcd01ac908066,
  0x80321d0053fc80c604b350000c585908001608017b9039e948032545648001e2bfabc000a08049df01819880022d1ba400068e5d78006c0801475001570801e0cfa2400fa08003130666008002083180500026c807c08156a9001e84815c08b014024e082cfc3000070821408002b3060eb8804a1cea2400280a7e14005c08038350018ec80400800c1100a8b4806e422d70007808013bb054760807e061c2400cc81164c000a0cbf8800380831e49000118800a080020b0800425008a85002a0802bbd000ba080a8026430004a2e2fc4004608003a9200c7080060d9d64001208003a107ed80803e541294001c08000df010ddc80542db1cc006c086c0a300003c81ac06707c02045fe76c028e08008590b8c3080280804b77006d80800c14b8d80030080ae9b00349880200d7758000408157e500144080260266e40034040584000e,
  0xd6ef6c0002082254300103080a6080062f017dcc8044026e64002e09daa00006081ac330004748018080af7f0037d4803c0801343001314809608013af00ae0081bc080dea700010883ce080107b00c26c809488f91400142b35f4000c0940240052034ce000320800805001bf4801e02a5c000240801145003bd8804e08001b7030cd4807008008c300d3a480ae080a98b004e60806c0802fb3000e28802608000a703a0348022080069d002f28801a78724c008a080004304e8f0800485393800420a2c54001413bc0400340206ac005c080217d01e9bc82503d36ec055e0800175080023b00f541000208001014364e4801e354d0000180c0590003ca9752800220802e1f00075c804a6c5f800034133f98004e096ea9900000c806c083b9fb00003c8026113188001e080025f01c2bc800c08db83300001480541b1664000633a63000180805945000ee08042,
  0x80214f01efe880120800ef9001cac8078080082900283c801e08128e3000118803c040e20007c08e7e8001808021f102ec38800c0a4a600020080333501dea080420802417069be480a208006070528c88064082f3ab0000f0803218919c002a534098000a033cb40080081494b0003348028080850d00047482ee0900d801b808000b308002e30bd6290004663360001a74f75c00480800061080017504f5bd0010080a24d0065ac800e597760017a0807e7d001b4482b6080006508001cd370d41002608007cd009094800a08032c9067920803202efb40010080008326eefc801e08000950a48e0800e08a344100001c801e080ae67000518800c471cd000420813c9300017c80a0036b64001208b26ff000048805a08038cf0004a480320800443003d70811408007ed02ec7880a81c5c98003c062a40000a080061f480b4c8042080046310612880d408013d53aca0080e44106d8002807d5f8003c0803ebf00105080ae,
  0x8004e15d5160800e7807240006ac3528000a0853c2f00003c801208005d50682808054080094f1c2c78801e69c4ec0032080091d08bc78801608b561f00006c8030080152b0a6efc80d40815b57000a9c800a08000290d1c7080c6080016707dd54800208676750000e080043e860800b008464bd00005880e20844b570001a48180ae02c401b85d2164021a0800c8903087081dc040438000a080387d01e5f4801a0e86900012082d1970000bc800a08bdb8005a01c1ac005608040eb005b5880343d2ed000502523d0007c020cb8002c080040f00ffe080240727d80060657958001835b898008213479c003608008ef001f98809c080074b00504081da09694ab00000c8174080821500963c83d855e9e40030080266f00150c806208006df0e8a30801c080021d01edf8801a61d3a4004e058808005a0e01ac000c0ad53c006a08001b101f0688020,
  0x35ee3c00360803c0100d7e8800c271c800030080025900ebe083da08001fd89d11c8396268840014a13e52c001608011d70283808018080035b08003f5007b91002448f948004e03414c005a0800bb90097c88012080007f06e3ac806205a35000100812d550001b0801814fb80001a0800a9365d70c808804581c00362c36d0001a08003fb015734806c0672ec00661e57080004110790004e09fc6c005a080007f08000bf067fe1004408039a1061c88800a08006d982be648134080013708003ad043f8505ac07a24c000a01b030006e02a1ac003a08000a308000d3306ea1001a0800c9104618c8018027ab40004130014004e3c9a380078080009d08003ad02c8f9000c085a7070000308048270b4000060800683034b0c80200b7b4c9000004803408187750001ec80f008000fb35c874801421269c005a0800a39011e1080780801b4f002de0801803a49000be080416503d6ec802a,
  0x4514f4002cc4bdf40028021c6c00c8090644004c19f0d4002419896c002612f878005a08bf77300007480160800fef014b68800c08017cb029a608024080010f0800683010189003233c044005a08002950079c0802e08015c500ae54804208027c5042ea0805a02b67400fc0805a7f00042c803c08df6c01505ba4fc00c20800e95109318802e1a220c005cb0f9b4000c08012b5002e3c828c075e1c002c447acc00180b84503000004800c080184900e6748010080000b08001998698a5000212bd50007e08030fd0082ac80a605ce9801160808bbb00086c80586aa3c4015211c698009671dd0c0010080610f00081c806817116c003408003df05ab7c8008080973300032c80bac00d400054081018900036880e84bceb800023dc5c40046186d68001ecd9d64000806cb24008e02c850005c08a608000a,
  0x8020c307ee3c817475f73c03d675711000065d4224001e8fb7b8004463a4800016056cac003c0497dc0054da079c00ba0805a7700dd4080c8080025f009bf080229d895400e43841440020080692f01da44800408000c713ce848002080f8ff000a78809008001b7081668800ad841c40090080201b05b6d480862be178006033f458000c08037010006e0803c080191b0014c8804608000438c30ac8014090d3590000148054082c5d50001b4800408004b101cca4802c081dc3500025c80580848a9700003c800c0833e51000054801208002f500618080140806d4f001b08806402c1f00068210440006c318d8805ca1a2c24007815a6540058080417b0003b4800804022c00460800293077448801e080015b00f4ec80320bd038003608bcc6f000074803a0802573001308805a0804bf701b87c80f6080150b0159d880662d864c000204d2b80016,
  0x68404c002a0805b3d004ce88042ac441400660b774800e40803bad0334008250131220018e464ccc001e08215c90006b8801c080273507e7508018096720001e08010a5541c14801208005d1015cc08008784cf0014208039eb00468c8050080043f0bc9bc800408006fd1277f480060f7008008494c35000ec44ceb80160080184907bc78811c084f83b00016080120808a4f0021c481920804b070058a8804608007270020ac837ac96188000a06fc6c0018a327d400240bc5ec006c037314009e16feb8001e1fcf34003c083babb00062c80480800fef15b9e4801c3e1a5c004e0913e00002080036d01203480467ba2f00102080181d010adc80a40809e3b00069480b208110690001e0803c08000e3080028d020f5901da081993900039c800e382028000601b82400061211000012080a49300577c802e0807063001c80804a6da71c0084,
  0x5ed12400180800cf714da74800208000e52d3fe880588ce368002408013d50033f08008080041b007ac080b40d599801960307bc003208005cb00bee880160805ed9002454809011daa400382712bc00ae080013901b4d0803a0803d03000ef480960800b930800d0809615d32c0030080d1ff0006cc809e0801a110387088222cbbc6c00d2080079d106ea0800a0802f0b00134480124df7780030080b69b001c98805a0317f4002c080067f00322c802e046e600054080f80b003948809e021e9c0066080007f0800295030cd100a60800d790134ac81f4052d3c014e080166f0062a08008188ab0003a0800161132c8480cc08010bb04b87c801805f0ac000e0364580010174048006ebf66ec0066251c5000520829c2700015c817c03473c003a0800151a94ca08138217470006e0801c8101879c802a080103d03cf80806a0805873002184801e0800607461c708002,
  0x814a170038f8812a1822ec00c6080006b0c22688018afed98009e080486d0032bc800a08131ed0021d880240f54f000c2a1c4dc038e080151f20b0508192251ae40038080002b235d8480540808eaf009afc801e2abdf80090080003b080031d04f32900600246b80064080011b03c570800e080e23d0009a48024080151101118c804c309ef4000e0810e80042a14c1c00180216340022080044305a060800208003e5007544800424cd14004a0800cb92fe480801808043f90137b0803c03f118001c02ec20002608009ad02bf4c804808006170e987c8094080de83000354801a336dd8018401abe0013e020bd4005a27b190008009878d1000010801608005110062ac806808007732c055480302887f4001208019930108b0803c7aa788003a0802a650012cc8074083a45900004c8126c0bbd0059a0801f39067274800a0801dd7002748806203a37c0004,
  0x2da40003c080692901b3f8801e314a8c00407f5f540006083a000078163290003c5cd4c8005606c7dc00ac44af240038080f60d0002a4802e01ad7800080daee800300dec3800cabb1c34005603d5e8005a1d7c8c021c07b9c4005e080c685000930801408051a301c2f8805828ae38002608036af00ab1c81fe08001f30225d0806acb88b4010a13922800340837000012058df4003223ef88009a080081504368c80fe08019b100102881e4080023b01de80801209ea0c001e08032e9006360803208002e700a1cc80540835b7500082c8154082a791000984809eb2bc1000d0597bd0000e08000e9080035501edcd006008001e7009cf4801c08001a5053d0c80741cd2640040088fbeb0001148020082ee2f00076c80285c85b4009614fa78001e09b49c00200800bfb001e1c803c082e7b3000a848066,
  0x4b4b6c00082843fc006670dc380024231c20002a080031d009d3c80061060c000360801763018a84800a08000ad02244080e40a16580084263f10004e7c10dc00260a1228016c081666d0016b08014087ae57000158800c08005f300b2f0805e080348b0251f481440801e6d047ae481980800dd328d1248062c74758035203a4ac007a281fe000b408007130077d8800c080bce10075e0804e080d28b00337c8004080510b005e2c8014c1c97c00420801ec5003a708036813514003008002d7007c0c800a08001bb22677080b008183a90000d080224d244c001208000433aad18803c08006b91d4b10802c713098002408002f5007c108078080006108000b5398aa1003a08056890019bc8038035024004e084cfed00016081ce0800829604ffc803a195e7000241e3f78002410a70000561c31bc00ee06b83800de0800a670fdfd484b008bbb4000e,
  0xce7d540016080013700ec7080a8080130d0050a080120802e850005f4800608004a301a1f0804a0801c2d05e85c8036080595700e99080340800b570f9e8880360800c110158ac800e627980003093d9600016080264b0131ac80604a7114008446d82c00200803325006d84820a08013f30082b88312080854b003afc80460bab58004408000fb0779e0812c50ab38018601d32400ba043f1800542a1be0001608003593e853c802a080277f01c1a0806015a32000024a9b4c00165e14900012023d0c00a80296f4010a0800e7102d9c8800408000670f9360802c078a5800160803b8903212480420801279009498802a080667d00114c8032080624b017920802808006df0027f080300663f000a808000b516dd608018073bf00006080881f008754807e0809749000a9884fac60d9400a008578830002c48068a836c4004812ded4000408009590e18c48024,
  0x8001395cd180800608052130363cc803e0f8458001e085aafd00008c8012080793f002368801008031a9005ec880264fc174001208005030068388078094688000408001d300a29080aa02927c0028080eee10003b4807e12c8700098023bc0032808001fd06243080b42d7ff80170080260500e34882c21d3b74004208002330229208020080009d08000b3075b610012086f39b000064805a094556b00002880160f5b14008004b2440040083132d00084c80140800af1001ccc801c05c70c0024081c4630003b480360fac38006c0809d610020d0800202de2c004208063c100b908802e08008e90051248012575dd8006e0d91ec0034796d9400140803f790074748132080067f068b2882085aceb8014c08012230030d0834807856000a608077c500024c801a08013eb058be0802e7ea3ec00540800125080066501f59d001808005150033fc809808007730387ac80845b30f4006c,
  0x1f16e8000e045044009008252110001dc80280800eb70026dc802c04e164013e022a380396152adc014208052c900052880185fbe480006054f24004a7c1068000a3cb93401760a88a4f0000088048080b3c5000668812c080099b02a3a080700800f47022680800608095e90053dc8042080276d0049508080080210d000cb08028083399500006080020c40c40088080010f03d824802608aa40000c03a7c8003a08003550800449011515007808001e7065b2c80503bf87c011e082cc41000648801e031794029424338400180374ac001a97db60005a06e114008204fba8002c276650007e080025f1fddec80580800dcd00d1f480d2026dc00348255ab000200550100018061cc00024290dc800b2080293f0037a4802034ce8c00120816b830004d080120adee400ae0309b000240587780034,
  0x80188500bb808584022208003008012d10019788048080757700a7d880060bca7c009a0814c2d0016688020080003d08000df8db7e900040808951004500801e0800d21012c0c8024080010d09e81480807b0de40028abff6c00200807c81016574803a08000590f289880501bcf5800b20802b8d056e148020436964002a081113500076080404c1a60002001ee60000406efe800300806c73002928803808023bf118948808e0b403c0072080011908001cf0127f9003607611c001402431c002298df30002601a93c005894b24c009608054df00079881dc080aa9500095083fa0800ec3509e4480260858f2d000050802aa6a2dc001028a91c003c01fc8c006e0946e80016080102b0d5f8480ae081806b000c0080364a4e640054059304017ac8c8c80014080cd67005050802a05b0ac00060800fa12a06d0806a0e3ff40078080008b08000ef03acbd0042,
  0x80064102e4ac80fc49f23c009e1302e80016080091d0f3534802c08008270265cc806c0801e4f000b3c804e0348a0004e080144503ab34818a08002a5013050807a08004fd00a96481c80803ea1003d54800c06a6ac00525f763000120800ce509e9ac80300803e2f00254481400551a4000a4a3e68000c08003c703d500801401eec8002a080017b05b27c8006137d8800b809ceb800380880245000028805e3c43740006482f100068080067f044f008268080174118b73082a20fcbec001c08018b30234b480260800f53002c3880220805d050002c4803608013eb002808802c34e760007004ab80008abd80f4003e4f4bd000460800a67001c2c804208003fb0e2c208020090ef79000020822608003ad04df6480c00fe58c0062181b700030094070001e08008ef1c406c801e080103d0a5b68800453da500008080222b000ee080a80802c0f07d5f08028,
  0x80033d3c67e880040801a2f01bed080360aa5bcd00000c80060bd108005a3d4484000e098e58002a08001150800239019d8500b413b08c001e0c85f000280800067080008bcad281000e080089b001f64802e48325800a20811fa500258c809c080149900525c800204ae48001e0800841002c9c81080802753000b74804e08001070800133028ae101de08005e72a0684802008001c101e93483a88f044c0018080026b009644804669c8b80030032208002a0800923a1d48c800208c060004208006a10061e4800a0801951024018802a08054c5000684803208001c909967080520818c710001d480240212dc008c080867d0036c4816c08000ef07710c827242d15001ba0840715000054801408009c7695cfc801c11f724012e03b720001208585c70001048034080016108001af05ae95001407f844000a082e949000228808a48141c0026080063d027ea8801e07404400660e74f000160800b7b0549e4827c,
  0x258f00086080124125e5d4801201d720001608001f7cc04ec80060800293204c48805408004fd00eac0801208000d3080047f052aad00060801877106110802aa82334000ca4c5ec014a0802629006390800c080055700748880060800eed03483c800202e678003408001010800175105d81000e0222c4005416738c0082145698008a080b58d005e74800208008dd009b208052082bd1700053480cc080188f0042fc80140661dc01623e864801c80800269018b48c0820fd62c0054a0704c00060800b57001c50802008136e50002308076080263f002ff48066085c27f00007880a80800d790cee9880020a1fdc1000014808e028ba800120800d2b00486c806e08015b50013888094101ca00248d9ab30001658bc6c001a080c707000cd0801c08416b90000488014081223500011080ae0805c51000f74803a080017b13998084ce287364000e0811e3d0000e8804e46705c00528452980038,
  0x838edf0000a48042046708000a946f7400680801d95002cfc801e0453680042080083f1be7ac800a080669b000b40807808064c70004b0805c080080500933880664aaafc02160804c3300bba0815610000295a49348090047d1c02e057cb64002a17d6c0004208020630d8ec4806602b4d0003c080001f1d2f6880840e06d0005a080052f11ee0c80028c2258001008003b900bfb88036080049357672c801e11ded0008a08006fb0115ec80c008000b3080013d1c4005004a084a537000038804608007cd00357c802035b664002a03b78800420a86ac007c0800c890793a480020802cff0008f8804c08011a7083c7080142c0df80004353160003604d0c4000c080051b003714808c03a8f4000c1c601c001e035b70019801cfc005223604c40060080127d006dc480b8056a9c0006081715f000b40802a08178df0000cc8008024bbc0046,
  0x80253d03a3b083ead98b7c00a80800cb500309c8032080900700a778803c093970000415f7080024080004f07a100800c9ead68001e08003594e483c8002080e4c70008d8802a0802e2d0336748064080187f003e7c807e0faf500110a91890014a0caef6900000480d2080014b080016f1582890174080085d00e41080d608009c7157464800e0803c530044a880241d4c40001008c76000240800dc7001f68817607577c02ac01ee0c007c080033b014d9c807e73986000068f598c001a08173830029e0800a069ce4000c0309240024081ac6900066c800c08002c56759e480081fe5cc0016085f8e5000078803691548c005423441400360812afd0018488288080122b0048a880480468d8003e03739c007e08000e502350080460802441011094808008225310000c480824ee250009c60eaa800780eb4e8001408057af027be080180702d000ba,
  0x1691e800d406b4400034080258d05df7880c61dd59400e408056e7001b24810e083004900082883debb854c00383779b4002879b72c004403f52c00700802b3100075c80081b3314006c080259d027f74808a0802ccb0014f8802a0800059186eec8016184fc800c609e6c4003c089033700003c80180800a851f9be4802c04f87400100800e95009ad480ec1e31c400462312e8008a8657c400020236e0001804f91000240800c7302f1e88054155740004c08003cb1e7b48800e02a25400240d640c0040080049d00525c802c0b2c9c0004a1c16c0026080229d02e1a88078081e45d0002f8803009d97800540558e001140a06303000008838e5d13a4003808007571bf70480060800293089120802a0801159003c2c804c2de82c002008001bb1a615c801801a23c002e1800007cd95d8c01e08004a3080062b0044ad004e,
  0x29485c002a02cbc0002e0803daf0053c480a4832e64026a08012af000de8807c067710003608000e3bac5dc801a05e0d000640ac9f8002c080eb3f0053908186a42fe401da02a010010e08041f3000a9c80121f6f30007c080008908000fb0770590012434904004e080023b36d87880b410437000480ef0a0001208009ef37adfc8044080eeab00014c80481bcb3c0030080071f840c4480466df818001eacb5f400a2089307900007881741ca790023008001250328f0801eb13fd40048762814005e0800883045078805a0800f290124ec808c0824c3d0000a48078181364025008002810800347019795000e9c209000cc82a608004808001f700e4988004030240002c035ee80042080084100bb5480121691c0000a097974004eb2d130000e1e8c9c00b2080114507b87080261c4ecc00e404dd34000a,
  0x5b9adc02e8080025100b184800e1dd50000422ad004003a08000a308001df07bd0900440ec680001e2ebb0c0022080555b002100802c080011903a5f880365e157c001e0800d85441800801241a24400160266d00032080026b011bcc80480800cc70050d4807e0803d330008c080a008001e7008e808230080d2890069a08034080364d0134588002081263b0002548010080c07d00012c80083728a4002e080029502c328801e1ba824004a109868000444aa500026b075d4002a721f10006608001e7250ff481a207d3a004f201d09400d80808f53012b3480626f8138008e0edd5c007e0800d13047a90801408002870141b88036be0da4001e0806427000260801c0801349006df8801a612c14001008009850565d480380951fc70000148018021c340072b399b0004808010a5005140801e3e4fa400540802b8d00a00c802208024d70006a88002,
  0x807e2f001f2080560915dc043c080024114f40c804436efbc006c08005991f22b48048584ffc00246a31cc005e045438015e08099af00f28c80421a954801f808012290132f88024080028d0847f0808e77cd24003c3dc5840012145c3800200801c19106c888022b3e26c00600ebbcc0026a89f680016080179f03ff0c802a080011908002d70311e9001e08028d900393c8042080293f01d74880360801565006804809601d1300062096f8f100001481ce080038f0188b0824024cad00016085b1dd00012c800c0800095031dc4801e080838f00045080060629ac000c08006bb00f38480800800fa7014774806668aa6000522e72440368b54ca4002208009a30687a8802a08238090006cc80185502fc0008080011901333c8012081b025001f90801c08021af01e0a8803e7293f400040800b5d00bab4801e080058f0074e880c81945a80114080059500eb00800a,
  0x80959b00753c806e080019104598081da0b36fc04240a6a1c000208004fd08009a3002f8100120800db700ebc4802e27ff00004208003f5047f7c8002080100301301880305a377800040801f0f023070801e1bc1ec0012080001f08000c50b1811002a545a5400124180c8000861a0a800942be000003e07c754007c0801f4b00a5e4802c08006df1c3244801808a2b9f00001c806008000f1028814806477bc74007e0800355d480808030080491901ec6080382929f000340805fe3000ac8806e08082df0002bc819c0951eb900000c819a08011ab000d008030080044f015c20807008000b3056dc080660907bc0300093e85d00000c8098080fb3f000194800a08017f3003ab080445f3d5800240800c41007e208034080035f605fb880900800d81271f6880960897235000054801202e818004208030c704a6c4801808a06c00260801367034468804e08000b501865c802a29f1580030077278004c,
  0x1c9fac000a0800199080041b021e110060079470001e083078500005480302612dc006008007d3133be480060806403000df8801e0809c49001524805a0801433297a6880080817645001da8822e08065fb001004802208060e9000e2880180800bcb011b38801e0800a63002d9c805691f6f0009a080082708ce5c801a089c36b000038801205027c00460802ccf0016988042080023b0a25c4804808000e50192e4805404afdc00440808821001da480760800ec3001518804e08487cf00039c841008003350100e4800c0801c4f000d0c803a56fc40002408007f7040bd8810a08025070219bc8016839bc8003277120c000c25b29c00467277d0004e05735400b6cd041800b2080030100a32c800c080addb000984802c12cbec005e080005374c928803c0800f2900282080c60230dc00b60624b8006a7211dc01a60600b8001e08375830006f480120bc2180022716dfc0084,
  0xd5c4800260817143001ef4803c08014b717c914803a080006b0a06e08020080275304fbe0801008001fd00b70080b008bc5ab000020802207023c0068080045d09e3bc803008066b9000d3480160800577026a008038080006d02365080180800a8500dd608070080033b159d80839823fb10036a0800293079944806608026650642308018080015d080059300d381001808007730104d0803e080004f645c9480400562bc00682bb964001e049268000c06e7d0003a08c46c0032080085301db58808409ee3000c00ad7d0001c2be8280066954e3400c8084f66f0000ac80ac08011d7020a0c8014023a4400062ebcb0009a080241701671c801e08003cb055a40805a0801ee3000894801a08006fb43fc8880540807825000ad08114075c8800520882b400b67f1b2804500807267000458805e0802e570098f4803c080166d009bac803c82782c003e763250001c2f3ef8001a,
  0x80038b00d2b480321310c8002223a4bc029a08006830656d08282080010702520c804408001f3080031302b0ad000c0f98840064141d140008c2b7e400480813cc900320c8006127b98009c080038b3f0500806adda84c00360801d990609c08140081b2c50007c081e008002a500d58080ee51b994002021f5cc007c15d74c00021a2ef800226621cc000e0815db1001588804603015c002a0805e0700a93880500800841025d78803408002e30469e0824208019510557448028080205101fc5c80020804c1500074880280395e8006e0801bd9000d9c803c2c8d9c00dc082934d000144803c4f8ad4002a02d4e005000f21e000587dabd0002408059570004088038ddd00800040800251009990800608128e3000114804a064850000a02607c004a08004bd06c7b88012080002f080024b05233d0034080018d9727ecc0565460d0002808001cd17d4e08024,
  0x8004a91e25bc803c032c1c00020800823003998800c080751f00b1a08028080bd950001b080804818d0000c0802c690434a880060a5fdc00460da5200002080032b008204801c085aac004424eb0c00160800277005af0801e08001250387fc8048d83fcc0096469b4800b0172d1802260827fa900026482ae0847d1700013080400809409002af0809c0809b95002ce8803c080065b005700801408004e11a2ec8801e08032ad06196c8018080195b225af481c20802287092c38816201c27c0006080018d051c6880540801da7001370806408037a900fdf8800c05eb30000608784490000b4801e080c289001e7880ea7e47f4001a08002a12f8b40808408000430366e8801c0800b65002d00803608001370377c480a808003a900d914808c04424c00a646eae0005603a2a40208087fe4017a5b9c50009e2af2740018c8827c0018080065b01c5ec800a0e3880002a,
  0x810e71000628801e081d74100185c80040825f3300018c801804e7d4008042656c002a05ef70002e2ca53400480809b9f0004748012730440005c0801f0f003e08803a08013ff00a9148024080175d17e884809654f360007208276b300054c81ec22b0b402fa080033d1512f0824c83d67800260800dff21eb048054057b5400c40f0f6c001808016a9005a8480021a29780004095460008c1a1b38006428e840005c03e008005408a50dd0000e0801201a1dc0010115d94005c08000c5393a3c803a085bf7b0000308018080038f005040801408101a50000e8804e080033d0168dc808208007519ed3d88062080167500569c80d60805fbd00154880080f2be807f802fcd8003408011a106db6080320b2f1c000a097d9d90000188030080236b02a918803c08000a73a0c508062299c0c0006037d0000640e8ae8001803e5c8002a,
  0x800b2d01e228803e080ff5b000e8480a60800305006f9080a40ba2080012081b77b00086c803c05ed9c0034039714005608000fb0800107079b59003608015831e7edc80360801ad701678080840800599007558816c08055c900036081ca868e7403360894d23000020800a0b054400ae0800cbb092d30806ea9d6b40024023374006a0886f8003c21c3c000120238bc00180800c5f05ff7c80088e2704003a03eef8000c0813d2d0022b0803c080f60d000348801205702400420809221000930802c7967a8003c08005770162e08036100000dd35bd4803a08017f502940080840800295469ed8802a0800b9b001df481acb63e1c001c08d941500003c8032080007106a81080700805f47000e70802608005f3004d6c80640800313c4fcd4800c080a10f00171c80480802d8900132c807209f39000d802dd800248080161302c4b081b0dbd5d0013801c8a0006049fa600024,
  0x800ce500e838801a08059d100034480100c8a54009e14dfb800d20ef02c00420801fd30aca00807e422adc00720b75e000dc098848900001880503e876801869f1d3c03040e01b40032080b39b00023081ea039ef4000c1b1404006228da20001c0808c1d00c348808c028430002e033654008c082e0bb0004ac804e0801069095b408048025c70001e8eec74002e0306d8000c02790000261a54140016080040903a968802a0221f401860814a1d000288812c1a7690002c0490780004080052944a4b080980800dab02744080b2ad7fcc02f649313000940800da345ff4881bc080007f08000e904c29100960800acf001974803e27e78800300800727016a98801e4578140012072bc8000a080116900a4c4802c2a7ec4001e0800df30221c08046080074f0bab7c80440803f9100bf848006080030102b7208004,
  0x80210d05e8548006080010110ebd0801402745800100800d4f064488803c08004fd839eb08120080177b18153086f6408594000e0cd508006406be800036080280701950c804a6f66800016084addd0002f4806c080823f0009b480d2241f680032081a5010000bc80240d4e4c001e2b8bf000283bd5a0003c0800f7f007488804a1c288c001208002d702ae9080400b52f000260aa194000c080229f005c7480060801cc900a78080b82a7b9000140af95c900000880780801f1b000bd8801233559c005a08063e90003a080de51583c032e92a85803ae0801d890017ac8026080064d2650a0801601a1e4005c0b82dc003a0853333000168806e0803bd70323fc804008079ab0009e480084339ac0016080091d0cea30801408001f3060c388004081003f001740803c0805035000dc8800c67d310000e0800e35009be480b4092c625000044800a08004c1004ba88030,
  0x8531490000fc801a0801a9312b998801e08042830155cc806608005ab002c00808a08ba7690000148208081227100099c80c00576cc021eb6722001aa478de4010e074db0004608002a11a7f84804e08075b90035288066399b1c00264834d0005a12874c003c0802659001ad4801808074fb0033ac801601f0c8005ad6edd4007e08016af01f9c88008371d9800343b1b40003067f0e000a2257934006808020890006dc803a08003b9005e6880ec083f00041e0841fbf000084802a0cdbf00006080b5ed00021c8054088b103000084804a0e66c8005e08017b302112c803828d06c0016a7c3d0005a1d595c0020080197900e3cc8184027eac0110da045c00642b8024001a080080f37adc8801e8cb3cc00060801f7b013690803c0804aef007898802425cf10000404b0480068080164f002ac8801608002b3006dec80a8,
  0x13f7b8003608096650041f4801e080b9cb007020801a08000a308006fb0231a5003a0802c590023e8803208153e30010b480880806475006aec80260443a8001c08000df0111c0800c083a00d0001f88042080cb03002c34800201bee000a2080074b00486480fc1168dc0006cacfd8001208061390003a48048463b74005401a38c001c1e446400800800dab06d27c805a34477001980816853000b608154080013708003a903d1e901f408044db04e1f081360800b5d00330c801a01ea7000060802bfd0007e4800a41c2b0000c08008bf0b8f088060048498017c1738c00006080d7bd000e0c824a080356f044520804853727000260800935d70c6c80160854a0f0001088030022218004e082c6b700054c802c080037100836c8064136eb4003c080ed55001d6480068dab18003e0281cc001e0800f4700f640811a07807c00300803d79028834805408005ad16f4bc800408196b100168c8060,
  0x85864b00004c833a0803ed700705080ce086d8bf00010c808827f63c000808009c700958c8022080015d26af9080600d4610004808005cb06cfc08018080028300b79080060800683003444800c256a0401a608247c1000160801e080049d080071f003ddd01080c674af0000048040080f6cb000c0c801e080227f000b288062bac28c00120918729000010802208009355b0bfc8012080105114c6e8800208002e30075ac816e69ae2800f628045c053a0800d8b002d08801601ad840006039b7000780802fd105cb208026082b06d000094800a08039250004808060180000d47a9c0c02408001b70f18d8803008037ab00c888803e12839c00303b692c0004080085300618c804e080806500dbd8800c020880003c50c6b8001a32e3c4002a08001bb06388080ca08002837475dc80240800443018234806e0801d4b0023688118045dc8002c0813aed0001c080b20800d851685dc8176044ab001d2080121d00218483a2,
  0x1c270005810026000664d5614005408031610058448018bbb81c0066c8fdf000680801e2b000760805a0803c43068d64801e0832a830000708034081cc0d0005288020081b7130002d8801c03c4b000189292e0001808001c915951080ba0800e174bf69c800e0570e0019084150001b20803a27000e3c83a869ca3400b808095e3007c14800608008ad02ec508048209f40002c061e08007c0805c2f0147f0801a0800b1104d7dc8010386184005a203f28000e259304001e08001072dd6f0801231dbdc001c080031d03195c803ecd0e980016080bfcf0001d4805a08003ad00d578804408001610e18f0801c080268107fc3880361061f400803bf0fc0168999ac400a02570ac006c023c1c00c8048cec000a08064c90005a0800e73cfcc00aec6f2d8006ac7119c00e40800925002934807408049e10021c48090,
  0x17b2f00032080c51b00031c800a0800b89040488803c08000bf080013d0153010050096260b00002080064dc62c006009f7cc004ed704c801b408003010231f08068080cd25000f40834008028db0729c0812c11b54801700800d3d00a28880060800a6f00220c80180801ca50015d48082209868003808004ff0235a880220804549002ff4800294b970005808012b3011160802c2699d800a8080006d080018d17162900dc0a0500008c07e1a800160800b57039edc80d4083a93900013c80104248fc00500430e400300803bcb000584802a1351a000520800133022794800c080323500456c8030080b50d00014480261624e8010e914e3404c808002e30c80fc800a026fb80060034a580018100003d77b638c09c0ca53000500ec450004e1458440042080055d00e81080100800be1016710800c081d7550004c8807a06055c00e401d23c00640dea2c0002,
  0x835fad000330808cb8736800ae05438c003a0829a910005288002080358f00a57c802a08023270f3ef080580800e4b18276080f00807eb90033c080b0083b59d0000e082aa98c9ac002c08002ef012a9c803608008f50018f880662df08c00960819a3b0007d08058080015139006080069b92bc0074080da290018c4801c100003b0ff0fc80920954bd700001080a808002a108004bd009701025e080303709537480220800bf58400008014047f98005208230a7000144807808051cb001254804e04bf48004208712bd0000548020081120d00010480ee08031090306188056025c5400ae08000950e0500802e789b4c00b401b4bc00060800d0f6ccc308030cdb330001456643800e2072e04004ea0051800660b30940038080118d00125c807808005cb03850482b20803cb5000938813002f1d800f6036f9c00321f86c80066539da400460fbfd0000c08047fb0099d88054,
  0x29ab2400220800f6b000f48800c6680a0010408f8b80076085e47d00006c8002dcf8e80064081ed030001e080625da09400420836265000068806c08005293877c08046298e9c002a08018d1038be0800614795400620800d81044b908006051fdc0018080281b000cac80160802abb0065b88066b06a5403b608161830002f083f408016070ba0488050071ff800362a985c000c080f925000ba4803a0314d000141e39b8000429ab40008c262508001c01b030001e0dde14002a0806bef011d6080b0789e00000605b4bc003a4f87800006836cac00420269700024077628009e08019fd02363c80040cc7440038429f5c00b80800e6b009f54808a080024b0f1770812208005150133e480dcc2e23c00c05e2a4400320caa500048ce3200006c100a78001c0800a571499708030,
  0xa06ce000060803df3000804800e0800a7f040bb880600803d6f0003b8804c01b4e0005a2a939c00080336dc00161c3950006e031394002a08005e726b7c0804808a1ea300007080dc080594d0042d88026154c840046081028300066080e407195801bc080085100dda0844a0898789000024804808002ab01cfa480c8080059906ab8c80d00805273000bc4801a18857800340800119013830802c07b178001215187c007808039bb00e62c801e72c998003a0800409ccb334804a17144000300800e9b119f608006aa3c0c0060080062f16b644801c08004eb015b7c800608554cb0003308020086fbd700005080183786a000060800407080049d007c9d003008154010008ec80540801c2b000d94802a080cd9f000bc880060802755000c44810e08029870c1750800a080015d01584c822a080fed70009288022afae8c05a61000013c1363880360c07bc00240800a810ba1a4800e082cbdf0002c88006,
  0x802ec303270880480800dcd01e778801610e42c005a08001cd228bb880440801d23004d9080a81eab40001808030e502833080040800b2d7eabd880568e406c0028080016f080075100fc2502400800a4940b9248354a3563c032a0de0f000bca025a8002a0811e2b0001ac807880b82c0066080022300c81880363fd12c0010042a8c000e108d60002a0856cdd0000dc80340806b8900ca74802a0800529316890801408009f5034658804208023bf000d3480540809eb30001e4802808018eb0021248006080003d08005950be6e1002a08000df080011b01497d005c0803e630152bc807c08003d7070824802c08287a7000bec80067916a800b408000e3035230804c08003f5045a08828408014450b9ab080240800f4d005038809608007e100c6bc8096223d30009c0801543002198814a080170906a6e482e20804505007d8080343ee068001e080058f3cd9bc804840b5340074081bceb0000d48066080008b023a2880163fe8d40006,
  0xd98a8003608000e9012c5480180800151532aac802608001b100d9d0807008001cd00a830801e02ccac002a080092529bd40809c08008dd18df08800c093fc9900003080265f20e4005e08a87c700001881ee0239bc00a00804fff005ea48090079e9c000816312c000c08003f10318048042080353306110080640800757001ed880140800fa7004550806a0800c5f0037748056472390002a080037100a2148016080df990058b0800608003a90508d4803c02ab34003228c7d8007208029f3005b0c804e080118d0d76c880a0080521f007a8882e2084261f00003c832ada6d3001ec144a68001a2b597c00780800419011e4c800c08036e90053fc800c09076c006408023d500f63c803c01a54400200802947003d4c806a080d4dd00087080140817a35000208805e09d104000e0802581006290808223d15c00022c5f8800b4080032b024220801e0816aff00017c809428d49c007a,
  0x80066504206c807408009f50c4a2c80343dd334004e08006b901f8608048084c57f00027081cec23d6c03c61c93c8006c0805d65005490802c080bac10010288042080079d02ac948048028c94002806b5bc004808004930063fc800c6b61fc0026071f60002e64d694001e22f51800249ed60002c008018550623808084395378002a0807807002fd4803c0b0884002e186390000e0364c4005a0800c77002480801608005812adc2c8018089664000e0bec480010080042d02db58800ebf819c002e080a397001170801e092ee7f00000c801e284f28009808321a70001b8814e07dc4c0038580cdc006604ed1000940451c800660800653010c7480c0080035900660c802608005cf00439080a089b830000c151ed800440bd5f000de082737d0008bc81f208140570001d081d80800251080046300a801000e0f491c00a6,
  0xa96ed0002808002d73e9820801e3533640008080e37d00017c807c0443dc001e11c22000367d81940042364350003008016130023d0801e080012502f3048012080044938eb9080780366000012082f87f00009c803c08039af0070ec806008075f50011ac807808002e702e854801ea9b1c8000608000c108001bb032d850014080804b01322c804076e5f4000e028b280040080007f01fde8804403ff20002840047000300803b710012f08078080004f08000d30f600100668d0fcc000e08028db02135880b21348d4001431f87400880804e85010e84811a08002236479b8817c27349001180aabe000c6122b5c006e0804025000e488004080926b0001b08164080092f0073d88048051478007208008db1fe5e481da082253b00134080289ef130002c6295d8005a0800d69025654800c8ea41c0022042738002c082c10001608068bd013f2c803c,
  0x8095890007e08080105c200028080118d0e6eb0800e02e30c00642d6d2c0038080e9630005b4800a0805efd01c45880b4080161510cd40808c4318b8021c05b9f0016808001a30501e0805a01dac40040081544f0030e4800e036550009c080085926b558806a080008903a3a4802c029c74002208002591872788006080035505e6a4809c0800dd301278c8020d2c77c00160a8d380050117b98006a6ed9e4001e080032900e088800c286fb000b63a6ffc0096064a98005a080c5a700013c8046400908001e0800445034494806c080016708003b303a825006e0802e57007b58811a0c359c0198080821f003784805808008ef08a174800e0820eb700008880761beb1400482d036c003008003e530a1948066080034754285081340803925003308809c080abc5000830807c08070ff001218803241f50c000c080bc77003a64801c081d83900042c806006105c004a,
  0x80452b008154832a0803a5104482080ec080e893001a788006065c3c0046043fb0003808011150d52008018080010100f8b080400f8eb0000e080143b0401a4802e08000a308000c1018fa900140b1790003608009a3133f9c8016119e080008024db8004c080031323b9b08078080041b05c28080b00800acf092f208042085a1c900010480640800bcb0022ec804a0800295005bc08162080759d004d0c80187df9cc0058082dc4700012c80140800821003f5c803a08000ad080010d642901009c0632e8015ec3d3fc04aa08001df20381880ae0802531000c7c802e0800359365400801a0b778400044f0a34007a080002527c6d0801c0800295080035b0194e9004232d45c007e080d085001f6880020801aad0bebec802a0446c00022080151f000edc800208085870029688016902f1c005a3373380044080391d02909080a008001eb0c765080a20f026400300801639000f3c801208e728003e08492fb0003ac8016,
  0xbd8ddc01240d6ee4015602f658015e23ff5c00240846ce500017c801c0805827014ea480720815d49000b288006569f4c0036254eb0008c080722f01601880240802fcf020b1080280808e51002ac0800208021b500553c80040803e8104ba2c802c080016f024db4803605abb000be1bf3e400126090f0004808966e90000c08038025ff0010e080035b0369a4829e15cd08001e08011e700dd1c80c208005fb842be88034250d70008c361da800120808acd00358c8028080085105435480ba08022030007b0805008017090011b0823e09ebd8b00000c804e0800883012e588018d77b280086080e72f002f5c80342458ec000e0833dff000238800634aa94003608005db3172a0804c080a5e3000168805c084190000c01fc8800120804165000a1c803408002e30551c480241a366400cc8470d401e608000b308001510459c1020008003e5004540802a080568d0021bc801c,
  0x80029323909080a0080017b0134d080560801ba7009cf48018875d94009408024d9007f5c801e080181d07ef308026080201b05b07c801e01c2c8003a03ce64001a0801e0b06ece0805401fa780006082a60500010c800a08003b9027eb8804404249000100803d00018080007f0315c080780bd210009227c7dc00042ec974002a0800d1300ca50806c2b24c80210083745d000078820c08001b105b24083fc08000c705873880c61bf6c400a82fa2ec0036080600001c0800a8104771880122415e4000c0803b81003aa4800c8cb1640036479088006e06cc2c0078206af4002808000ef080020b03bb75000e08004250068f08010022710001856cb80006208003590074cc80e80800d2d1e4e2480300804289009aec800c08004b1080055100429d0030177b04003c080026b021e94803c02817c003609d668003c0800829c429c0813e080cdd300075c8224,
  0x84effb00023c8358084af4100038481b6021b4000a4129d5800340800a991623f08008080008317de80800a46d904000c024d5c000635da6800aa080157d000b2c801c4c15a400560802ec10022908054080092302c10880840800101016c6082dc04280800343ad1c0001a08014b1000c1c800a783048000c0803ba70007208092d7bc6400c409b5bc01fa4cc34000763197c4004a080aa3b00b6c0800c03fc08001e08004930f034c80180823c950009448064080065b0040a4804aaefee0008808050c9000bd080ea0807d4500096c806c0800c5f00a3d4804a8792f0002e07254c00a808005cb0080f4800e2fec2800062d09f40090080c0c002e21924000d8080b1e50017d0807e08007b50058d4801402d4c4011a01df4800e40800a93a873708030080018503fdf080e82f5bc0000206c96402fe0419400218,
  0x809c65006c0c80960801931078f00806247eaa4008e082c4bf0001e0806c572148000604dd9c004205ff2800180435d8000e087bdd500005c807c08002f90482dc804e818f5800980800443010b28803c0548b0003022f150001c0802717034638803806df2800a60800b2d13052480500724fc03520801915021e58804e378cfc0018c0794400060803aeb000e408020232580005e082caad00009c80ba0800a1f8027d082be08019b1013ecc801e586158000c080130d00228080260800083080015d4d698d00a817618c0028082f7050000b480020800b8d125510806c08873130000c8801e1a398400fc49522400100779f400ae080a85500022880920801a0500174480360800287405d7880e208002bd0055ec81081a05bc00928a9980006604f2f400540e4b540036080006108001071c4421001008398110004808078080042d0074d080a82eb24000f2,
  0x8008ef0018f080060803be300ab548054081c13900036c804402785401f28ff1b0006415295801a40ede40006608030cb00267c801e51cfd8001a5097ac0042dd7f8000460800527aeda7c80448a51140070080115f01991480b4080033d02318480f83ef78c01fc0330540152082e5050009c8801002a1f800266fe4f40058724944001844d594005a01f968006e089d07300001c800a080107300bbc8804e78b8bc000801d18c000c08002cf0624ac804e674fa8005e4a250c001e080016108b3b0807e074f7c0018081b83300042c804e080b8a5002cb8801a08005ad0800683004a6d00f605dfb8005a3e980c001802c58402680e3c7c03380808fe100ba1480ae01ce98003002bb380018c36578005a08029870007b48040080013908001bb0c10150042558ba000600800ac148a620802c08015050053a8802e,
  0x8007bb1858bc806610840800240868237000240800c150a68008015078800060801ec100ab1c800a0d528800600800773010428801208004b10114e4804adb08f000e80800bdd006e40803c078ee8001a22621c003402cf64002a03bd1800080815f85000278803408a26d3000060806008006c502346080681fea700004084168001e0275f4000e0d927000520c165c0024846cb400625c6bc0011a098ddd5000014803001bd94055e0801ac906277081560822f8700034c80541ab5d400163509d000a87ccce0000c07d208002a06369c00d20800dbd06dc5080060813b6d00033c80e00800be9926b3c8024084a57500004c80100217d4000604da30003008001cf01d4f0801e30179400c0022b3c0014080059903361c80660800025080058f07fc41003c090be1500005880120802ed301a374808208000c74320608018,
  0x4150c000540801d9f002038806608041bf00047c800a081f7e10002288062080375d00090482bc01baec00a80823f6f00102c801e02f0d0000808008dd00f6a0800a1900a400ba5d4c0800da8a984400105760cc00360950280006088f44002008005d50818bc803002836c00360805e570003808088080178d0a9a7081b80801367005200819e08005b303f9c481381f894c000408002efae6e1c80180850a1f00024c801201abf8001ea5ffb400a8080ca9d000bdc801a08000d30f204880060800b8da56694803408019a90034a48008080226300eefc802808002596c4fbc8032027100005a0805a2f000a3c80b83283bc00ba0813333001c98818808042d30531f8805209d201900000c803808005cb1870f4803a0807f4b00075080021c6204007808016930d79248550080017b249f3c80445ddcb400280608dc000208005f3a19e60800c335af800240800d3f046c008016,
  0x80047fcfc8388036035eac0142083cd2700004880183846a8007208093d700243c801e0801e71004c9880060800167136b248002211ee8001208010a31b51bc80a2081ef130000a0805408157c70001e880c4d8c390004806bfa000fc381798002c8e411001aa080122b00353c801c254c0400385d88dc01da079ee0000a0802bcd0151a4800c533dcc0012081a9d50010b0802a0829cff00057c801a080001f41b4c880640dcc800020dbbcc0007608005650059c4801402ae2c03540801a350083e482107720040082068e20000805cdd000160800bb917102480a80864ce70000cc801e088f7fb00004880540800de700e1308012080a5a30062ac802a6d91e800200800419029698800a080e04500087c8024080b83900846c808a5158080018132498006081f258001e083361d0000e48048080016f103bb4800c06678c0012875cd00008,
  0x2ddf14003c05631c002a08001bb082d7080720250d400aa02ac2802d4080e76100111080180803a1305ef808002049094003a0802fcf0005e8802008008db07928880060802921000adc80340b1834000c08006f1002874802c0eac4c00040805beb005acc80c6100006109849080cc0803a6d0246d8801803b7780024144fc000bc01f8f8030a04356c006203469000960c129fd0000048028080004714a3e481761e98c80048080096b99684880cc03482001360203ac003e14bdd800280800a4903de7880180836ee1000048803208170db00011c8046080091d0058388078080094d003bb880381e8d6800225f85e400182be5ac00aa08004490075e080b808003737fac7081ac674dc80054080715d01ce70804c08001df037488828408155dd0000b0800a0802f090103d48038080204700475480be0805fc5008430808c178f180082080006d05abf4818e,
  0x89b1d0000c1699980090a34cb8007e39305400380800abd047a2c8090aa2b440028081178b0002c480540430d40018d88fac0048080048127431481280580ac0030081073f00013c8022080c45500a1a080f8080f359001310807c047f2800324d413c001023562c0032080247d00299080840506980034080052f03c060802408008ef197c88802c0800551002c80806a09e28c0020080782500ea8c80760d368004be08002d700ed8c804e0800a6f399998800c019e70006a04dc4c00a208011fb003828800608021b3003c9c806e080ab0700b110805e08002cf08007db0084850066149928004a12797c002a0800e9512f3e0808e0801ab1003c6c8078023b5c02240801c4b010504807897113400220802231004f98801404e710007c0866e8d0000d88024080008b080010d09c8d1009e080c221002f24810cbc8554002c081a50f002294807e1362080076,
  0x15fca400c401d54400c80802b99021f7c8006064f00003c08075bb00fa288048080137b009388801c139d4000661d886c001208002dd147d50800e080b2f900969480223f6630000c3fb808000808042dd005c48801605157c000e080041b1a8000805808000891ed71080020834e550004fc80100944940050080059f19bd2480580965d3d0000248110b810b400ae08028130009e0800a080062b0040a480f815e2dc0166080003d09dad0814c08013af01485882f408018ad00b750810607577400180464640018877a4c002095e55c0004080dea7001b9c8032028108001e1a1eb4007c0bd534006e156e38002e0b8d4c00140743540010080006575ab84800e67d878000408015490185a080247b88c8003c2e42e0002c3632c800ca08473a70003fc82600800d8d07520c82b80379dc0010080011b6cb934802a,
  0x800bdd0022388002080e2d3005bfc800c08d617100002c803609dbc1f00001080ba0805b010007c48042082c971000a28800a12d3740008080904f001394801808338f900005c8030082a52f0000dc803408009055d09cc810202686801bc08001a500a560804a0801c2701e0a4803609263650000208066080035f44213c805a0800e4b002a2080220800c25001494815826df64003c0aa59c008808008151d3f348002232760004629994c0014080973700017c8018081eff70000bc802e08002870862e0805039df00000c080184d00209880d262f89c003470131c00b00e949400e83d337401fa0aa5d8008e08002e76be914801e080f373004ce08030080006b08000c5107a01004a116fb4004c0800b29024744801a080158300fa60804e0808a5b002efc801c0800eef041154800e342170003cac65c80024080028384f530800a08029870059c4802002945c00fc0804e85000304800436cf9c053c,
  0x819a3f000e38800a080279b0063248032081f589000dc0800a04608c001e0b21100044034988001e0802c2f0191b4803408669fd00003c8002081f2a10001c0808a0cdfb4003a0f9558005aab33cc007a080046307427080b8080950500d56083a8080154300a23080200ffd9000703c1bf0004a01c564000402d0e4001208287150000f080440282b8000c5dc37000222bcfd40078081960f001d34800e080003506bd8080100804969005520806e491b7c003a080315d0008108060080008b08001851c317100383854e000ba08001d30a4f74802a2a086800240225700048080015b103c40800a08190fd0018248020080ce990001dc809c0820dbf00007480de080015136f0888046080045d122154806c08e882b00002480d4792c8c016c0c18fc01da0802af1000ae084d40800e3b011988801274f40c00140810f61000d1c800608001f31a10e0801edd542c0016,
  0x509734008a4c6078001675276c0042029bf8003e080279507a5ac80c4080244d00243c801e08020e7016068800c0800683030a2080680806d93001250804608006bb062a6c80cc083ca1f00032481100a3bec01121264f8008602ca34019010000c71ec744821608014e7000f90827601aafc00120801085029b8080980b1890000c080908b0001a8804e08021fb00244c804808043cf003ba4802e04ecf0000e08179f50001b4803608007f7004868805408002b3010d8080d008006ad87d7a0800c083e36b0003188224080006105f78080faa65f540002097fe8001c08035810046508044d9c118001808055ed004298800c3bc780003a026f64006207b81801da080025117f9d4800a080035f82248080ce08451fd000064804e16ff480010083f0cd0000d8800e08059e9008efc80160475e00026083479b00012480040804a1d004c74835c0800823184b14802e08007c9424c388020,
  0x123518001c0800757015f00804a9923a4004e0800a6f06c250800a08005e75ae04c801e08000ef018d8080120800e5d199974802a10de9800320802a7300123480041044e400060800101080bb080540800595166428801a1e3944005e51649800260bc774004e0802b6d0133d08028080093500dd40807218cb34000e0810efb0005c080a60a2ab7500000c800e543548010608079cd00021c80f01969140170080112702a034811e080188f02859083c8080194900c8c0804c0b78580092084f7e700013c8040080010d06bed4800208621ef0002808058080b213006210800208f83150000648036025460009607313c000608010792717f8803a080058f502c8c801408009253d73d4803c02215c0016027a380018523d280042080051715adc480260c8e48002eca3cd401500804135000474802a0819ee500064880064a9f7c010e02e290000cacd3e8000e,
  0x80136919697880400800871002808804a2322dc001608013df088e78803c08000476129c080200805aa901ca008394316518023c33a720002a89e7a4006648eec0007c080047f0796c8801a0804a87011254801008485b100012c808ab26b60001e08008e17cfdf480023570a00004af1b3800f83e7668001c08004ff00e5b08018080006d36f54080140b6201b00000880047374f00032155b54002e50c7f0006e0801a230095d4800422e60c006e020bf0008e0842e3b0000b4800e08037030019d8800a08004c11d877c804e085d53b000228801238c304004424effc007c086ab9100008480080825807000104804e0265d805fa080529300041c8010080b37d0005c4804208002e70155408012080a511008484805410d124000c0c8934007e0800067151da080120215f401da1335d8015e43f94c005a0812dd300063880121bc934001e,
  0x80001f080009d5efa1100121d0c64009208112b10009988010200000b5485f8c10e026e44004a8bb188006008007db0035488016080abd70028bc806608004253ac2c0804408ea539000038801e418e3400c60feab0020203450c01fe080afd5000ed080066bf7240020080067f27a4ec80288a8034003025f134006608031a901d748815209bda4d00001480360800bb715a508801e55a14c010c0825277000d748092251ea000b4073f180096080040701292c807e0800ed522a1108010ce44b0000e0821d40012095711b000010800c0824a2d000278803a080235900edfc801208001994a7900804a08085ff000d04803c3b2b2c00cc217e2c001e10c5a000060956a400ae080cedd000158808e08000711d8cec8134ba9af400dc66318c0090080733d00e8a480d8db041401be0800eb90956b080180801edd004d00805208040eb02ad8c801401c3cc001e,
  0x80011912ffc48118080020b00fe1c80a208092bf003ac8802408001bb00e6a0800225a86c00480800d031365a480780806c2900295c807e08003df0047e080dc0800823002b9880440812ab70001a0819c303d380336087e061000174813e040b00000808024bb06d070800a212694000e093640004cdb0528001408040b7000800812608001750cc90480840800655389e64801208006852834d8802a2dc03400b808007e104d78480180800af17030bc806208000a709119080280804f49002580801408617a7000028803a08002bd07598480961a3778009c20c280009c08293c500052880020801159089014804e0800a85011b48801808008cb015db880067a608400540800a7b01193c801e21ca48005408651e30001608646080009708000ef020425005408000bf41880c800c08001c904374c803c080521500030c806e080306700c940801e08121f7003584803c0e6e9c00280447b4006e082027b0006e080040867ea90000d88024,
  0x1174bc004208036b9000be880062fb0d4002a080455300811880420803e29004df480900848cb90000e480660802bcd01ce7880620806faf00d684804c0806a6901e9cc804808002331048d480201ff03c00420805d3d002c68807c080008b49ec00800c0844e6d000048803c08002e3d6b8d080140805c47001ad88018aa1bd8000a01ed14003209686000660800097030304804608000d3080041b0173b9000811b4d8002208f80c9000024802a080139120da208026080037300604480a0080d67b002a2481b608004cd41d4f8822e080cf400480802135017ebc856c5d8524001e08001cd161648801608003773dbf6c800205ef18005803ec8800440822dc30007c0800a0800e950082ec800e0800f4d018f70803c0801b37000928802449cb70002a1680dc001652e4b00012734d6c00020adca8002e244b24001a080079f039688808210000650d16f48060034fbc002c08012c100470c8030,
  0x8000f10147a880440b114000060815f0b00089c804ec1d738002e08018d703f45c800c083c73d00003c803c08008e9069b048050083c5c00e408143690012f4802408189b300190c80c40813cb50004ec80120801c8b0030f0806e33ee0c00660a7c3800460900e7f00003c80780819b8f000b7c806601f920002a73461c033c0800b0302102484100806a75000c748030510f04001c0800bf5002c64800e2c8fc000160800a93059bbc803c0800cbb19b3e48014081bef300031480ae77952800285277d800020225740078274d5400360802d07006d588042080092317ff0c801886ffb4006c080fa9d00575c802e8686800002c66a2400760283b0004261ec6c005008018491bd9fc80123193a80010a7f5980036080069d39f2348062080080f7e3ad88118045ee800480802627098448817008005ab381b98814a080064118ca7c8354083634d0005448010,
  0x1749480038080495501349880540803df3061f7080940801279010218809809a0b8003c08003d70597808004080183506fb8880142ec8b000dc796b78000cbe9380007808172e7000ff0804e842d84000608000c19101e8806e080096bc1d4d48202080a5a70031f880060831d8d00072c803808015c500161c802a03e6f8000c08000fb08008ef00ffe1001254b5ac004614f6d00020096830002408001cf00bab88058857598001e1cfecc00140e6584002408101c9000194804caf7274000e0aab437000008801e0800cb501f2ec801c6c930c00a808011a500173481b01a954401b801cba4020808014bd000aec8002080458f000b50809002bb50009002609001180801ead006e40807464e778004c65e2c000065bea1400983a657c00582312ac00260de0b800de08048cd01336c802a0802f6f00b1c8804608017f301b2ac8012,
  0x8009f7021dec80120802ac5038e5080201c9ed0003c14cba80024082c9410000d0804842a220001c180001114911880360800c07411a148006199d7000487045e0000c0800f17001a888050080007f02c4888066080406d001684807e08028d908002080180aa99000460805713028d4c8072080049d33f6008086094ab40208081ac5d00081c83c806fcd4001c2aaee4002a06a6f80026939de4001808002592661bc800a0800ad95df4c880560225ac00160907e0005c0804e950021388042053ef4028e02072800662568ac001c04ad3c000808019b100150480a001f02c00180800b2d349314801e0af6c800180800f4703b388800208019330384dc801c08030670830c4805c080a757009614814a025df0002227669c0036080004739a020816a0800aa900323c801e0828835000cd0844204f344002a08003a10475c8803c0800a6101ea80800c,
  0x80060d005e1481640915b770000148028080002f196464813a08044db0152c8800a06e0c4001e080ac150007388030080e71f00586880143b1b8000580971d0000205938c004e08081df0005f0801c0801a211cd4a880201aee8800ac08002b30d78e08102081489f0007bc823450b41c02d804e8fc00de083861b000188800a086602f0000e4817608000ef0263a8800adc8f9c006e0804705000428800c08001b108001c900fc810046084849300030c80540800e1d002e14801408001cd09cc64804c088a4a500003c80020802cdb000bc880060805617005fbc80540bc09c00788dea44002a0800223675cd080100806341007cb080120800e27003294807e0803b210153908008080010701fc40804608008333080c4800808b5769000014803c021e6c00ac188a9c0044211894005a08003b9008bd88724080c881003a5080b008e112d000010801c0805b3d01a2c88030027588000c0800347004bc080500801bc501c5e08046,
  0x800655732db4801e08017090573a0806c080295d095938804608210b900006c81dc0807ca3000854809c080015d011134819e7cf3700120d3caf0003a0800b890a5a8c806604539000ce1db1bc002a08008e9cb1e20803a0803805000c8480cc097910100000c8024080799100a0d4805c1c38c4001c0801a2d00ef34800e080071fae9e008012cef824001608006d30077d080ba08102ad000e0480020b4b680022c59d0c007208008ef0079b0802008002f5004d308130bd05700102032e2c02c4083d361000384803e0800c910024c8805202ccc4000e2c4488001e080b91500022480720b2736d000008800a1f7a9c00ce080549d0227a88022080020b0a5144811408956270000fc819208003f5015a6880122b3aac0048080128f000c6c80261babb8001e2967dc000c028fdc005a0800ceb0053c0808408052c900086880e4932fb000720a69ac01500415b40004,
  0x803c170552408030204560008808011a502c61080680800161018e0080a00800427ce7b40803c09f318001a08018c10266cc802a0803a030071c0800c19a5b800c6bea17c02580805e39009524806408029f3031524800208108f5000860803a14ff64001e0800a99c387f08086080f4bd000d0480c60b92b802b8309e4800060801ebb0c10948060024914005204ca88002a19ccd4010a02dcd0019808001071fcd60800454cbb8002a1a9c640006c2ad08000c073b60000608001c901a94c80b0146d5c0064085a3ef00006c8006072ba000c604c5840024080368b00efdc809608034f1025f20806cafa088006c08001250863d080440801091004d38804c080138b00e250808c0814cdd0009b88042080894d00026c800a1087e0003c08002b30206e880780801fff00985880bc10d440013c0803e23026e988042add1bc000e0f33f80006,
  0x44b6800d202985c002a084b70000e3abdb4001c033ec40002b4d3a800549aa6b0002a080005909b47481c0044064003e08015b5001360801224f2cc00b8080017b01e81c803e0ca2d0007e08013af0011e48096080074f09f1288504102ce00072080a5c500097c8036c5f750000637997c00107c302c000605bd880026080228702c1ac810608011ab002580822a064144003a08071d1012d08800c026ee000140803c2906acd880040917b8f000030800c085f189000078800c08000e310c740808a080065b0025bc8012080510b024fd88018080035f009f78801408013910cd9d0801208074b70053d4804e026d500046283c74008c0aadc4014a1f1e880052033e6400c6080c9d90004c883c608008c30cf3548008085cf4002a3a4798004008001370834a8800e0802e9701f5448030082fff500017c8028080363507a5bc8086,
  0x22ed6800a49efc90007e080efe900017c83340808687001374816894a99400140800e710141f4804e08010250f240880360802a9d002d94803c08018d9001304807003372c001808241630003b4801ac2f350001c6730c800201fbec8003a76b174003206a760001208001f7102c6480ee0518a000e609604c01ae4073580024080048b005c10806c4148e80044733390000c61697800b4080052713ecd0806c080252700165880c008037ab00834880d208044c90006bc84560990680010080017f01c7888024c13bc000185b35f000180a12e0002408000a702446880180800ffd1805588026080115900dbec80520807e29000a3880b0c8a18800ca080004f08001c91e3ffd006208035b700304080d608030a900f66c81ce08000491644d8807202294400208102cc002803cfb400083dfd4400060270c8001c83ff100024,
  0x239c4014c08100a300172480820f1f50017a0802c2f0313bc82961726d00214080128f034368810e083b9ad000624800e1663300018084b94f0000e08030080793f000280801813013000100d2e100032080f6ad003c14801c1a3e140020195ab40004080c595002bbc80780800c5b083ed4807e080024b012de0802c0edef80054080016100dd20801008001cd00dbc08054504d98002a0801c81004bb480020806727000bc08024081e8b90004288046052ca400424a452800120825ca500024c80d20806c910007e083bc0b409801360952e1f00000c811c08012af2ed7d48046080e621000318801408096a7002b30808e03f60c00240811821001734801e08170e7002df0802c080160f00731880b85707f800b41f6c80009008008f507ffe0805c0839e5f0002d8801208004cf022ab4802414fc5c00a20802c35005398807c080a6cf001800805408001b7080067f011629000202d10400be,
  0x80061714afa880080804645001a18801615f87c002a0800cfb0013f8804a0800bfb012d6c80701b56ac032c194f8c00c00421b40004777c3c0066080018500bb08801e31a6dc00c6080009d0179a081049f0d2800780c1bf800280800dc7009ca880060800d8150a72c80140800a1354d48c804e080239510bfe8800a0803a150023f480ba01c2c00002080061179250c801c0810e7f0007d4800208006a1107980803a08069e5005a8480600c91ec016e080044fb25ed081c40821e45000cb883a00802287000ca88228080ae9d003af8802008093b5009748801c08001dfc4b1e080080803c01002530802208002f512bf9480900a825e700000c80500824f7f00041c80340801271028884802601ed280006066efc00360802327001ba080181cd71000126c8b940036080283f009ca0801e361304003608019db01f2f8802e08c2a4004e17a24000020816f130001dc8004080018d02559c8084,
  0x8023dd00305c80a20800971d088a8800cafc9d0001229a9bc00280da2d4003008018b9147594800855fbdc003443c8e4003c08007551b518480140808c6f0062d4803c0800287005b54802a0b3018010e0eba84011816980c07280805b2500061c800403db0c00067e7218001e0800fa110ea44805a081a2af0000d88006080028307ac4c80020af268004813a28800245929f0001c01aaa800963c057c0036137ac0001a043bc400160800713006ae080202138200030021ac0004003e040000e080017f41b4e480280240b4005a3185a00002131e240016080096b093150802a04ef9c001e0400200012080cb59000714803c3a863c003e086b25d0001d8806008041f9009c688450080013303d288805a0861513000074800a9442e0003c0897ff1000018801a0ed1fc001c28f38c0072,
  0x24d210000a0804a81000a5c802a100004766ded8800208071db01646c8048081abcd0005548046080279d027648817008048e503057880e40800241a425e080663f4d84000a080005908004a902e98100060800581007584800e138488002a082556b00028c80540800137010e5c800a2c5548002408120df00090080263b459c001c088ad8500003c800e0944e000a84c6630002808005990d4340800c4c3db800900801cb7001e488090137f880128082d733000128805423a6d0049c08060370274388044041c30009a080010f025eb480d208001990c3af8801e03399c00180800dff0c450c802a34fa5800e00d89f8001c08042910038a080200800313009b20803a096021700000c805c080c29f00049480220801a690058b0805608013370526e48046080159106fdc8806c0800089080015b05d121001a080071336f6c4802232d438000608001850609548002080027706123880280801147004f38802a1d39c40044,
  0x93d8c900001880180827dff000b88800602f7e4004e08000b5080035506528100120809c010005dc800e20a3400064080080505a5e880d87459c8003e1661e400e208007553add18806e53c32400ba01b4d8022608010e7001f14807204e28800660800c7300378c803c041ba4006807685c006c040414008201c7b8010a08300c022c08125c9000144815e08034e10046d0808a67eb2c002e08008f982158080420803607000594800e0804e85007d2080820834ac900009c803e10f5e0004662567400aa2d5c80008403eb880096080032905383c8150019e34000c0802da102addc8054022c1c002808b46fd000024810408002a50f8d8c80400ed93c00660801a2304bca8800c9fdfb00020082a5bd0007f0804c0ac1e8003c080006b080049d021a21000c0800c9503fbe8807876ba6800e40287d001d00a0f100258101ec00018,
  0xe7138007408022a300c07080040802beb002988806608001a3b30d6c809004992c01760800139080031d03d0f1027c11eb38008208195bb0003b48014080025f00b4c4803a898b48000608216b300014480025db1c80016136d0400320800059111428803408774f10000908054080328d0006d880240803b3900588080da37df2c00c608014592768c081440636b8018608007b50daddc802e080006d1eb4f08044084b2a1000148802e0a6a45100000c803002874c0048080455500f32480680800c2509eadc80340a57bc0026080d247000178831203b854009a9206a0002a3ac97400960d0b60012e8212dc00c02e0cc4000a080094d07e7b0804eb2962c00080800fa7165fbc802808017f3004d948062038b900004080010f09eb088042048024002425fee4003001ba5c000208012af00201881d4317530015059ed30000a080059f01e3548042,
  0x8087b300771c802c07130c00183b768c000633a19000ae07d57c00120801d75001c70803a02edf4000e0805f990005c0804e080a98700035c801222a500000a0800f59079f8c8054080179b00249c8030277194000e031b380054040d600060115520003c0802b55017d0882c206282c02de08046b102acf8828e045e6c005208001eb07339880120800de501c1dc802a809c10000c08010b11afb388014080c091000170801e5003b4000608050b7000518806608000c7014c6c8028be2a4400020801c27059bd8803a086e0f300012c80720802fcf0611d0801202ba6400740894c0900001c800a0800ae7075c30807808025cd018ea0810a1319e4005e0815155000150800c0805a29003f48801e0802285001be4803e0809221005740801608030ef02ebcc804a43c700026419e99800fa08018eb0013ec809808008cb15910c808e13b91800380c2c680058,
  0x86425b000058802808341050001988042080028d09fdd4800e08019a90f9c38802406b0f000962e5b5c001e0805189003f6883c02493c801a408005d1007a60801208005db901dcc80160ebbf0000608068170011948002080061fa2514080100800115080020906f961002a0e1b7c00fc0ef6f400de0800b1500f9a88054080d217000b70800208024d70015048012080102b0012f88022d683cc0012083f8870001e0800c0d92480044067ac0007c1d6538000e1f9ebc006615f0e0008a08391c300010c802a0802e03021e0881127f266c004e0800641a6e6d8813e199d9400f2775fe80262080bb910011348150080013301158c827013481400261ad448002a33d084003a02d780000827ecb0000c01fbf8004610334400f808019330a9c9c800a0800409005418803208219f100074c800617d7b8008a08c41b300001c80480809c97003acc8028,
  0x33858005c86f51000940222a800d4081bbef0000a0802a080dea100014c804808f73b7000034807e080013300eb0080523a683c007408045410014bc8004057dbc010403c9f401c83fe624019e020b18024c1afe0000040910d8b000018800601a2d40036080075517568080120800b6f004b6c80060644d000f20800b1502eedc811a5dbfc800c0080eeab000ec88006046384005a080008902e5b880400381d8001e043e24004202eab800180750180006080602f00b70c8026b7ba5000040804f09001b488002358e4c000a021870006c08043f10038e8804408002096b57b081f258ef4c01300aa9ac00144877b4014201c4400030080051b0800551005e21014a08051c100107480922b6af8002e18e16c003636de600096029fc400721ade1001348b1e8800120ec1d4001e,
  0x8072f5000d888138076ef8006608024f5039d34827c080d4930033d48168885c4c002e040188001201a2bc003032b02c0048080481d005a2480300800c310081248008080059f021404800a080092f091860806608157c10029f4800c0800e1d0163a4802a298908002c1ba550002a1cbd940084361a54012a0811507002760814002ba200142082f8f900051c81100895cc009c160634002208005cbadf940800808003350ddb70801c080922f0019c880180800bb7001b7880120803c6b00d68c8012104a00005a080016f01abbc80545a5214010ea8712800d80abe28001408002ef03e5d0805a0801c7301d68c804e0fe320000a08ad14900005480e008000e30319f48390080bb4f000734800a08c7631000048801e8e7b5c003c08058ab001974801840baa4002030391400e808003d7052dac80088fe6ac000a06fcc000540b52780018,
  0x80004315d0388008080052900b78880960800af100163c820a1552e800120246740088080045578cd74801e17d408001a5d9ecc000c08043390041d48016080021dcb9d90804204aed4002608063d900052080103bec80000e088459f00001c8034024a2c00720800f59116478803001ae38015008025bd0f0a688084188490006c080015b1ee298800e048adc00760f96f00044415dc800a22abe1c00ca08008db00711084fecbb34400fc0803b21004dc48014b15d44004e08001a5010108801208045e30009d480360768f80028080018d04b04880264a0024001e06c2f0005401a4e800240801ef700514080840814093000148803a08155dd0001a4803c2fb1c40036036120003c0800241044a1880321507c400540807ead010904809642427000180804a81009b8080a00800653007ec080da4da10c0112022fc80068,
  0x2f011800902256d8002408074a700de60809028fec0001a310bf4002e08025d90008108024080a80b005d48801408001070341c0800408031030056888092701cb400164984f80012080de29002f1c80188f29140060099bc400cc080135704d1b480e6cdbfb000940800e090e0748803203c28c034806eb9402e20801e6d00541080360cbc2400100802fb303eae4801809a30b100000c800e05ea98014e0800d1301cc44802a15c378004a08032b3007834801803fb54002e08001750a31e88036051ffc001e08001d3046e0080120801cb50281f4801e6e29e00008d05490007e5e529c001e2224a8013c449760003c08021d7073758801e0b052c0072d18ae80024080004f08002411ba80100f001b120003608003fb01940480680e5234009a08002f936e31080260800a3100204483220815aeb00036082a808002330077508094,
  0x87facf0000e4807a080099b003c2883f6080a8e50029fc81b6081e84b000b00801c33d7b8003e0c3bad500000480163301e0001e31c5240072299700002c8bde28001e080021d00d5a4802808001b708001eb01fdad00780dc674001419444400160808d91004ab88024081f51f000c308036024c9c0012080016700de008042113094000e080064108006fb002fe100580800b9b03525080302e4670005401d56800380800dfd001bb8804c08000ef0d5060807e08037f705553c806c08000a322316481144283c40018080a74d00018c80140809e3b003eb4808e08018c10013b0802a10aa9c00a808006df00819c801408003cb540c04800a080085f003750808004d75000ea0814d0b001394809c04db2400166e593800cc3cdc8000260801d41000efc802e277e48002aac9dc401222236c001f850345001980800a210018a0807e39691401920801a69014f00801c,
  0x214a4008a0850a6b0003488252019f5c01ca046030004e21616400460800b8d1054c8810e0803d7b002c4c800e02ad9000060808af500044c819e197ae8000408000471dbec080500806415005a20802201a46c00064b1f50003c0fe38800fe24e554004c0800829001cbc80921b84e0007c08001df009108806001bb88002c083664f000310804602f25c001e10072800ce37579c0078195134003608005d1102730825c05293801380aa62800ba0800c0b00468c80182729f4008008dfd8f00005c807606aab800022f5264000604bbf8000c08067ab00073080300800b7b126d1080964903c4004609238e30000188086073c3400d0081413d0007448050080560b003ee480220b1fd8004a23d2cc01380802ea3015fa4806c1aa364001608078830012c08078220bf0001e080028d70a1fc80e4,
  0x80526000d408040df0588b883c4080563300c45080180800119051600800e5be7fc006c10fcac000a115968000e0812ec900028c8022080035981a638803802c5e800d001e37800e41edd4001c208142db00047480de0803df302d4808060080092300c540800c0800089080030102b54900143bfd80004e0876fd500007c800605baa800420800b2999f6c4802ac8030000100846bdf0002a0802c03c878002808002cf0055f880ba080100f0a424480503004540066099908003608003fb004364818c08003f5a3c6f48282080320900899081ba13c344002c2d40ac001e0538e8003404ae20000c08023d5000a38807a6e85ec00b272d65001340d4c380004084ad55000180803808009fd004f1080120d84fc002a08673010000c8805e0800fbb18a3a480243cbf7c00300e3c94001a0800815042b00804c507a0801380cae78001e,
  0x80028d0311a08366080438b000e4c811a41c2200044139138000c08082f900838080f60873e8500010c80f005ff44012c0800883005e0c80820800043044058802a0803e0905eb3c80f2080089f004ca080a0080028300c360806008003b319422080060834fc90001d48018080944b0020f4800202e3600034b359f8002008129d30001888054cd289000ac080005908001a54b9949002c0e2520001c081e34f001188805c0807e6b0011f08022080621d00332482fa08009e3024f18811c238b8000d00804ce10007e0803008013f3215e808068543c700036080189b001db480720800a7f0195e080100800af10039c080e0080903100038080427678cc00700800a1f01296c817008007eb00e834802a08002b3005ac8807010aa480186080366d01212c80620e3f08001c0f7b00002a65967c004a08007b5009fb8801834788800845fb5e0006c0801afb009878808e0863e4b00003c809e08011810120b08028,
  0x809409005f44804c167604006c04ca1c00ec080bc41000b4480ea02bd3800100800e350539e8800601ff44002644a350012c0800bdd60b5488142037b6c003225aa10002e257664000808030fb07447c83ea080032b163870814a26bc7c002a0818805000ea880341911000012071a24000c0caac4006e08897050000588040025ba800021ac8f4001c05f994007e080004708eb3080440381e800061fa71c00340c4374003c08021b3000dd4803e0943c0006408001c953ca48838a080021d00a9a4801a080066508d7d080f602e9b400e801e7ec013e03a27802000a7b419000008800a1482fc002629f428002208005b342fef480500802b69001afc8078080821500fe548012081c139001460801008000b501de80800208003c73b801c80a808096d300326c801008001c90a7b748054083743f000174803602c568006c,
  0x81470500126080b404153800560a178c01d208793f7000198810408043ed003ee080be08015d700b6dc801210a6400096027954005c0299fc00280800b23003f248030054f0c000c081529500336c811c08107fb0002a480701d48f401380a677c0002081fedf0007188100085584900016881220283fc005a4d76500034056fe800062ace940050080244d05998c800c0800907026ffc80ead8a85001aa1b529c02ca15db980028080028d024ca8800608026ad00344480268f35000034080783d000d98805c028220001c080006108000a32893f9001808007d30686b8806c0248a00056051c04001004b624007808007790039548074038a2c000a13c608007abc704400a654c1c80024080134f1476608054368568002408016c3016c50802405728800180868809000108801e0800b5107cfbc801e08035e7035280800e,
  0x1f96ec01740801843031464801a085b80d0000a08018378f1000282d2fa0000602aabc0026080028367bde880460800773252e7c80980800be117b36c815608016f700a52080e2080024b633624800602277000143de358004603105c000e08080ff00ec80807208002dd02c494817209ae18008c0fdfa0015008033830020008006081e6c01daa0bbc00022c0093c00b6080a723000710810008002590b3f10801e08001a3085494804a080045d023cc080180808ad70003b0802257bcf4000c0d26b4001a0800b51108b00805801d8500018,
]

theorem S0 : RSFrame.seg 52999623000000 52999623997762 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400414410114114504154150555550545454555555514155554155555555555554515554105555145555515551155555515555555515155515155415554554554155145155555554555555555555555154515555554555555555515155555155555555555155555555555555515555555145555555555555555555555555555555555555555555555554555555555555554555155555155155555555555155555555555555555555555555555555555555555554555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555545555555555555555515555515555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999622991808 0x0 D0 8117 = true := by decide +kernel

theorem F : RSFrame.finOK 52999623000000 52999624000000 52999623997762 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400414410114114504154150555550545454555555514155554155555555555554515554105555145555515551155555515555555515155515155415554554554155145155555554555555555555555154515555554555555555515155555155555555555155555555555555515555555145555555555555555555555555555555555555555555555554555555555555554555155555155155555555555155555555555555555555555555555555555555555554555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555545555555555555555515555515555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999623 * 1000000 ≤ n → n < 52999624 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999623000000 52999622991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999623 <= b) (hhi : b < 52999624) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999623 52999624 RSData.cov b hb hlo hhi
