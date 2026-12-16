-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065125
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:40.910538+00:00
-- url     : https://prove2.me/submissions/4adfa9fb-fccf-48a6-bda3-41280098df5e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065125. Every even n in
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
  0xb6947800360803f65000cfc80060c03000026080386f0130fc800a077220000c080004719084880445b2e0000460803f0d004b5480023ccc10003a08062d5000e34803c827f340006118728006208009f742b54c802804b89400060c148800380813eef0005d8801008021b30cb86880360804bbb01758c80180685a4022a080049d0e99788406086ee430000fc8278137204001008000890aa49c8008262c840006080470f0241a080360cb942d00000480160800565d064e8805a0828fb7000654803208000a708005cf0228d1000a0acb84003c5413d40048080103f06eb5c8038080110500dc34804606e2c800aa68ffe4008203cd80002c5f5748001608010f12823e480561037900058080078b00e82080060801a3f0bd14480380804efb000b548004097c49100000c8060a459d4000204cc18001e24418c000608aaf4d0000b0803c5184881610,
  0x800185023ac8802a2ef264003008001b101507c8022080043f0160e08030080074b02d0c080780800287018810801e05943c0030080592102db7c8072080a26b001a10801a080033d017cb480dc0aed4400660bcfb800020854a4b00005c81840344ac0002032ff8003a45747c01860802beb00676884d008b0b930000b8806c08008e9015d90805208007571d52e48024080c1cd00012c80081a6894001e0805ca7000dd8808e1b894c00262d5c90000404a68800260f0974001c08011630f9edc80aa47a2f0002a63d6fc00400801acf1d2014803c05e5b40056569528003a1f0b54000e0807e610006288076200000d13e3cc803e202b200034037ab800321a90fc045601afd804681128980096080020b0c8b24802e064710002467a44800380a4588002804bca8001e183a4400360517e00114,
  0x803455000468800808009c702b688803c0800d0300d25080ae4832fc00ba08007790023008072080ed650002a483c0288cbc03600800df303badc802a046a78000c0805c7d0030508088080010d080014b0128a10096080a7d7002b2c8018080094300491480302acf9c003e021f68002801e31800600800dcd0015a880360a0524002a08013ff1745e8805a0801a7b000aa48108091bcfd00002480b608000177b36f8801c281d300056080e6810005a48010080059f1f64f4800e0800925003a888054632f200040034560008a08001a500bbbc806608004ff20f40080f008066290206a0802a08018430037bc80300730a40038080062b0156ec800a2dfc18012205805405880842d8b0000f480400835b69000804803e08001eb01722880540800cc700db50801c080167500208881e8093752b000028800c0800281015f50804208008710120ec804008047fb008ea4800608024290cd740806633fe64003608012af1d38388038,
  0x80fd190001088002080833500040c80540813f0d00119c81a8080285106a38c82ba275d58008e0ee4f40024080e91500638481b81a4184005e082a99b0001f8800c08233a1000720800e08020fb017a44801601c27800140bdd30002a080064d5cf4dc80e408008f500571c80c00844ad10002d4805a0840e8500026080160801b6b00f6248014080043f2b420c805e08005b30117908018085c79b000060800242cae4000404593c003c03ceac002a15529800620800373734bf482760806efb00821881c8080082700551880120800a1303218c8328080063d003624802a080035503f540805a1b7ecc017a0800305007e18801204bd44002008004d50076ac800a080031323d2a0801e04d10c002a08017f5037fb0800601a37c00420800a1f28080080680cf77000048fd9d8003c0801fe70091b080502d7f70003c080153d005278803419341000120800cc7008394800c0800e2706d284804e,
  0x3531d0001829fd2000a09b5c200038080019908001c10654510046080024127540c8062795a60005a08068690003f480540b90fb500000480340687e40014088475d0000ac807e19bd88004808008a500305882d00812ef50001a881840806a9101284080ea051f2400060800101018420806e080fd40234065c2c001202f948008804b9a800360d3aac000c0802807043a4c801a0800af1399590805819db80005a047d0c002a03dab800a4080135d000dd08024080006b080037308702900280806f3d000ac8808c02b480001c63b328002c0a5e50001c08010af0144d88030081b1cd000138803c08181f7000360804a060e2c0168080063d003cbc817e0328800056368fe4004e08285c1000068800a0804eb300dc5c808c0a5a4c004608044ad001c8081382665b000cc1fdfb8002c04252000780801e17045b3080224239b4005a,
  0x609f7c05d055541c00be08004c10c6018800c09fd5000562509040046080113936dc3881403e4e78006c08004ff056ce0804008001e704bf6080200801697001ee0801e035254008808227dd0008ac803608006fd00c588802608247d30001b480124693a8001e15cbec000ab67588000e0306940010080100300af8c80300800ad9007d4c8132081a8a3000678800608013d900201c800e080055102708080be76f92c00780801a2315d1f4804e08006a1160f688024080011b0800241047731000c08006f1db87d8806e08016f900355c810c31e654059a08044bf000630801a2b263400dc091c5c000208125b9004600802a080311901d864805ac4d8d800122facec00400460740006317748003cc63bd00018080a3c7004f2080723f46bc000e080179501a920801c08020ef0013388104080102b09cd6080460803d970029f480b616a30800660e22440006,
  0x5de0c00060260c0000a133d64008a0f3eb8000c100003d08000ad07530100682566f0000608015f7025684806408064a3003a5c80d420763400a632e578015ea1dcec002e080303b006390801e7b6e7c003801da740018085d3c0060080025f02605c80368384d80004040a4001800aa040017011a3a001f2082122f0001848028080c979000aa4801e080044300a83080062831dc00180804bdd003c8480363480d800442e52c0007c080097100a60880120803ae10004d4805a08020fb003c90810e0817cb7000d7480d808067810046a4827008030550014ac80380cda54000cbd022c0030084d55700005c800602b4b00096081a123000ee480040800ce5001e54801408004cf0224ec80400827d2d00045c80840801fb50012cc8032024f98002e2d88a4011609fb800010080002908000f107f7a1006002a12000cc052de80032,
  0x804be901ea64800a0800e8f01b738800c080006106e1c080500563e0001c08007f70093a8801808b82f5000018808008015c1000cb880ca9ef34c00bc1de22c02f4230d2c01c60801517007908806c08002416fac20804a0800071080036d03400d000432235c003e083439f0008988004080de59001ec0803c0ac30800184554d80054094590017c081040b0029d880a81afab80016269c34005c080862100069482fe080276d000708800c08060cd028c50803c0800dd500d57880481ebc880008084337900003880069f4eec0040080a3a5005cdc809e48ed10000a080016f55d4e480503af5d40046080115f145b908002080637d000f94812410b78c058a08ad4ef000070801c03d5180036080909b0051e480086e1934006659da10000a08055a90004d4803c08000532fe4048050044a2c00fa0a2090003608623b7000024805c0534940046468de0004a,
  0x152b8000680678700016090eac0014080578901af54800c08e6fa100001c808808001b10089ac80142b2d0400601efdf4004c02529c001408b66400a21fe728005808003d71e8e08818008004cf3207d8815c081503d0002a081dc08005cf060cf882ac0800355085810810e138e9c0094080025f137cac807808000c103f1ec80a4081b9a700016c8058038cf4000208001c9144ee08004080510b01f2a88078197e08005c090730b0000508016943e540042080010701b9c0802a080d19900210c8020b94d34006608020690c3a608006084922f00035c80180d71d4004618e448002c0334c000280437d000f0080055702f7f084940802b3303a5988144080702700052081d458e09800602aeee8000c080023b3c69a080c02a7ae0000a01fa940026080215906ec8080045409780024113370003c05ed580014080c2a700091080d2,
  0x80085d010bdc803401a4cc0006034ff80026642a0c004608002a5080043f0057c100ba19f16406b613c16001209813e0008a48cf2c005e3cf6f00042180d14001e1292d0002408058c1000318803002cc280014080015b0425c0806a082551900009c802a16519800144488b000407b8490003694a5ec000e01ae180034024a8000da45da0c002a0802e79095f78800608029bf0781048070080146f0ee26c809204f3d8001608035bd00ec7c80180448bc004208002e701abf8804aaa911c00d671c6e8010408012b30016c080880800c9d005430806c080095518b8c88020061ca800103d53d800fe0800061080015b1dd20d005e1014c00200080060d042f4084ea0800c410032c4800e08005f3002e70803a3f70140030086582b00015c80142006240024089c14001e5571d0001c080083f002cb8800c,
  0x25c898009a01c8e4010a0803bf500efe0801658256400862b56c802920e85fc0362080013d0697c0803608028bb03af64803c021f7c000a080017b1e2ec8801e8ec89c01ce08a565300003080780800029080027705f101002601bac4001008007d321be2c806e2b9b88001e9494bc001e083d8ef00004080040805c2f000b588020080004f0dc918806008008c3001b0880480805b2b0036e8800608003cb081f04800c08009492357e4801c84dfd4005a0801db3008568800e08011c50029fc801208208c7000118800c733cc00016466df400540800a5717d60c8428228ee403ea0800c6102270880040800f4f0023408036095203b00000c801210c2f0002602ff2400160801b6b004a8880480e722800ec44b0f000640800125029d78801e080008908001df01fb9d002c08026c9000afc801010d55c000c71b68c000808004eb3a7d64802e086f043000150801a080015d080034700c3150048,
  0x80013d54a84880b0080024b4b0cb8822c2f322003f208002930800551013095002208006d300f1f8802a07dba4002608007c9772fd880180f87880012028564005a0805c47007210805a0800647002b848018080074b02f1ec808208005b3080062f0067c901d0023c68000a43cbfc004802ca2400142be9a400ae08a17050000208004081143d00010880680a0af4d0000088006235b74000a080f8590005e88084416d60002a09b364002abdfc48001809b286d0000188336259a7c0086080125f005cf0800605b70c005a080082903c410804673d034060e08043070007a8802a08005993de9a4800a5f73c000020bc3e4002801fa64003cd74f6c001204c050004e0800d810046148032089710003c08013eb000b68802a0802cff0048a4801c080018d591a8c800e32e63000304992500012204004007805909c00640312540026,
  0x5094c00bc0802a9d00055481440800d3f04da4c81060801a4d000eb880320671e40096081723d000c8880b20803707017424802040bf7c006a080071300555080e4152da8003e080283f038f54804e080ae130025f08130094b900188d7f4400064a74ac801c8dadf18007808074ab00afc88054080074f494a90802c045c2800820800f433bde1c802a0800b23093120802001af600060080137b0186208340080310900a32081580846b000540807c07000298806a01ed44000e08003b9004c88802a0806bef004dbc8030083d5fb00007480361ad208003c083260b0001c0806003a180004808064f90043d08046080010fa2f0e480686217b400304c4bfc002408009e300296c802a085ec0d0000288030a739f8000408003f50b2290804208122530003b4802008000b30497b4807035388c005c08039410076c4800693adc800945f2e60003c08008e103e4d88108,
  0xcca5c000ec11680002e024cb400060800c110025f8806c080004f0984c0802408004810050b88018080319f07afb88032c541fc0222745760002408019990ac91880be0aad0c023c0813e37000ac4801ea1c67800280805ffb0134b881aa080667300105c80187dc58c001208303a30000f0803c8e7718000c085973d000060801a080124702a494818c080c07d00040c802e08015110070f8803210c2dc00de03e6d8002e92d30c002ac60408001e21f0fc00a80805597013794803814f48c002808001914d99ac826615e630015628981c00a20876e8900002080522ebf24003c08042f10012b4811408000b301c23c8020080069d00258481600a2820500000c8072080e02d000d38801a0b795d1000004806c8e1564002e08000a70800101023c1100186e7f6000f0080058f054000800cb020680008080037700a768800a080062b0065dc811460c42c00fc,
  0x8021af0037b08024080064d5a7278805a08be2d30000248018080121f0019d482661dbf580372089217300001c8046080013900d158809e5b129400100800199009f0c803808008db0034dc8046aebf10001a0826369000eec800a1cf458000c080016100ff908350601030000c086c2d1000098800a080336b0374f480120800bb7087b4080300800239007920800e0801253005aec80164f4e3800b0080158f12e64880160800a7501455c802408007bb004e6c802008069c101cd2c801e047ab8002808003b90d4e6880c00248b802880800511003f48822a9bc09c00720800209012d708022080122b01eaa4804401a9b4002802268c004e3ed768000e0f089c0390080e7050004848072374f78002e02289c000e0811ca70005e0805408019510010a88006023f2c009c08fddcf00002c80040800b2900603c806608023f302e0e08090d5ff0000140801d4b0e2438807c3fe4600222,
  0x10001a5049980808605b0dc001c0809e810009cc805a08015490b72b880920d37240036088d00b000128822203fe2400f00bd13ed00000481c20c08300180080bf39002c50800ccf42380018c4c11800d8107ba80040080056500c498800632e26c00543d0434000208000bf081e20802208017f300b97c803808046c902a79c800a020aa8009605033401020800c7302cb68800c2082300018089230500006080300800949244380804e080079fc555e4811a0e8110016a0800175010ab480f0080507700147481b40920f400fc64dde4019a080044f01f80880520801f99000894801a0f6130000c08003f505a0e8801cc45cc0005408013c3235128801a08095b900024480b80d93d4006208046e500085080120805fcf001504801e295630001c08005a723c568803805b178004c080204d000e1080b4a0a89800080569d800460800ffb01cf2c801e,
  0x800617003d5c8026116980000a25f38c005a2b879800f2080279502d6d4838408002f90d68c480de08001c906025082c4080083301fe88800c0bd050004689f394005408009a98637b4801e0801b6500270080203a71400040638ac0002473cc38004801bf18000803fea800040802e330639f0801a080003b05bc0c809a080922100475880b0085efa30002088034148260004e080002f5a0fb4801e0805bfd0063d8801e08051b9014244800808030ef006c7c80be08000430c0d8080c008007c3b36a0081406f3880023e6c54cc001e295cf8000e0810d3f000124800c021994005404d63c001e5f33f0004209ecd570000148040080658f01cf8c801205cec8005a720dec00486eab64001a08019a3001bd080eec63ef40222082a4d9000210804a4e7bbc009a02fbf80132d4a12c001a6fe21000240801337014ca88064,
  0x80024b0800829008d1900260a32d400841ceecc001c056604000c08001b74aaaec801e0800ec307ea688002081606900050c80420802a1300a4f0802a025f94000a0809043004f38802c5ad8b0000608002c53e560c800a080028d0800313021391010e080169f0099fc8032228df0009408003df0a4a78802a0800db7012d2c800e5cd7e800040801d690653d080020823575000ba480460849a650003c08008097b10002a43504401200803eb9044dbc802e080305504e3c080c6079f8c01860a0b480276065a6c03c202cf78001008890c30000788020b1aee800061c25ec003c2fbe14000a0471c000200800043034d00801e3240c4004e632fc80048084a90b00011880d620985c00180a04f4002a08000293e2d58801208035ef00c8f4800c0426e40080084700b0000f480066d912000e20275c400320800359024a18801208028070018048004,
  0x33cc0000808003a91c07b0802a028474001232b958001005aa980014037810007e08075b90002e480ac36543c017c1cc69402c8556b3c00ce4d94c8000a08105cd0008ac820005f0a4004204de60005e085eb40008080131908578c8004093237d00000c800e08136c9003f108048080346301126080400800095030ba080061340ac005c0828dd5000674801208036bb00066880940800a99001ad080b00620300210168770006c0809e5100a8e8810e17f5fc0012c51068000408014bd072ff0803008011a1021cf0800c0801229001ae8801e083252b000144801e0891a830000c0807e2ed3f40060081443500219c806008002dd00d05c8162080157d000d8081b2080569b0031f482d4643efc002a08072710002a080060577ec0104a234c4006c573934008864101c0008080095f01126c806c45d01c003c067bc40046,
  0x1dac8004621ba3c000c0816411000474800e0800e713ed308805e08039af00078c803e3000005838d50805a080664700035c80e80807e4300069c80200bd8ee1000004802208007d30f4848800c63d8f00096b5fe3c001808089b3006c248050080127900149c8096694dd8002e091f8c010e08016090071708336044cf400f20800b23001a008040c14e80008c08039a1015a4881540804a87005f4082c6171064001806b5cc0010084dcd50000e4800c08001fd0ad034804a0dd7f8001c1800013264f00803808c1e890000708060080007f0466f08064191e98000e080d1c3000214803608b180000c03dd1800240801139001ae0803408267530005e880d208005a703d224801a04d92001f0734a000270080107948ebe080688926300016030324034208003290c0d20813802d2d00008540da00010080005908002a1096901002494dfb8000e1985bc002e,
  0x7bcde4001208002c51feeb080c60801a870bbf0480340a37dc004e08003cb06f2a0808c16151800ea4b475c02da75d20000d837cfb0001e080093503981c8006080d6310001c88024046140015608916e70000cc8002367ff0000a0801003016ca480380807f5b00d084804608004a90b400080c0049c8000622b0a5c0228080202700584c8120100002551712480662f4e20002801ba500050080018d2da510804c0803853000a98801859a4f8001408b9b03000080803098ba20000a0817ab900021c800e080045d0054d08082107d6c016e08078a10004b0811a1ee37c01220cfed8008e0802629000774804e0800a97013f20800808000fb0e91b08004181e480014234f20006c0cb018006a0804de1003a14801e0800e6b3da598803c05a24005b4c0f0c8003c086260000609b8e40118084d621000084800808d38d700001c8006,
  0x1cfdc00ac080055d6a46dc805601e82000ac157668003e01ba64001e08020650bf830803a08071c90009e48008080022d08002e704d13500b4080092500ae4c821c8a6c04038808bca37000054806c02c9dc000245ba800040080015d0a7a00806e08005fb005324800a92ba700006080005993b1b4807409536c0046808950008c1c49680270030b9800184bdd48003408000130d2f00800808001b102119080361f073c0010081ac9900015c8042023ee0001808003d700f9f0807807a7c00014b21d380046c7917c01ec0801e4f009114813808032cb008ae482b2368ca0002408002b30315788090080002908002a512190900a80801efd052d28803e85a44c002a080132706e338801e08142bb000e8480240823f1b000a3c80220818a7b001bf0801e080074f00ec9481fa080033701fae08168080199300b63080aecef27c000a080309500afe0800e01d4040018,
  0xadb7c8004e064d6c006008079670032e48018048704007e08fe39f0000108028080008b03f12080381ab4f0038a09cfa4000a08000ef0263b8804e0800233020c3480245dde0c001e0806c0500730880129907bc00a20804d590006c08044039e9802100809917003e088016080037707d36480a2087e28005408000c70237008038080003b0ac75080c40800167555348800203f98c001e080055708008e9002b79000a0800d03005ed480440806781005654802a1237b80058b4b1a8001e08014b701d0c4802c0801acf005fe4818414d1d40042171cd8006603dfa4001e081600005a1c497c013e08037f30272d0806608009c73ff8f4810e0811e870003488084665460006008010bb009ea0806e0802c930252648060089f53900001c803a0813dcf001410805008000890704b0804c0809f610001c8821c0371a000b008010e70845c080360b94bc000645e6480012,
  0x227d00072031404003c0cc69c006c08010af42291c81d6080025902e450803008009590573108312080703300e1a48004080236b00093c80a40a0fac007026c61c001201f398001408dd17f000010800a08121d50001bc80d8675e7c00140455fc017408048cd00062c82d0bdd9cc001c126bf4000c0800239948edc8090244d9400180800829004b0c80aa25edb8001606cf84008a08021c1087af8808c8f34d0002a019d0c001644f370002a55d06400180c25a400060800ad900324080d2080013d08005cb00da1d0042080051b0f34f8804a081b4af00011c801c08988a30000e4841003440c0034081a82b000264803801a644000408011f504d1e4803029b734004e080080f02eb30801808005d108007270047a1004a66f914002413d3bc01966097f80270114078003c4dbbc0005032b2a000540800b9953a8988060,
  0x8029a10a3dfc80400802a8b00569480241d07b400560830d510003e8803402c6d002940800641009f78816a03f85c01f85a23ec0066087de9900002882b205797c004e080a6d5000428800a08b7f59000024800e08073c9005918806a01b30c000208016e5000eb0808a80795c00060800d8d001b10802206a0d4002a6e70a80036034b9c001e070470002408051e3001338805c1606d0001c0803275000618802a9a475401286ca414013c09a67401ca080222500893882c20481bc02ca0804bdd000f30801a08002395ef2148034395814003cca128c002014d244003008df04001e02f620002206e3f4001a08027c501a158802a0ab8840024080271700f91c811808009eb0fbb5c8054982fa4003e04c3e8003c6199c0000637a99c001e080e48f0001188004bbd85000ce0805aa300060480b2,
  0x8098f9003db8802818fdf8007a74da54001208071e1000550806c12d98801780816f2d00037882c4080005918c4208074a75018006a0c71940126a1467801e0080071f00742882a07b6b2800200804be901ff48801e1dd214000a528768000819da9800340804b430003308008143c000064080007f080008b06e3e9000839cdb8000603634c009ccc4ad4000a053430001408000ef6ddeb880180800f430429e8809008b11c70000888282a11e54028e0807115000d5880ba0f88cc005a58d270002208109f700081c80f613e2a0001e08001c900cbac80029181a00028080026b1c8a50803208a57b500009481fc08006a30d06ec806c0e0acc001809f8ac00e44e5b7400b4021174001e080007103a98080204ff640001e0804b6d02cc8c802408300f500004c805e08000e5080025700f901000c0811fd10001f8801408003c7415340805a,
  0x242b0000a0805cbf00c03c80c292a308001e633784003a08055a9005a78800e0833b0b0000a480464577a00006080085d003c3c802c0e22f4005a0844a8006c1b5410000c1d9ac8003cb05960003613948c01600379ec01eca6740c01a016ab1c001808156d700241c803406ebec001208040f903666080324caaac00e81ed71c00860801bef0057208096972b3c001608002d780b8a8802c08005a716b05080a008066d10189f081aa08001cd41ea4c808c0800035047e6480049b268c0014080149f0048ec80120810e71000290804c392ce8002407e4b0010e053b14008c05d82401de086e7b3000060810406a048008e080011502793c81580ac8d4000a08003970136f88024082c00f0005708074080352d009e98803a08038cf01b1a480b001c9b4007808028f7067fe480600801c73000e7480160806c2b0006a88080,
  0x334a400e008089fb0057d4800602ea500090049e10001c0806d2b01d448801229c154004208001bb916170800608004931461e480182413a400242890ec008aac5d0800182654e8008408000a306e220801208003d70a965c80260800d1f369a70800a08067e500963c804a08042b50010888022096d07b00000c805c0800cfb001d748034080413f00ab3c802a0804a6b0009f0802401f9c80002104f44006a257eb0001a65ccec00dc2bef24000e0800779426358803c083050007e4cd39c00b8080b6a5000234802408b1479000054801e0cff00004204b74400a20ae40802ae5fd0640052080018d1c3158802c090160006a0abf5400021026f800f00660e80064081962b00036082580800db709165083ea1c6314001a095bfdb000028800a080010f1f24bc80265dd8c8001607fcec000ea114000018,
  0x81b347000438801e08085d3000a14801e080f84700069080020673fc006008003d769d8ac802e0802fa5016290802606224c001c080004f08000df07182d003608cb2000320803c6b00310c806a62fd18013e0aec24001e08001e700a4d0802a080152b01665c800e080e6f300020082ec0800e090012a8802408049690016e08024080017b012bb8807e08040f70004748096080135d127230846e4dcf1c00260800c5f0018e8800c0918fbd00001080400801c270021908002080ce15001b9480a20800d3f35ed18812c080156b04d1d0800a03441c001e080010d174fc0803e53e00c0018020c0c002408004b1007de4804601e84000180800e8f02895080e010b410002a0800751cc11ec805e084a5e10000c081e2081f421000b5480ee080048b01a0a080240800f0b00355880600805a17000528802c0828def0002c080600def8000184ca11006120805a0100032c802e8caf9000268e6b64008e08014bd0058388036,
  0xbcf40010a83b51c0264080065b1a6f54800608002bd00eac8808208001f368c604802a08003c71fba80800c0c4578001208441df00003c805c0fd21c004c080434f0019748038252eec02ac0806e1500373480cc08046c701708c802e08008f500199880361d67cc006202d3e8001c0800aed0160b080720800565010c14800c07c9a40024080017500af14800c080974900a67480020802c35009110801c0893883000018804208240ad000144814a08c760005a080486b035004801e3a19100006081ba1900008480240809167006b1c800e06b5c0000a08008211b2f348006080025709e8e0809e0800593004fdc80c008035dd00085c805818404400b60800259120b38803a2cc2a4008c08002c500a4e48702021208005a08126a7001b7c806c5d604c000a080085100a84880cc0800259009000800e8abb4c000c1cca8c005208002ab1183f880665eda54006c0d1ab4004e,
  0x81205b0038fc836608001cd00ad3880480802b4f030638803499f270005ab1e3dc00440815835000974807c06f18c0032038b880094259cb000246fe448002a0fd41c00540803c890005ac8078080188f01f6d4819e08026690309008066296d3c003e0844905000088808208003550800377008245003c0800d3d033c24800208009c70107c88006080e02d00049c8036080127100b8c0809cc15b38009408000e9549420802a352884005c08057d3003d9481020805b67002e90809008013bb0025f0806c23c7f800820846e2f000234813e0801a9304d418823c1516a001500988c0033ac2409c001a08003294418088004047f70001208012cd00cd74800221ecc8002e254c340044080280d00e284802e4fde9800540800cc703a500801408061ff002f38802e087631b00005482d806335c009c081acad0001e4800a18e880003208002e314cbdc8004080abd300bb74802a,
  0x940840036080b4dd00025083ba1358d4000440e294001e081d7ad000108802408031db01029080020809f91000424803a087093f0001c8800207c9ac008a044c8000727244d400341ec3e4002c0804a2300046c802801ca1c00240800c0b01599c809008000df0800463017c4d00babbbc3000e60802a8b000aac820e0807dd50046c88072080ed4000ea8827800dc083cbdd0001b0800c08003051d49a88054080009d07e150804a0800101080043f01fda5000a0810a110001f8801a5fc504012a01e720009c0850c69000228832408005270982e0809e08002e312445480180fc7ac003a06354000440800aed005d98800a080c8e7001b6c801413d8b4001e08000df355ac080de1ef6dc018c03b5640040871c7400129748980110192658001202a56c002208733790000c0801808093f7011550805408077b90095b8800808243370001b881260808687000acc80cc,
  0x4d65c008e0811fe30014888042081d0ff00078c801ed5eb38003208002bd009c4480960806ceb000da880705f54880018080b8f7002c28805611cefc035207e1f80516b0a294006c07821c00a2070dd0000c08015830917e8804e7f98fc002608000e90800709019e1100180857a5b0001608018081ad1100011080240802fc30008d8802214c064003c08054410005ac801e04e5d0002409f228000808008cb01a2188084491f30001e05e57c001840e48400180805b250005e480126001d001382524a00034a4473800fe2f60a401ce08000e5034b2080400f1e60002601baac03e444f26c015007bbd4009a080b939006a388018028a5800429e1ce4001e0808c53008c58800c144330001208014a1014094804a1ca1680094031650000c081228d002bc880389b2f88005a08077e1002edc800c,
  0x4e66c01b808022f700353c8034080028301338c801a080027777558880280805125000bb8806817e268004c08000e901a2208438080194502265081e008005d5007710800e10d584001c91fd64004e0807fed002d0080020fda44002408023f306e59c800c1afc5c00369e6030007e0803b5902e57c803408018f500c5f4809802c534015a0207d80008080048128e368803608097cd00058480e208000491211e8811c0937393000010807e1e89d4004608001612de9288002080035f009f7480160800b6500145880440800a67002710802208016c30009fc801acf11d8000a08063eb0068c4855408000890800133085ef5011e27a740001e08008cb11018480020800d8b362080802813755000600800e7d00129080020801efd0008d4803c084d281000064809608081a70099e880120fa9340112080244100558080e6080bef3002a048048b1115c001e08009070077488024080017b070ee0801c080a3a90048d88002,
  0x80097106450c800c0286a4001808007cd02f43c8038081bb090002448036389f8000c40dca28002612e20c00540800a7f171e9c8322080312109a440815c080014ba9948880d408017e91809a0806acf060c015c2a9474014a080f95f0009c08002099a759000014802a08087f70148d8800c1a393001f008115e7002850801208030c701a6f4801803fa74001e080f7cf0004e0803c082c8910005888044b03f60003083ff00000608cd4cb00003480ee262bd8001a080d0c100583c805a566dd000280801795002ca080360805f1100741c810a0807121002720818a08002b34e3f0c80500851c0d0001fc8076b2494002ba0800355005f0c8018a3e20c003043af4400360801f85032110810c080682d01276880800801b83018178800c0d0ae0002e0c4e6c006e08026f502c888801002a858001808431330002e8803c080041b21e820810408001991588488042080098907c66c8058,
  0x9512140060080086900b744805e08025430014588006053754002608008330f4870801201dd1c004e080166f02449080360802287000d548016080009d0423a880b0300b38007208014cb002084809a08011e700132080600800779028860808c73992800183bf798002208010250053c480202f94d4003c08007ed01262c803a08008bd01a178806e314bac00104d372400063536a0001808009eb09e670802a080001f0d69d4805408000fb08001a506978d009e08c9a5b000088846807e8d802fa081280500023c802a08ad1c10000208046ca4b5c00687a73d400400800fb300156c8006100000b8f0208803242e3cc000a08007eb119dc0809c08008ef027918801808ddd1d000018800608039bb002214807e98b1100072095039b000024802408008330204cc803c9a482c00680d856c00c458472400f80d39840018150cf40016089a23d000018803002f8380042,
  0x7c5780007407266800421f46d401260324b8008204d004003c726534006605b680001e7f119c001e5fbba80014a452e000a258193c002a08021b503cb788004082737f00024080240800223032da8805408ba1d900003081a408005950e1d38800c2c5bf00096080007f0b39ac84a40833e5d0002648042064db80056080093500f604802a09eb269000008801e0805d6d0231d480300800eef00cddc8096232670000c03b938008808012b505eb4881a4080037701a940800c01aec8000e080071f02a5a4803c0800e750043fc805e22a6e8000c104640002049e200001e10581400240800bcf1e9dfc803c0630bc005e0833ebd0002b880140806e29010fa0806c024428004e080a8550004048006080155f0539208010080489b003480803e08d4e1b00007480306e8d2c04420804229006ae083248d7e18003208070ff0098548018,
  0x808065000530801e080003d2eb55c804e0862383000068801c6cc3c0003c1118b80066080524b001a94811608151c3002cb0801c3af9c8002408001cf0247508030080043f087d50808008001c100ee70814e4e17340378195abc0156081a21900010880b008032c9002788803008060df0010a8807e38cc240004067b5400660506b80032080001d08000bf85db9500400802acd00ef04804402cfa4007e0803cdf0185c0803651e494006a08014cb0c600080e6177c14000402d2ac001a02ec8800546c6e9000343000003d27188c0420822da700029480681087ac00720842d2d0005308010130770000e29b624005a623e40001008004190b15a08092080166905cfbc81061b38d00212080d65d0007fc80ca06ccd804040a192f3000010803c0805c0f006118801225cc7c006c07903c00285b9d640014030b54000ca059ec0016,
  0x52e0c002608000c7031640806a1ec744000e08035d50027d0804c29512800186baf4800666c07ec003008027d10191ac801e080046302bce080d407e90800940802b7b06e130812286d97405b007661400f6080e52500054081b808009a90435b0804c0307c800140b5630009608273af00008c800c0539b400241c31ec004c15af4400080806b570080b480240802b330078a48028ad50ec000202a1c0005aca22540034080017558323c8008081814300026c8082080007f0800565021391000c08045f5009228801208015b5003534800220d4f0000cb821e80064080ce4d005f1080784110000038881ad0003a08001616886448098080b345000dfc8054080a309002834814e23dbe80126081c739001224809e122aa001de994adc0194080032b01bc6480ba0801b650054688126080151f01f04c801008002c500d91480b01527440096,
  0x176e7c000408001e74f8b1c80545dda4c009802a2a400400821071000d8c801a08002ef223a48801e0803acd006d84800417da8c011c080077974d5cc803c31cfc400fc082fc5d0002d48178a8483c009e0800d03013a8080ea02396c0078081ca3b000a6c803c08000950cfd1c80b20808f59004560803008007b5597d8080ea1e7adc014005eef4000605e4e000465ac78c00b467416c003806133400220708d8000e080043f0045f48012064898004608001150553d480ae136350001a08052ff005b54801c026004000e040378001c080574d005550805408002770998588428080001308004690d86290264080042d0e371080180800ac100b96081e0746420002e16f9a400360824a3d00055880080800c910016d88028080808f0005b8802a033b4c00181a9e2c003810b4ac006c081734003a08021f10c39d88032080014b0261ec8004,
  0x12e2ec002a080035901af288026096f745000014816608008330080d08042080698900078c8006080003b08001b12f2741410e053e440014080004f08000d30a41dd00de08029d701e4c080d26c12bc011402fb4c026e0800115015b588018081c47d00085880d2168f0c00120343e00024080008308002330a0ff900c099dd880102d4ea640326080d2610020c88046026cac00300801b31000cfc80380807c370002548052080f305000438800e1add2400040802e930416648002080008b08000c70e5061001e080031304d4f4802208003a9008fa0801201a10c005003b5cc00061729f0005208061cd000ec480fe0810dcb0001d08120646fd00070041f1001d032089000780800d010196c0823e0b20bc015e08070790008c880a6035c1c01320800a39c9a488801a08008290041148036084637b000068800408075a7000ab08042161064008a08013070751388020080018d0192b88054205cf00042,
  0x786b0003c0801ac9008ca88022080dbcb0005ac801271ddb0003208007f700b054834008068990006fc80da39f2d801120800925002304821808080e100033480960846d59000398803ad2414c0014080006b080010d032abd002819917c0086115d80007e080b7d100020c80280c6f3c009208004070073908004c25cf8001801e2e8002a2c9634001a080472901e370803a080102b013dac80420803a6302a3a8800e0800de70021c4800c8f2154004e0806521000cc881da0800089080041b050255003a080014b08009a900b9a1027687daac00a80804e95009b7c80145ccffc001008035bf0018cc801a080009d04724880901c623800185b78780322080051b0060cc80480a11f3900000c800c080001f0d2054805018046c002208002c5222f4880d428d660008a080163d000acc81b0080010f080011b0ce4650030080321706460c8016080010701ffe0802008011a51b0d60801e0800a8501eefc80420815b410004a08052,
  0x80c0b50005e881160800e7500370c80120800eb905fb18839008082df000a5881fe12ac84002e08001993f1b9080600d8d500006080cce50008ac803209f74000160352bc004203b3100036a0f98c0006080c55100022880328142a400840800f4700751c81e00800a3d02411c80161d3640001409cc8800160800fbb001bfc80364f620000860b771ef000004800602d0e8005e03822c004e08164c30011d0803c466f6800620818445002474800a2aaec0008402eab8015608e395d0000248078aa27f401c225fe4802b8088e9f7000108800216d83400120245800070080009502fb2081440800773002bc8804408251a1000130800c1b6b78002202d5c4006808010850b512c804e080025708e5088012080116f000d94806608082b500ca5880460801b6b001f2c80300801a2304bf54801a0800db7004a68811808013df00c34881e8d4bdd80024,
  0x9a28b8002408004076f6cf080200801b05002ad080480804d2f0209208096080028d01658c80d0080071f05efec82300216ec01a20535b0010a08411b900031c8436095f02f0000308014082600900021880a60800cf100246c801a2b574800049775800032080365900155c805408013eb029e34801028362c001408012b500a22c802208003d1004968802a080a1e30004d4801210000470c1d70805a08032ad009cb4801408048010008448048093d2e100001c808261e600008c080d6af00798880d80800097080033702bb890016080132d00e46c8032080890b007e8880160800c077d871c819401ba4c038808006b9135ad480320800b8d0b672080160800ac1003d5c8006a2efb8005a08001cf00e13c803c082c7d90003848018940014002c04b844005e077838003012c8e8012e082b70900013c803437cb3c009208049b50007308066c7e5e400940817ae50008ac803c08000df011544802c0801615002dc480fa,
  0xdd5e40010347994001a081cf3d000ea8805a0791d4003c024364004208173870001b88016080134f004bcc80f0080136d0011ac829a080277f05b668803e4918e40052088a3070000a88044081d575000190801e09c70c003a1d4360036c080dcdf000e28805a0c5cf4007e080083301ba08809808013570013e8802e92a8dc0056081e8d50006a080182f61d0007810000c1377840802a080046301129c801e306a100016bbf0d400a80989f40050107a5c00161d4f1800060f3e7c0002379df800300805897001918805a08008bf010abc80ea52b2b003b208015f7026d3c80b60806641009e2081bc08000c108001b10655e90120081c5df000e4881989fc83800ee1a2e540054081b6d1000324801a4c0a000022080031d00543c804e0800ed5001fe080d208003ad07d6048002081f849000418804808492a1000038800a085c8610000e4803c080029501c7c48012,
  0x6be240012082411b000cb0800ab10b0400200800dd324eb348022080079f007128808c5876800024125af8004c080011b09cea080205fed20001001a640000616ee940030080170900db6c8066102858000e08062db002a8c804c59f5bc00082cb71400289c3144001e0800455091a58807a0801d9900c6748022080022308c58081081197300114089400f0000488096080015b080017b017e2d0066080010f016ad085040816f37001b188008027ef8000c0610600012080399500352c804806bb24003023287c000a080245f001b7880c00801f9102170880320d2d9c009408091d9000edc80d4102574000601a068000c0800b5700fc20800648dacc000a0800d134c9b00800206daec003c08010c902fa9480b4080079f0055b4800c02872c00481aeebc00040a520df00000c803e08000ef080036d021f7100cc270a2800180800359011fd88036,
  0x8dd6bf00002480360802629034740842c080026b0151f88030080021d1c3e18801a9b1c140036047a9800340803a1f005280800edae984002208004a90064208014080016f009d88c01e0800e3b003e5c806608003f5006d1080944224d800020800ac105b694801c080d8e90079d480561c0460003c080063d00348884000a9fc800de080b48b0003fc800e4a98f00028080b15b001740800808017d5002bd080420803509001c4c8024080094f2e3424801c060d1400020a5fd0b0000088042080c0bb000e7480360738c8003008134290001a8804e08018ad0b29e4809608015050581b08052080028701a3348032112e88004c02a810006008f2c23000030824201ce7c002419aa44002a0800419018bf0807214426c001208ae98003012e1e8008202dec400660807bc70003788030080044f016ff880e4080f4630053d084fa080214900295c811a4b83c80010080137b000bb8804a,
  0x80364f00241880849c0a8000320801ba7001da4803a08009fd4c15f8803c08183b30000f080c25fb74401f011835c005a080115f04a80880189e440800140804a3901a840818a02d26400f603b640000e241f54001eb496e800ba073a740184080022d12aa04805008016c3000ae480c40223ec00d801caf400320808413003470802808024a1022260807e031d1c003e01c2e8000a3bb0440008080316d007954805a01ba30003a0800a3100a854814004521404fc080088300b4cc801208001b102070080381fa9b000189f6220003a91116c006e0800805002990819c321eb8003e046f94013666c270000e185c74000608070ed00d0a8801c68d630002009f20a900001080e20800b03413a8480025e7ee8006c975130011808004cf340080814408108d9003af8807e088ba7b00012c803601bc300072,
  0x4c429400360802c090061288030280c88012008006f1002af8820208ae4d3000054806e08004451af1e8803c080e377000200809a09365400de08009551aa27080300836e7b0005d080060834d1b0000cc8006080be5b00016880020715cc00520804d3301c470800618144c002603f178000601f55c003c053734006c08037a900a6fc80305a4934003608243d7000490803c0802b330054e8802416d2d000b808000e512a8c080320825c630000f4802208042b50560e88276080138b1736c4801a0eb088005a0202cc018c080969d00026c83ca425478000c080009d02b80080149293780052a61f34001a89210000220800a6102501480260802dc501ef1080240d8d5800242327e0003619ed0c004048846c00320801f9d0071308064080015101edc88006041b740002a07a5800521fc80c00083266bc004e9af8b80070,
  0x80046908008ef00387d00a4a94c24015c5d76e4001c1341240054991f2c001408009a9001cb48054080abc10004f4806a08079250015f080ba0801a89009204807a080098902571880060808c390021bc809684fb50000c079d3800ca08008cb00ba84809e498d8800300803e0501bb3882ee0c4804002a08000650312b8807c080151f167ee08014b04508005808058b50183d880f2080019951c8d4805e08aa42b0000a880840a37a0000c080064705a58880240a530001380667b000321548ac00182e0c3c0168022d8c01c072051c003c927414001a0818c35000b00809a086fab7000084805608000bf08000c70f5fe1004008000a320106080d808002cf062370800e08018e515f5e4801614815800560800bdd0028b4804802708c006c08049030033f482ec04b8f4028e08007f7d42860802408000c101bb28802a06cbc400087759b400241066c40024,
  0x2f20a400600800665002c34803c080a3010003b480260801b650037c0804e020ef40040098ca8d00000c800623cf58001208000e90cf2648188180000b4547b4c02808002510187a4801e080590302c1788012080010d08001af06b8a5002c028774005208008a50347e880386217b8001697b8c4012008ad8b70000b48014360efc00e40805e0700130480160804ce700d5c0802c088d3310000888004080285b01eea080200e97a000901e5480051008014cb0128e0824c080440b001058803612df64000a85a4d8003c080045da9ce908008081a6b300014080a2025c04008a0802c350011a8802a0801e490017e480280804bdf012504800c89274c007807758c001208003df018a988030080013308002e700b929004e04f494004808029f3002db4815c0802ecd0005f4803c99650400482192c4004a9f84f80274080014b00b0d080c07229700014512b5800940815ed1002a0080c6,
  0x8622db000154801cad8cbc003c1d01fc00c80f133c0004080175d00e424801e08002cf0060c0803008000b509f060806809c602100001081f86d3960058e080016701ce9480180d4354005e08f9445000048802c03614000467e71f4002a080e351004f2080300806e75000300803e15eda4002e019a280012a1531400060800dab043c98803208020890052048028081bd3f001b0c8060080004320b41c801e15d4e8000e08030910113a4803a835398002a088b4c9000024805498e10400840d1ed400f8021a54000a0bd4b0005c080033d035048801217c4a40070080079f005a3c8054083226f0000548038085bec008a080fd0d0008d881b49c81600062080016f0163248030db52f40012b7c328004c3f378000f87440d000a635b71c01a60816abd00174880a80802e010041a880f0108cf8007e4263ac0004,
  0x80774b008910807e0812dd3000174802c06acc4004231322800240805dfd0064f080469d0a1c001e0806ebd018ee8802090f8c800c46ba1800072080534b00a824810a03765802a008062830238e880ac08005991a8a70802408033b904cf988038086f1870000588384071b90012a03eeec00060804045001710804a05b63c003a87fd980020078098004c08054fd012d5080860203fc000abd9f90008a080006114beb480500801d7b014bcc804801cf1c003a2bd92800482289d8000c080b21f000150801808007db7e7a4080202251000070080a7d1006ba080b60801367002dd4822c08019150069b480500802479001d9c833602179002040801a870132e8812608114dd00016c800a080011500e2c8804208000713d3b5480382b448c00040800b470450fc800223d9f80004083a95b000060801e082a331000324804e0e2938003c0802a890816908026,
  0x800ed100129c80142edadc001008054710041dc803217b53800840802921003a00817e08005930b871c802413482c0336080055100849080507c6ab0002e080050b537534801a4493e0006008225b90000a0806408003370084a880020803001005a748042082f8cf0003d080d608002650518f481520803e23000640800c0800f4700afa88058080007f08000bf03b9e9009608044bf00189c812c01b51c000801dbac0034080a37b00021c801208004d5098f28803e080564d01cf0c803004fbd40048363724003408002b310413c802008006c500d6b4802e10dcb800020a4354006cb11e94010c08090950072cc803e158d0800720814e1b0004f480120730d0000c616478017808002d70b0838808c267cd0005807e4e000201842a001560eec7c01ea026820006e0800cc700135482e20800821ada5c0805238b914006e0813607000440801009db600078,
  0x802be7000a2c804a0c2698002833b748002408cb081000090801436c028000c1dc770000a06c5ac001e08022910556e080140800a3d753c08805208046b1002e14806634d6e8004a08016cf001ed4801e08005276d94c88100080028300b628804a443bdc013208009f70052008054080004703f7e88034080012508001a50726f100bc01d2d80040080e40100256880c601e47400d48cd11c009c080030509994c82ac0800aed44ffe4806c08064c1000604800a041208003099679800180800acf32b908805a0596940024081f6eb00060c801a0af8567000008803a0bb4ac021c7a97e400f2087092d00009880425329c4001608011390d402880980802ccb001dc880400800107080019901db9901ce080279b0008ac8012201018002008001df0197f880ae080481900037480360757300024083ae800127e699400b2080003b04920080300803e2f0077a080b6080035b05e2048040,
  0x849e400561510700070080005308000a304ab510002032144001645b76000306314400024ab6978009008553ff0000d880a801d808003e106f84004e08009ef0bb7b0806408484df0000788032085d52d00008c80b21f54e0018c0802ed30055f880300391c8036c02bb9000541a88d800140e75c0009694151c00be055f68009c0d0e60000e027f5c002408000bf08004d501ceed00400803a630154ec801e08000b3029c4080566b3f0c00de0800eed01182880700801615001038802a08002d760696c801a0801d4b036470808a01b95c001eb44ee0002208002a508002e300be5d00440803a870020e480540813af3002e8480f608007d3002440818a0de92400fe0800cfb2126f08048080259d0842608018696890006c35be68008e4683b4003c080016708002e705d5950008082be790002b4804cbb92540054216174002639acd80526,
  0x1d94000326f0244000a080094d001a88800ecf83b4007c0803577006ad4808a0800049035ca0802c08098a7003b68800a08000e3080013301cfa5007e0209b8004a080205f000cec85dc0822ae1000f74806c073204000a138c0000600801ddb02d8408018080a3fd0072f080121e81240050081b90d0015a4805e0786f00026077a7c000c02929c004208028030881f8801c0856eb7000030803648e3dc002608016f7077498808e0b1504000c0804e9b006954801a26cb90000cba6ba8001008000b382f788800c0800751814200807a080db2500013c818608075d900020080a6a519bc0218080164f001174803004d2940016022ff800300349080030084a183000258800207f83400d260253000e4335158038819dd7800080800935006028800c080bb5b0011b080400822589000ed0809c080201d0022f8808c465bc0004208019a90806ec8070,
  0x800119055500802008927830000408064032178000836c29800300e85c8002a6195a400040801e3d0066fc801208023e3001848815e1c985c03d2081eaf300138880040801945013f20800808fc13d000010800a38b86c004e0800bcf0041a0808a0ae4ec0002080099b009c6880460800419016ddc802608024df0067108006080134900360482040806c190030ac8192698f78004e08002f5186f14801c08003b900fb64806802ccfc00c4081273f00015c802c03bf5c003a080002508000832538c100361d0f34003608009ef00e5c88032086164500016480409530ac0012080050b007da0802a08009ad01df7c804e0800be905d5708054082db1b0003788134525b60019801eeb0034c08cd43f000018804a0245bc000408b7ac00420e51e8005a0248f4004a5415d0001005007000ae08012c1003d748032081bc850000b081200874df70000508136080274d0835a48072,
  0x80015d00c54880221a7594002a463e00001208025b1019254809e6b242000660a84cc0010363c3c00320a5a700028080136d003300800c0800089080011b0a0c0901da158634032a08001510613208068080005302c3b081360800cf703293482dc08010c93b7a2c802a5d382800960ab6c9d00000c8020080991700523c8024082825b0003ac802808004b1006f54807a08060650003e08066a8d474005408044f901602480460227a0002a08072cd000bf48008080472900122c8018ca9bc400a6100001f1e27c080a4081f4dd000188800c0808249000220807689355c0050099a8bd00001c800a0fad4000200800685021080808807a490005c080ebed00023881741441d0002e3f788402c0b13b9c002808283d50001bc801e0812c8f0003a8806c0801acf000990803c1633f80008080020b0c90b8804608020b9000834806208003057abd0880a00802b4f0064f880c202d3c403fa,
  0x8001e701ed68804a0807211001ad4804891ada40042080002915c5c0803c0800923001e2880be0b796c027e06a87000be0808ec700024c864a01a5c00010080130d011fa0803608013370848ac806e0802d61006038801601da9c00081d8384000408044db02abf480060800e270b6718803e8ebe44004e0800a3d006bf0801606bcc400020800ce50283408088250ef000780801ead0009c080020800125016544801e08017cb014c80801808014a1000b30802e02d384001208046e5000cf0802c080295d00d328807008010b10049c880e008013f90014988034080e3830002d0810e080023b01917c803e080045500b258843065cf2800540fbb50006008020c50c4c50805a0318fc036e08003f1005f808024137e58000a0800e59035364805a67ec30001a0800d8700b45c80ba08030d701790880b4088a0190000a08018080489b045e3080640800c95209598800e081ada300016c800c09d7d37000014804e,
  0x801aad002d3883de0c2314016e081d9ef0000e0802e05475c000652c128003008000a3258be8802a080d015000d5c80fc08002771f134c8078080280703b3dc82063e107000720cd9a710000048028564504000e0801369328600802408080e7006ae8806c080006b2ab360801e0669ac0028439ee4000c02949c0006080009708000ad5a6091005c0800e4b001088800c08058c7000920802208006070088ec810a387f58018a1adcfc056608001a30af348801c080085d3e6130809008006fb0138f0804e304fbc004a08055970005e080fa08bd20500005480960800989056e8080f008016c3001920800e0816723000acc800c080035906205c806602186000461c2fcc0012961950003e08002dd006fec8012080097755bb3080180efc20003a080087100351c80060804b1f026220800e08005c9383b7c800c0827e09000c148042080085300827880a0646f6800e008016cf0044c8800a08009e3006c9c8036,
  0x801aa709e4a4801808014e3001cf48040386c6400480800d0f05f46c806c09c7bc003e05eb200010080009d018d80819403dd9801c805cdc802da08018a71b8334800e0814f81001688806401f710003608009ad003eac801406eccc000445219c0080080061725aa448022080047f0a599080e00813d2d002d708022080392f00651c80140f14e400480803c5b03b4a48046080e7df0004c88014081716d0020e080040800841056d488054080409103b4f0822408012fd19c28882bc33d65000180804243000840805a0801b9d0a2edc805ab413c80030349038008c027220001008017c909f0c080e610e1dc00e8496074012e081460f0001d8800c886b10023a05d8ec003053905c00300800a610860248016080a7b1000210802408003fb03fd98801a08021f50fe5e4800a0800fbb36e640803604faf4000c0812c25000bf480080c4094b00000480b808008ad075b948122,
  0x803413085890840a0807d0900032c803622cdf0000c0815bed0003988058037548000e097e08700001c80660800133053e00804653f2a40014cf95fc001c08b02c005608003a1475208801008001c119a1d880120803d970075fc809c08024cb0018cc8014080b657000cec80280801981027e94806808012b93336a4802808001b70e744480842a88a400180815841000eac801a4edf480058042648009808003736aecb880b8026c8800de74d36c002057d094008808134830000e48072080003d08005ab058f3902e424ca6001cc2568a8004808002bd0860e8801a3169c400364d93f8008253016c009c0805209003c3c808608004630a50708024080059907ac38802a0b0114002404a8f4000c6ba5e4004608000ad028de8802c0800b89b36a10801808cdbfb00004080420bbb0c9000004804c08013690051cc824e080008b2c53a8803c080f5030037f08040080a4d1001350806e,
  0x5deac00360840e5b0002a0835428f7e802ea08004e10036c48016080047f011fe880202b82f80058474b2800060806c9b003b04805608018ad10ea908072080dae90001dc80362da0c00030080006d02c7e0800a0818df700083480020802cff000538802e115b3c000c1691940014082b9d30002e4806c080240505f77c8042757bd0002808bc80007e080001d0a2bac80680800f950234d4805e46dce80302080397d0010dc8018035cd4001c0445d4022e08098c3000d5082e81504e00078080521900ae30802a3bcc4c005008078bf00192480180bff3c0078082ad40016080683f00e5b08050080285b05a370803c082a49900011880042842500008023200001008001cd00b520802a7db194002608018df008e408016080031d00aa648062080232f00097080246f7948005a20f2fc006a08000b308598080481d4510009e0801c81009c048442,
  0x80c301000604800a080009d1a71b08014adc7f8005e088d7c003808052130003ac8004460614004208016930015908032896ee400fc022f54018408131e300056482be04491000a8080267b0032a081260673d400080801b59000c8c802a0811cdb0002f0804c2a95b8001825f908001208007cf0103a480020800745005c008012080d2a3000464808408e64c001208018130088d0806c08000b51791e8808e6c888c023a0b33280014080044927e8a0800c2d78980006052e0400120804e53000ab880180801eef000b48805808000292669e880440800685006670801e334da40082024e70008c1000035cdc3b88018125d98003408005db460680804a1799fc002a026e580102028d2c004202113002160804bb50070ac805220f940003cc8c32800140800d03002620801c08001cf009378803c080085100bc1080aa3bdba40028,
  0xf6f980030080ff850006b880d00a74a8010e45999c00b063d90c03d88bb0bc0024086e039000074809437d244000c0803b8105d8dc8030080006b06a8848066b92ae8008008095170021c8805808005f36cd24881f414302001980801f01169f708022b0ba04004e0802e570aeab0803e31a7dc008208005a75e647080060680f400660d1448002613d5cc000a08a1b370000188078bf2d88001408004552efac081ba6a8aec03500807e730031848042080047f044eb8802202d324003208010f1005080807e08003fb00c99480b80485ac0018083c76300006c801e03769800441a95a0000409ee19d00001880121fbc6c000c22238400b4083b3d70005ac801808079af000abc809808190a30000dc80e409742403162f226000248cffb8001a080259f00114480469b656800201af46800480800df3469d788042,
  0x802285000cd8806e08002dd011984800c0805bfd002af4801808022f7002c2c8004080189d01ab2c801a0809161007498809c01dcf000ee107f1c0020380d7c038814507400fc0800ad9005d8480266d17a0006a082d81d000264805008044650048f4801205b85800b208026ad001554801808001a508005ab0175750008080c4cf0003bc802408147a100209c800c0800c6d0013c480b8080058f048f9c8300080060d0080c48102080007f024bd0802c114ff8006a1b4914000c080221b001adc8008080014b0212148030080067f00e9cc801008009ad0a4ae480081efb84006601c420000608004c10256ac80120801e2f000890807808234b300070080549ba9e8001e08003f500772c802a0325e8004008ee1db000018802048104800520801591001aac80d410936c0036731c3001080415c000c008002ab008bc0803c020438006a080017fc6fb4c80f0043f440012019dd0002c,
  0x1dc300064080015103715880420aafdc00a203450002a6080363b00e6dc8018da0e140050080430f001eec800a043890002c0b1728007c6f618001c420075800e40801139007cf0804c040338000ec5a66400460276900048081833b0007e08038d8e9b0007020b47000620803af300bedc81420800a9f5f983881e208015c52c12a4802e54724800027a0884003a08007d30096f080020801fff000d9c800c1004cc000409633c003e0b8150042c0801ad700114880ca08126ef00029480141eaa14008e08055a9034020801208170410021fc80540801cb500141c8006080f2b90007f880260906d8300002c800608009430066b0808202703c013e4c7a3000a808007db075c608126080047f00942c803094eb9400380802a1300865c800c08002f9017a5c802a08047a500054880a6080032901cc5c818684b28000924184a4003a,
  0x80085d2d5aac80a03f201c00c608006c500caf88354080025930ada0801a05212c00363fc940001e08908e300002c8078100011b37432c802a0685c0008208003f1da60f4817003d69c00480fdfdc00960801d3f10dda0801206af4c008408aac3300005c80225925f000602ad11000561a377c001808004e104fe4480b4090a4df00002c807e0800d4f021610808e0801a4d0dacc4806608019a30093488038094c17d0000288048080810d000218800aa47f2400f2081ec070001f0800608004c75a13c4801c080855d00a1ac80660802e2d01b6c0809803ea5001b60800b2905adfc826a081c7fb0001108024080340100096880223cb37c000c081195f000744806c08040a9028f448072081595b0012908026290fa4001c080008b019e0c801a21ff38004607b954009c08003cb005fdc8078080003d047cac805a0357f0000e0805bd5004dcc801c080068514d8c480141bb29400a2,
  0x9a676c001208002b301bbe0802e2450c40006080406100e808801208014590066cc80242800003080009d59f3ad0014061534018a08004eb0cfcf083a4080b8a50003e88004080632f00360080061068b4002a4a12a0000208259550008748054029df4005ed8b2c800120447b4001808116590008dc808c027494005808008290481bc801408004fd0120bc80060806ff7000698801008012311339988044080296f00664081145c98a8007e42be4c01fc08362330002348080446b3c0172080063d40a4c0848c89a888003224c3dc00180801e2b0ac27c804832d05c001614c6280008023ac8002a08147050000bc803409b60af00000c803c08011ef00408c806008032cb017fac800c08020a100b85c804e080688700096080621b398c0024082ea0300019c804264b3b0000a8391cc0002085788d0001d8804c25ae200018080041b1663b080200801843000b50804e,
  0x80006b0800641031281002e080c3a700021c80f0080008b080033b094b9d00260d82a8012c83d260025872c01002400803be1001cd081f82534800016104f64000e0cfc58007c080141b0228c080200800be1151300802a839be4006c0b2304004602578800300d1dd8004208018b31d0f94808a08f8f35000030801e0800c6d01e54c80380801f9d008554802208346000060800ae50166ec812e552aa800ac02766001a623438c02440806869000bc48060032d0c002a08051c1014b0880c6bb874403ce30eed0001e9f0ee4001837fbdc0004085afbb0000548012080118d00e718802a08004e103d62c801a0801c131617b080540802ff90082e8800a4a80a40014080139f0097c4800a080005308000950577c900660800551007b24801803a044003812f31c001802a2d4019009aa7c00866da39002bc0813c430004c8801a9f0dc400c0,
  0x80091d0724f8802a28137c001e80bdb8008c1b0dc00010080013d0800373054f61000e02a89c001c03ccfc00480800bf51f41b480d2080112d003a0881080e4bb8012208007d302921c80700d00d4015656bba801dc080028300970080fa08031f700f36c8068044edc002a03f448002e18000050800047a2501d00fe0a1b7000280800a6f002f40801a0801df9002a44803c055424001e08001b106f65880b2080067f0bb41c80f224b530012609e7ec005e0800829b9ebd8806e17b654014e08006230080d0803c0800d8101fb488030080051b19de0880181ae0080042080096b00c42c805c08431c00f608002cf008ce0826808008a502c8b0826a0edc6c00440817eaf000dac80120927999000010801808857dd0000e080340777d800140a95d0000405d4c8002a53ae1c00663bb15800485ac4f8003809521800122578dc0042,
  0x81267f0000fc8014082719f0000ec804e08002dd167c6880180897080010080010101303880ae1be85c003201f088002408002c50c1b1080760800a2102922c802005029400340801c8d003a448006081a3d1000f908042080025705352c80600ddc34001e08000bf2852d080e6103b6401020801307001f00826e14418c00c60804ded004338803c0a81200068080082918ce90817891d76001b2080120d1b6c0482260804a230003308002121b1c004e06f430000c08056e7028af880280800fad209b38803208228b90010ac800a08002830529b08012080289f00252c805608000a3054f20810608091c00aa081319900190081cc0891480194080128f0200c0801c0801d09004638800c08004450491d080380801931037280811a08172bb000b0c80c6080007108001c903cdc10372080ab0d00ade4800a080327500da5880140801ae300a8a080160383dc009c2299bc000208004e1009698801208002417c793c8016,
  0x80e4230001e4801c08071510003848080082ef5700031c80220800101080041904762900c6080149905643c800809375400106ebbfc0050080007108003c702493502043f361c0022080092f010c808044080564d009f08801e0801d21029f14801c08002b307b354800c086ebc02c66a0fa0001e08064ab000b7484fc03a62c0014db3cbc000c53ad7c0072080020b0444b8805e080047f0dbabc800c08048e5000ec4805a0800065080007f15cc010054080298f016e48803008008830c7e78802a0a1601700000c800e0f19580010080fc4f0008888012abcef40008daa21400ca080149f039de0803008002d73d1940800eb7829c001008086c5000294802c08024f5012dfc8028080019919287c80140802923001a6c803001d26c003c0805ced0018d480120802027007f58801e7253e400460800043192d5081e208565f100003484c67a0220001a0806d9900071c800a0879a05000078804a08006a3009c4c800a08009eb01bbd08012,
  0x80314300b1208064080166d027708803e080fb4d00253480a8080c047001de486ea08075d100ac8881680804a8f0073488048633308004008235f70004c880b00f6808006404ee70004408395a5000058801c080260f00375080020e845c002a65bbf8002e0843c2d00012c804ac3dda8004608019ed01038c8030080020b19482c800c0808c0b0009fc809c293c7c00140800a7f4e6a4c8046080002f10ed98801202684400381024dc001c01b744006c08007c90033cc801e080011b0258788048232188008a080be09000834801408006a1878ee48054080f8cb00304c804603b6b800ba021354020695ed48035235fd6c0132080b9a7000570809c346728003208011d701700c805a30110002ec08195790002b880061fbb7c00088a8864000c12bec4003c0802fcf026b64803a0802fab001cc8801a080016700ca3c8004080215b00f60c8008080227301066c800c,
  0x895cc006002261c000a34b5d0005a38472c002466f4a4000c0802441102aec806210443800d00801147001d588020082cc8d000578803a01d0940048080f821005154802c08004a903ed5c803c5950b4000a080017f0800257011d310008033760002e0803ba70033e480cc080c34700410480840800cb5001a3480620800bfb07ad208078096e76d000010829420c5b8015c08000fb12b29083a20817e370001cc8016080121d0178208102085048f0000b4801e08008290574e080200398e0004c08008a50e9ec880180804ee90080888020080665b001678802e04c9140050080008327b974800c0802cdb0046fc801208320f30000a08036ba572c00040805fcf009954803608001f3080065300a08100080816c4f0019f080520800ffb01f7c4809c0d2d14001e0800269007038803808000a306c6e8801c080063d0067b080120eb8fc0030037e0c001e325bf0005403139800120802285027d448002,
  0x28f84001008075890005dc800c706ddc00060956493000018800c08000ad0162608018080107b0429308054031f08002408014bd00120080440824ff10000e8803a0d24740048375f240060084f1e900011480b410493400187deb84002a527f58001a04f8bc003a01f1a00006a245e400ce08019a3015658800c91b6e000300800c9d06a900800a076d7c001e080127d008f7080020801f5106a2c4802a0a2393f000008805e0800fe91092fc807208005cb00ae1880fc080d2f1001d4082ca2f19cc01040818247000b84802e029cb80054083cb150002a0800cb56c380012c30ef40020337b74001608000df0187c8809250707c00bec62628005618164c030a056988003808023f3079b288054080c56f003b00804e094818f00001480180800e090211b48010080037301c854804408005cb01501c8090cb01f402fa22773800ea,
  0xaab1400140caed4001c0800355080044f0093b5008009c7ff900001480360800de7003488806422917000242b4e68004e0ce5ec00140e8eac00400846d710000548002080115922a00080126c0fdc004e08002f901784080520804c610006fc804e080269f014a0080848b0fc80008080177713c478881015fb78000408704990000c0800e33c3bc003a03f3900048082820b000de0806027e2e00056313b8c00548de8b4000a04e828000e08002d7069be4803c08010a50039d4802a052c3000220805beb000bac806e080023b007870800a080a85f000d8c8006383e50001e080061700863480120802ccf0027908014080067f060e08803c100006d075c5080120801a69000e24807c0804a39008d9c801a08000a708000c7145f01013801e4300048043a0000f622e304002a031540018c0806a75011ae8861e03b354001c08016e51798a4804e12df68000e,
  0x80020991e600800c51dd88007e051e1c005408001155818ec80140b4acc000a2dfc48000c080990d0006f0803008fb7e9000030807e9a26cc0020081cbe300010480042d96fc005608000b3060d6080d6088775b00006c8170080075700e04486040803b21000a448030081f54100029480480802dd300078c80d2080062b01f8a8800c3f9a20008c22b6c8004010f1e80042089ae670000248050080908500207480100802bfd00120c80021a49800024893a080006d0a0440046668b20002608163c9001cdc802e04861800500539c8001008001afb60f88800e3b63e40006037090002e08012b3107994807834b44400183d065c0018037a7c005002188c002208002ef06a080801a08002bd010ab480e808a5b7b00003c80260f42700322080abb9002544832a0800b8d68f80881340928bbd00001081b40803cf1007b18808611faec004c,
  0x80033508005270087c1002a52ea5c0036080042d009000801ebd465c0032178060004c080625f0074e8804e13a01c003e3dfb70016c033e58016a04237402ee03824804f0080474b000498800e10cd9c0022064d580012080064100be14803c05ccc4000c0e0b7400020533500064037ea80012080009d08000dfa1814d00200805e690003dc80589dd25c0002b3f090002e09b0dc006e08024b501baa8802a080b2c300a63480100800259080037300d6a5000e080079d0ec3a880842292800058288330003c1426f8001a080014b015574800a08002bd03a53080ce03cac40046080162500bf58804e080077304a88c80b601b5200366099544045665f168001c1bf33000120800503018b64807a0801a4d003388802a081604f002aa48012080085d04c820800c08059030003c8801c0c7110000c0ca6c800243ad1300078,
  0xa80300404080019106e2a880eab0021c000608001df7dc96880840c11c002827cf154006045653c008e080098f0049e0802408002c5076608803c0800287163da0801aa77c1400721a5688003408008590d0b60802008003f502d3a080760802a1302565c80300c8c7c004808011a100396c80a8c8a1bc00360802d07002ef880020298040004080565f008ea480140838dc0016080040703cac8800c081dda70007b0800235e64c001008005a701449c852a08005db00f4e881c20800e6b00430c8010080062f02d36c801e0654a8002412e8b0001408001390b5508801c0f765000480800c73034740801a27abdc002808005110047f4802c080a22f001d448006052af80046080178d00a17c805a0801f3901e9d8803206ba44000a0808e7f0001e08018127fb00036246cfc000c08013f902e824808c64ddf4004604f1280048080155f000b28803c,
  0x6420c00440250c4001c081b67700119480f003000c02ba08a6dd70000588420080ab010014f8809a08032c903776480500280cc0078080edd90019cc800c08027b300ccec801e081cc0d001b80800408745b70000488006080016f0602ac80120800e9b00b2f880ce0800a3d01e29c802e43107000180800281177ba0800e39301c0064954dbc001e0b9d0000208e33c000ae080050902d454801815d504005a080122b001d8080c4080040f003828802473e6f0019e02327405281f35cc0008080871d00267480de7a7118002e080003b1dd7748032087b18005a080144d0101e4800a09a650004e0800eb71e018c803201afb0002a02470c001e08000a30800257038a41003438fe0800420d26fc0048080ec4d0004ec800c082bd93000954801410000492ac58c80060804cfd00234880720812c49001e4480100800043080005919c98d002a08021d704dee08044081d47900186880f4,
  0x819b9d00099080200800a1f009490805a08501c100002c80b8492f54001803b69401b011a7a4001a0801d3f0027388022020b2c000e0859929000298800a05be840002064c30001e0800cf1001e64800a08009ad0c1d40805c080033505dd28802408432ef0001c080060b96ac10000048004080123100261c804a0816439000428801e08226df0000d4801e30d060003a1045140020080082904204c802e05cc7000060800eed00a23c81800800c6d002c7c81be410ab8024c39da300016081174f002214847a1a06d0000e080183b00131c804e080a6cd001d78801602222400ae0800a4946abb08020d28110001e08014e303dbbc803acc82e0001a080005305bab4802e080003d08000b5086b510018080043f031fe08038089589f000050800c1f007800101bab7800a40801c8b008230807006e5b000384d35a0003a0cdc14001a0802a8b0087088004080014b134fd08042,
  0x73d418004a19345c00de0803d9d006758827a0800b15017bd48302c64eb0003c0804d95000bc8800a9a0bfc00180239ac002a06a020003c02e968015c1000035686bb080600800a39047070802a081ab790010a4803e1840a000704245c0002c08047870038c8802a080e095003a0c805a08044a5006220802a0810127000ac4805a47ed080016080b4b50002c480f6123540066c22a7480056021aac0058081c5ad00015c801a1b61a800121cfa44004e0860b1d000118803a0800139080074f00cded000c05a21c007a0804a3900056880120f6e14003c0800455003cdc800c4196a4002a6fd8b000b807e660001a34e77c001c08007cd016d04800c065b2c00180828e770001ec805008e3ccb00002c807c03c81c00b44c491c0008080959b0001f4807208018850492e8818a080026b044844857808002f903edec801e08014b70072288004,
  0x8006df17dbb8811a04be4c004a452da0003c0800095080023b02c979000408001c9189ea080380800b1100c0108028080a9130003608068d21f3000064a882c00120230e000d80805e5700035080280cff60004808003e50800463009e71002605c4dc004208016a901e100801e08265eb00055c80960a6e3800542996b0011e05061c001a080136701928080120804a57000b8c8048080ce47003124802802691c0036082bced0004508024080772100331884fa0800f7f000fec809c080f8f9000f1480e403772c00160805c47000e8880320802b27000d0c8054171c8c009c0800d55002c9c801608010f150380880060941b5100000c802a08001bb080030102eba900140802eb1002b7081f601eabc002008016e50052cc80065cf87800cc08009ef002e6080101458c0004a058a3c000a08086870041e880420e892c00540863a1b0000248056080232701e140807612c2ac00d202c550003c,
  0x1b8724002c08008530e8ed48048061e640036080144d000b8080a699a9ec0038082cf1700071c824c1e4cc401e6285160000a080ca7f008d0c8042081f2af000078802a0800463005a2480a803026400320805dc7000dc08034cbf2f8000604e8dc00de0801d41000c30807a098d94002e080148d0b0c4081044af8d8039c01a00000a00800287006fc08014acae780052037c2c007e2aece8001408003f114b630802a7162ac0046104a90008a08004c105f1cc8002049be8002e087d5fd00006c80184aee5400120800ab5068088808047ae6803400521e800b608300df00004c801c0800c111320cc800808004430f39d4800414c0f4001aa1f768007e0800c73005374800408001f3ae1f44802a08006c50dbba0800209cc2c008a0800679757f88800a08000717c0a4c80c608059db00a308816203c20402dc08000435defc48162,
  0x878c3700010c80b2080220f0baae0802605419c0004071184002409df8c00549c1ca4003e90d420004e194c6c008809b01db00000c802081f524001e08001f308002bd063269004047350801e0025c68015e0808dd9000f348010b471ac001e0804fd9006ae080080dd510002a0801d9501552c801e088b80001e0801eef001b1c8070080349700345c806c080031382fd3482a01606bc03c6080006d08002230e2ec10038080e791000a90803c0808d37002f48802408f459b0000508034080229d0007688014080017b3793008012304454000408055ed00a14c8008a159cc002e08000b3080028d0b1d6900fe05791c009408003cbc6cdd4817644f998001c1cc1a0003802ba30004c0800a754184e8802c0800c2f0031c0819c0800c730016088026041bc400d2080406d002d58802a08170e100026c8034647b2c00380b279c004608009e339c4e081327392b40054,
  0x80070900b220800c080016f067698807408001330237e0806046fc600118087f63100003080a80631e0012c0800f5b013c088002080ff5b000d4c804008001852af27c800e0800e570243e8804c20727001b21142ec032a0d2238006052cd3800421230ac002208017e9000990801e22c0bc0042067b3000420b5e3c004e2a2a9000060423cc007e08031a909c3d882300804121000a2881620430840024080fd9f000b2c80180802a010ac34c802841136c000602f67000840800b6551a0c8803c08023bf0025b080602c463000d408004271286a88004080775f004f80800e0800e9b046b5c809c640d9c0364026814000c080ecf50003e48042cdb018003e08069650023e4803a1243c8001e5ce6bc00cc080463300455480680816f61000644800a080096b034b6080fe0c70e401000e52e403740690a40024080040f054b0c8018,
  0x2c51bc005408075bb006a94800c080fe2f003dac80e4d13ffc006a0800251006a50801e3b30ac007802f91c003c0820d71000f6c80180800419008f4c801e44d480011a136d64001e0211500062d5a54400d2080646700c578801e932a5c0028174504001208003470c03788030c65bc8000e4817bc004e0801f0f00eba08022080023900a674800e08050d5014380802a92089c007c0809ac3007a0480620800dd3003190804e081fce7000104807859b7e405fa0800ad90cdcd080902749f0001c081c5e9000198803208000e301c594801008021b3009444802a0800b11021fc08044080033d0047f880060802669000e44802e05e2900084098568000c081567700093080a40810811000328800608008e18c90cc8024080092b03064c80ca08001d3181980804e080023301b51c813ace61b00010067110000c4363f8001e080440b0119ac8042080a7fb001458800c,
  0xd663800ba0425f401fe08013c3065b0880540801a210055b080129d8c240020b1bcd400061dccc000484b26f0000c02de9800be08005110caf2c8446080c92f006a70805a201254004819bf7c001c0800089080060d03912d00720852187000030803808016e50011c0814e1ebd6c0060063c9c005ada0010008408000d326617880140804c3300140080a20801c4f0392fc801208002a50c6fe88130087a6800560222a4000c02d49400062a7198006017732800d608000a702369480c008003e500bcac81c20807883000258803ccded80000e0a2514002208004a3010da080b0080416b01bec0806c08064c9000548802a08007c3005044802401bbd402880388dc02200800d85009654803206ed28008408006071c36f08004084ef73000138806008008f5009648802c08184c9000170807c72eb08011476f0500018d8fde0001a,
  0x828f1f0004d4800e0e1ce8003c01f67000106936f00002080980b001cfc802a086b9650000388082080314b00ad6480420800da3004d70800c062fe800083eb0a80024080055721ef00807c254da80036799c74003808ae14001e081a0830010f08064028f98001a0800359004354801e46b718001e14ba7400280ae2c400aa10fef803100801795001a28800e0803f6700038c860c0249dc002203d8c0006208001bb080033700841500100801a7b0089ac803208016930269c880160800d031110848008082266d00028480060803a4b020890800a48c174001ecadb20007808072fd000330800601af04000e084601f0000e8803a0800107035c7c80262e7a98003608001330166dc801808016a902333c800a0b4318000e01febc006c680e0c00120d754000660800e21037ab4801e081370f0002a8802813d9b8001e0803edb0199ec8072,
  0x80e22b00064c80b89d30a40020cc7cb4000a0892c8003808000ef05d63880581b0c4800ba0800a670d05cc800803220c027408015c10012848080080359b009b6c8324028bec00285329d40006080013d033678805aaffaf4005401bcfc001e0800dc7003cc08026616264001e05aed8001c1e8b8000480802fdd013fb0808a0802a2f003aec80561b9d3000a6080130d001cd4801e0f2418006e18426400b403005c006608328e100006881fe0800223dbc6348192058118007e08009ef4b2ddc80160818cb9000150803c08072f5000c4880f828ad98004602c664001411e004009002fadc001008038210213cc802a05e320004e0c572400440800dd50e4cc4801081b9f401500803bb90302dc82ee3000003080002fab1ee1008c0817a37000578801241b20400c41fd7b40284b62264005208000a701bf3081b6,
  0x823837000b4c806e080478901e2388060080432500519880d6080011b0c7a048272080f7790002d8822008fcc95000048805a0e5a6400420813dc5000150801a05d32c026a1a139800480804bb30389c88040b9986800740800233031e7080180492e0000409be68003808000a7080038f0894e9002e080060d14cdb4804e212670007408004eb072c38801c052dd00012b8cf2c007822095c001406c7b4000c08227dd0000d4801661a5500060080002558b150806c080109310afe880140802b4f02627080f61f5164003c080159702b2c481bc08003df0c019c82ac080a29500757480de080015108001cf0158e1002808001c14c62f080681d8cc00028080006708004ff040591000c0341e8000c4800c0002a080552700303c801859a0fc006608001671cd6d0803c12c43800a406b290015a08004b10b0e8c81ac080402b0010348022080036d010560804e996f240032082ce450000a0808a,
  0x80009d4e2b2080143c01280016080610f01f6bc801e6e7b70002008088d30018d0808e08016a9290bd48042080015b08001e707ebd1000e08010f1006d0c800608004695b06a880302acc28009a0802e7900ac14800c080013d07c40480cec59cc000280834ac90004b081bc080065b6c046880140800a85406ed08006099efd900001480d0650b7400726bfc40028a080078d037d74819001a184018e080108516d5f0801e0811d67000ba48052065730003008016e103e670800e0f18a40096080041b0125f880060828d4000c022064004208030e50137c0802208009fd007f5c809808520e500004c80880800f29000fb4802a08001154101488044a5046000223596040012034de800620bf194000a06ac200078083b13d0000f0808006841000520802e33007f4480140809995000f8c8090080163305654c80181b755c000a01a28000900892e000840391680072,
  0xd363802960a1e1d100001481980800ed51771248022080188f02c508803203239c001c08001cd00f4ec80481d4a1400620800b6500c96880940814b390017a0800c08002ab009fd880860800acf01bf7c804e087ca000600800233006ca08048080045d063f108090080413f005bd081d408000ef1ef178817463bc60006a08001fd615ef48012835668001e080398300f2dc80420800ce52cdd0880182e87380006080259300233480320805ebb00cdb881e4ac200001e67ee754000608092f3000528802a080586f00204c822e39fa08002604f07c001eafac90002e09271ed000024800e080658d000368803c080024100b200800a0800be92438c4802002ed9c00400803c4300045c80180dd37c00566fa2100054028e58009002567801f20819db3000dac820a08000670c56308430a0b150001249f044004e080085f037d70803e0800871001c7c80461974a80024,
  0x82cd94019a08020b1004138823a0c98bc00524164f0001203faa400420738a800120cf2f40008084f1c004e0af8793000008802a0807d1d01322c8058c3f7d400f2168cd0000a080008b080026b03ff0d013e080016f03ef40810a127934000408001d300f804802a08000ef01fd10802c0801145000fe8805808004c135e2a880260800eb9013754801c19641c004a8d96d00052080051700449480c608001e7060f0080e40803f6700a848803e2f2b2c00061266d0002a09922cf000014824411cd6c00e60800d0303162881540800e3b0131a0802015d160001e0807bc700050c80c4080925700b28c801408e1c19000074800c01d68c002807461c00b60810691002e60800c080dd39003c6880b40801147009460802e0800eb76374dc803c0b906402e2080110b02e788801e04404c001e080040f009a50808cc842c8007208009f700226480dc0f249c0042,
  0x8009eb1d0598813e08000c104406480d808059ed015bac807a0c8d9800168b6314003c1161b4000c0a7f11500000c802c089f6250000c480280801bbf0316bc802408927bf00006c806c08042910010748032080dd1500281081ea037a9401aa2df55800600801e6d0f82f880500a77b8009a4f413c00140607c40036080138b0f9d00806c08005cf003f9880664ea5a402c808010030013148146039bc0003a0287f400560582e000600831bf70000a0801c1915980084034da00014080a7230003e88052080a427000444803c080281f079bb48038ae56a4001e55da1000401b35700056084bb5f00014c8060022bbc0004080fa2100027c800203d3d8003c03b24000407cdc40002c08004b10e6fd88028234f1801b00812a2d000438806e0947140036080285100c050814a0801ec7004304809a080024108002cf017269002010000493b07b88076,
  0x830c3100008080161b51fc01a6080060d0086c881ce207ab40046925e60010a080011501304c80340800a8b001e0c8002039ce000820933fd3000024809c246b340054082dbe70005f480182e0bfc00380800935001d4480ea08000670636088046395484003c080e1b50004148002023500001e05ee5c0058083b0db0000e4802c0351a403f40800d2b00168c801803fe0400480e595c0050062f84002208022bd012e108044080152b150ff8837801f2e8000c0803d33002a20808a0d0b4c008a08078350029c880344eefd0006c022a5800b42ae010002401db080012080051102ac6c8012081039f000b4080504bef60007202bd8400c40812cdf00012c806c080428300063c802ccaf04c019808b9ac00ea080011900e000803c080457d00086880280800b031554d8801e1885ec002403b04c003208027e3032f50807c,
  0x802b3103f71480180800b99001b3c8036062da800fc08013430a8480863008008530229e080180800101011d3080020803e5703553480300808e69001514807e146d50004211e75c0018a73e04005e0801ba700786080140aa40800060806c9b0054f4801c0805efd00c81c80381ebd1400060800b23248398801e080136703ffec804ea29020002808001850094b08084083c79f000288807e080244d0a71fc80120801a5114d168805a080096b0091d4830eae5e48005a08014bd07fabc80120808353007fc080183beb7000d20ad384000a08f3a55000048801408011f50112908016080363700fccc80ae08007f703c1988006066e64001e08014e70111608024166ae80012132bac002a0804a6b002ee08002825f4c0028080161b003c2481dc05267c01261f82a801ba879264015202bff0003408090e90001c88056028ab4002267f7b8001808005b300a6088014,
  0x3827c00704cbc6c0068616f24000c0df0ac00a2080768b0002488058080060d219198809011db2800685daaa8003408001195c41808020080010f10cc40805a082d44006c080079f2d008c800c080c3ad00287c80160810a0f00081080a8045a2000b008005ab0718c0802e17ae7c01042bec940006d5c5f000640e3418002a082e8a90004d4802a0800e71017d6082d0084c4e7000240810a8d22dc00ca08010e7076cf8825aa1f224030a254670001e03117c00c608023f3004b78803c100005328d7f0800c414348001a0efe4c002a08000a70971308018080040700cec080240800be1005ed880180d45d8000608005bf07880c8004080c205003e7c80b00f797c000a08000591640408050080067f009ce080760800e1d2e740c82ea0ffee0001812b41000240ea9c8000a19d064003879499c00120802cb706e7408016,
  0x4e5ec000585284b0001208004095921ac802a0800b9302a64880303283980020080c96b00264883e208014a1075144801402a514004617ad800074478df8001c0800dcd3ba360800608058f90003248012084e100026080012508007cd0130c5000a08000e32ef770801e17ec74003c08001e708004ff00b1e5005008004c106e4c4800c22ee540030080753b00ca1c80ea080003d08003ad12d151003c08001df019fb8804008019312470f880240aafd0006c0af5d800662ee9e4000608000f101a7c0806e53779400180308fc0634764d84008a08003f5d3051880201131e8001c08009711b9540801e0800cb502ff1c807208001a504332080140823efd000f588024080c941000410800a01c9bc0036080010f01c95080320800f0d00c2d4805a87491802e0080014b1e5e3880264c31bc0064323bd400322dc4a0004c01b7c80030080013d047aa8805008307df000058805a,
  0x81452b0029ac80060803383025a4080140d05c800fc080089f001ae0809008b37eb00008080100801d4b00cc6080a40801445091c188018025528002208001c100c39c80a80800c9d005154808c13ccac006c080445300f3f4800c080008b025184801208004fd0592e88196b0b254013437d99c0082080f4df00057081dc0895f9300005880423077d40004097a079000024805c02c52400ae082db050000e880d2081568300014c804006623403020800a2102da70802e08017d5000cb480240801dd700cfe48066362be00066801bf4006008086a5001a04807a02af20000c2c273800040800f0d07770080984b5870015c01c0780222080099b611f6c80e2080317300159080364938fc000809c70400e201b93000381ef2e0007802bc700108083fa4500022083060804eb500079c800a082f2ed0000c0802a09e6a7b00000c8012083899f0002b880b408006234ba9e08050,
  0x39a0480010080132d00331880621ace7c0042952f3000060628540072084cd89000040804012d8c0000206674c017e04a1c0001a0809b350001c4809608034450054e0800a9105e4007402642c009a8864700020a4a9700018036940007ea4315c01de0801afb007158839e040c4c0030082ca9500005c80b2081590700016880361bf99c0132080011902d438803c13e0c00044080025700a018801802cf78000a981e4c001208045130013b08014143f9800840802821041720808a053cb4000a57f19800141292b0003a08000950b823c80548a8b5c001a08001fd08007db00ad01001e01abfc000608002cf037bf880540800089735850800669d51c0012080575f00cfa0804608003a9024ccc818601b9a80014020f2001a2080708700021c80d4080654d001594817e08000830257e8812c08024410bc460808a,
  0x800b23005080800c08002d701658880d636453c003809b0ec000a0424080014080ba410007f080284929c00036047a2400360f85f80030080017f080022303ed7900c608013eb26e854801a080fa43002548800a08000c704a61c80180f14ac023086885c005408007eb00e7dc80a00811651000f54806c08001cf009b6480140827e4b00042480be080546d0003c0812c0801ead00877881520ebe940106058188002623014c00660b40a0002a0800d550208e480c601d9c00040085dcfd0000c0800ebd6acc006a091170003c080002b08001373997c900b0080004308001910654c9011889e608005008002ab08002e300bd390022237c3c0036080556f0016c8801e0522e40036080110b01eab0805608069a30008e4814a02bab003c4067d28003e08003b900f134804c08000c10f6d74804808024d9024e34800608023350244f8802a73682400cc02bc7400600567fc004a,
  0x80070900b8388018081e3b9001308803804d73800ee9fa1ac00380801835000f3480dc08011ab004044804e1db09800020806785002444801850b6c400480801b4f002404800a0800c250034808030080011b2135a0806601a78401ec08376610004a4810e080006108001cd1ce961006008000490976e080383df75000a837732000ba080017f00ce3c80420866e6b000188801008070c3000528808a08749830000548038080033d2a311c80d2080122303baa081300802ce30014408032080a4c3002104824a037a58009008012310eecf8805c9db25000283a52a000320e4b740018080594d003cac806c0806c9100b9fc80160800f4f041838804208002ef31662c801e7dcb98006c02abd000a4121b6801ae064a3401b6082b37b0001e08014240518002a2783d4006c08343bb0001f4803a080051718cbe88020037c5802ec0800061080007f23400102480800871a64fb0806c080166d168ed8800c,
  0x50d24003e0801c3d131b90801608024bb01004480567241a800160800445080082300387d0002071b78004620255400c608001a301b7b0804808033c1000600817c0f62c8001608000b539944480e06d4c5c00c4031d34001e075d68001a0856f2f000104801c081daa30002dc829407ddb402180801b23011a64801808013870056bc8006d62da8004c080003508000c536ccc1005c2b925800060800c410a1b24802408a418f0000a482f435a9940172080003d080008b067459004408003a9004ee0800a0d55dc00688a0ae4001677679000080334c0001c02659800480804d2f01db38806c08437b10001e0800e0803d7500167c802e038ec80002080156501cc1c8070096fefd00002481020cccc003e604487c00ea2e38200210064a8000062df3c400520800313244f508008070cc000ea063be400a608023c500a1a0803c0805cdd0030a88048,
  0x8012fd01f1808036085e7b1000184800a08010af0039008090088e8c7000060800207a95400180805491022a6c80760390c00012032a3c0026099d8bb0000108036080148d0091548046080047f9c7f0881341f9870003408000d383bc088006081485d0033e48018d7fcf4007a935ed800220802db308a11480f00800283cbe6a4812c12e5ec0068084d01100005c8042080103f017c688034080154900366080960805689002ea4808c08002e308005ad008a3500de1290e002563b94e400300802e6f0065c48014d5b29c00540801db3050e1c80069377c8000620fb24002e08004bd9ab4b0809008035ef05f0108036080040701cf2c803208015053580a080e208018770618cc806e08057a90002c080880816d8d0000f084d008011d1000d30803008004cd0dcff080766f6e9400361437a800420800bb7017d84803225ff9001380810229000c808096083837100051480040817d0d0000cc80860801655000ac0800a,
  0x800d3f07e3d880180801807000d6880b408000bf0128a0803c0803d2102bff88044080099b0053e080340800397337488804e0802849017d3c803e087157b000020807e08037a3000f8c801e080082902078883a213b49c008a0817497000250804c3a939800305e2fa8008a080224b0349a48018b49c24018008003a122aa3c80480800de525d064803e080b6e3004978801c1059f000900760b0005603262c0096080446f004448801208003d1015fec8004080351d01ec54801246435800140808ddf002da0804608001a516a2748036080002f14b1e8805608001d3137d74802a1f0c28001608083350056ac8006080bafd000c3080020800a490078d48076080016100ac808068080152b268b7080821b6f54004a08027c100090880f49e0790017cbe3628001608036e90078548060080387d06fc84800240a648017a080047f03634482f205d8100308080009d03f160801e080107b0dc3ac803a0477f00098,
  0xc506c001801ae9c0030080085f0132ac80660b6c71900000880e40a2500001c05ad98009e03503c00a68efec0007202a8c400480826ba9000654806e08016330037f08054097a48001e08003fd08005f300472500be081405d0003f08030080946d000390813808008ad0705c0822a0dc48c02d0201a04010007c76400420800e096aff68804a0800a21002e0c803a4de5c000380800a7b002b30802e679eb4002408000e931a5ec80120806e9f000378800208009250018ec80940802185055164801a0806efb001a48800603352c0016080100f01bbd0807e08012fd0252fc8068054b2400760208c8000e080188f0214b4804c0803a6d00a71c80260abfc2b00000884e4080a24700087080140800d01004e988004267e40001a995ad400281b9b1c0120082ceab00006c8014187f84021c3eeec400d81d2e4400b208291f1000678809e08d1011000014800a,
  0x80074b0482b0804e0805e1b003a7c800c0801253001aa480c00800a6725148c80100800fd1003bf480360803145001650803008001cf647850800e0858a6f000164800a0800fad0b724080ba082bad70004748140b6b73c005e0823b7b00015084dc3f4f7800b808002c5045468800c04b7500008080011b0322c0800c080f18d000ae8803a093157500002480326b9a5000fa08079ff0003248024071e8c0006080475d007278803208866b10000bc8018158abc000c0801b6501c78c8046195a500084b2dd78000c0815c1f00243080680a4960007007c38001f408001af03ce38802208001a3080049d01e0fd001405dd4c0046285de0007208d4fc300008480ae08009ef0136e08078080017500a290808415733802520779940390358fa4003068d6cc0002080644f00a6408018080296f008db0804e08048b90047e4800c2ba0bc001e0800b1b0087e0803008012c10014c0803a0bc82c0014,
  0x2d1890003808008e9767c8080340819559000b28801408043eb010a3081fe08096c100a1d4820410964c0004647cac001e4948680012c69ef4003017e7ac01a6281d3803de08001cf07d3fc80160d9ef0004808003e501b7e080300809a91000600800c0800e750d267880420800107080014b05c275004e08002b31c7508800c0800d1f0408308032083db6b0000dc8058ad46b4001e0837399000060809843319000188efa00005a08007611306f4801c0807a9301671c80a808012c1006054804a0802f4d041510801e022c3c005a421dc0003a0816fc900180c804808219e30000fc80560802f570a53708048697c0000ee0d2a1400a2688aa0002a0803c53000d2c802c084cdb70000c4834e02e7a8011e0b4ce400661c503000420690e4001e0805585006cf080505b8cd0007208001c912b99c8100080148d002f4c818698b8c0006e08018c70e87e4802a,
  0x80025701c86c80620800f9502488083a8081ca21000110801602cd6c000c08009e33f1974804e080e4af006630825a083647900004481b4080006708000a302f305000608001a500a0f8800674a8c40008083f6850001e4807e080085311e2d080063497d400280800c0b00731480780800a210033cc805a099ed0002a080099b14958c81220533a800a0081230d0002e88002080062f0887e4802808002e358db5c801a08036e900bef0800a08002c518c57c80360802add03ff30806e64d0cc004003ea0c003c08010030041f4803e063a6002e208446ef00019c80c008001af0261ec8004522a2c00124dcaf000ba0a2006100000c805cb1abac054a13ac100006080013902d5dc801206f7800050112de0001608053f500dd7c804a0800cb50162a0804c080021d023028800ecfa07c001852639c000a080047f004068802001f10800400801f49004398800608020ff000ce480082d86e4002e,
  0x801c810040148098080049d994024836062c94402e0080080f0a0254801a7114e80052573774003c0800c7301dacc801a080cbc30006988016080044f0033548008082aed500013480841bf92c00340825ef100009c806e0800c9d1eef30804c080d5370032e880200805c0b018b78808e080015b8a756c8002b4fb080022092d2b300000c80600801d23028d7c800608431b3000528800246fe1c00a009ce7ed00000c808a03b3d0000208018f50060ac8076125700007204119c00088ca68c014208129d30004f8812c0811d0d00225080140800b9b36419880e20800e21002094803235822000c008121570007a083ae05042c003008831c00600485cc00d81b8e64001e080109144db78812c0804193040a20802228074c00240800ae50046ec800e11ac28004008008f9007ed88006080142100c6e480140da62c002e08030710005e880424c76c400781ef1a40018,
  0x464300028080006708000b33b64c100aa02359c000468322c00540805e2d000e94802a96f37800aa253a8401980801ba70028c480160873fe50000a88014ca3cf0000a081c5a300060c803803a0ac005808000b308003df04350d002a0b8f38003008029d701cfc88014080279b00f40081420818b6500021c81b00802b3303f9fc8122b9420800160b11ec001808209b70001748086081909f0001708034351888008a3bf5d4000206f5b0029a904cdc01801367a4027043bd4c0018a2f5d40024b1613400100800ad90035dc80060801f0f013a88801e05bfa40002080a60d000278800a08057a90249e480603f8d54002a085b52f0000f0806c080771b003708806042a8a80006d8408c001402c45c0046080020b046398800e0805a01029f6c803a17df48004808002b300580880060800985001dc481ee08521000640800241115b18804e,
  0xbb589400ce7b0220008210b81c00ae49080000ec080565f0012388234080041b006ac081ce196834004208000e9084b2080640800727357d98803c08201b30005a08054080366100efb8800e04279400180a40bc004c1422e4004212da10001808018d702f2e0803c0800653012be880420393e400bcad848400c43f4e84005c08072110003348012347708001002b3c8001ebdb4fc001a14c2d8001c0800427044580803c0800d696a3a28803c080562f0021f08048082500006208005990b7ca4808e0800557b0b9e081f4420838005a11e1bc00e80b00c40008357424002208000d308000ef038521001e04121400560807a11002f08807003046802f608036af01cb74800c0800d2b0e786c802a0800bdd017bc080ba24601c0036084791b00022080a6c83a0c001ecff1980008037598004208015b505ae44805a,
  0x800ac103b6688006932d1c001c08006ad00851480180812dd5000144800c080023b01014c8024080e0d5000474800c12c4a4004e22c68000b6602d440192080fc430035308024279598008208000c505e5248008080202900782c80660800017253ca8805e05f10c0012295878001e026acc000c0800d8d2be6e480181060a40014c1c6240168881d04003c02a7ac036a08011690e1f6081520809203002d8c80d00d94c4004211e368004a2b318c001608009550026e880d208051790005dc80780681b40036080521500055881ee08009350135a480340ba7d40032251ed000184b8440000408001d3012f18806e1a38fc0064a9ddcc000605308800720801933090ad4801e0800d0f007ab8811008013d5007238801c19d3700020b904b0003008056230085f08090c5ce10001c080007f08000b309616900862d775c0148,
  0x70eac8001801bc78005a080018506d67480c2b67f8001d4080427304689880543c12b000181b2200004002208000148d4b28001c0800c9d07dfa0803e08001cd080022303295d000608007eb003c68800a0805c51002304803208004630fd420805a64b0ac003402ced4006c08004930037bc80060864f7500012080d805a870005466c79800682ba85800fc070300002808072c700069080aa16be4404d808aaa670000b4806608014bd049fe0801a080a5e300383c8282080227f03b7b880160828d0900069c801410225c005a09a455d000020801208002cf089a1c800403df74000826be44009c0807e2900b1d4805e0459900008080195b0024e0805804f7d0001e4c4814003674b908003c080020b4e17d0804808144130012008068082b11d0000b0802e08090af002994802408052db00f5dc801e080109317acf08066988f2c015e080260b0f4ce88660,
  0x802dc70b5f2081a608356350001e4810802c23c0004081b7d900192c80069e46f0004a16fcb4001e9ad6e0003a31ab140044080022d026d348028083b9d1000054806608015c50b68c880cc026310002408004bd004f38801201b11400060803857039858801e08377e30000cc801404ba0c00040803d3f00044480020805281002008801c6f6f90000c07ce48031a082f24500020c816c0b1c0c019a0803cdd0010d8803608012470014848006080146f0278c08010084f895000060800604d88c0036137118016e0801ec500297c815e080014b0fdd90808eb22a5c000c0800fb30013d4802c0801d1b02531c8018072fdc0046b9b39800201194580028080577d0002b8801463f2f000880800295016f8080c80802e9d0005f081f80aac0000d24c6324000a08006f1009258817c08100490002508024085839d0002f882da0802795032064803018f03c0006,
  0x8008db01972880180806887001bd8800608001af02ab1c802c0804a5d0009bc8028080051b006a74801e0d7dd80030082f59f000078806608016b50d664480023c39e8009c627230000c0801a7d0340e8803c0800067066460806c08121eb000d488036080022d03f844806a5db1780152080125306a42c8220084807f00008485a008001a53bd65480f00815d4900060c80085a4844002208184f90008d0800e470a64000a080006b0acec0802c080215905cb8880120eb604006c438944002408003fd008f6c802e043e180018102738002c0803a03000f4080460808f3f010ecc802c0dffe4001e9baa60000c08008c3068d28805a38c34400060a2c88002815a248002608041b700038c803608003f51ab3c0804c05cb0800560805a9500218c803c029ce40064cb256c00e01a9c2c030c17bda402f2080c6f1007680804408011e700354880185b8c280094,
  0x1f75000d2080013d00eda480285637fc004210e888009208048e50010dc8064080100f00705c80ce3d90f0010810001af07d36080ba080033b012ebc82f2080010700d7e8806e0801c2700216482e008000c70cb19c800e082b1a7000ad0807c01ad780006c84864000e080df67000110802208000d308002c50117b5000208174550003c8807e1b09040064080043f03843c800c082834500015c803008060e90007bc800801a774004008004811a96ac803e0800ed5001a6080640800bcf011b38800e7a11e4004219aaf800ee086132500027c8012080068539028880440e2d5000400d83f00048022f20010a9f2a0401f816fb6400300dc78c0574084bdf30001d4802a081571900078080262e0bdc011e09c468005003d4a8000623f71c0034080044f0065ac8008080015b01e1f48058080152912b79c801a080010102e5108036aba71400180803b5304e814802e,
  0x800a313abbc880221af9f4003809ccd4002808003050196a4805a590d300050080166f001e50805405ad1801140804061030b6081cc0841033000348809e08002e709034c847802375400060800a63007fb08042081aeb50002dc803219e638000a0800be102642480900801ad705e98c805410ff740032080009d02ee688088134b980132121adc0038080091d29f5cc801610017bf000cd88020c8fb280010082d0bf0001688002080f50300334c803435f4540026080c56b001600804c04fcc8002c213970000c04785800b80261a800aa08039410097dc81000805bf1012a14803208000c508001a302801105b00801087003b1081a683be140048839a7c00760800e710022088048080040f003b588060080051b3023e880c80802bcd0012988058081686d0002b88014080032b477ad08034031f38002a08045e300c6e4803e0ad0a07000008807e0800cc70231048040080abdd00312c8026,
  0x80dd53000554801008025cf09a674800e0800175015c08802857cf480078045108014a0800259222ad4834e08866800500a4b441000008812408003e529739080500a037000180f4720002e1d6a3c003e6ece28007e080050b13dd04800c08000c5080013d01ecbd003c05a71c0072157a08002208020ab03432c80244c36bc000801cd3c0184080001f08000f1756f85007208055e70006f080320801115016114802208016ed06e68880860802f4b003c1c80a00b1c5405300d7e24005e080130700108080680800a1f12293080040b54b800260800a970109dc8094020d0c00362ad9f8003808047170048c8800c01a2c000701351e000020800f7f03d7bc809a08047fb0006488038b1bbb80046b8d1e40086034960001e025bdc00045197ec0098511c94003a01dd78009c080ade7003600802a08000e508000ef01fbe5000e08009a300c5908024,
  0x82ccbf00023480080801f91059ad4804e080812f00b888804e1882f4001803bfd4001e080050b2af050802a081297300059c80300808e91001d8c803a08013d90061f88012068cdc00180875205000024801a080a5290050208048be95b00066200edc00941b7e84008c08002ef0082dc81b00843cfd0000a48606080021d105c0881086f09580016080dd6f00030c807212a5a80006612e34000808007c300ff44801e08000f102e520802a4832bc007208100f1003928801008fe080032040e34001e3f3838000a080489b002f1c8018080052f00417c8024b6b14c001807e5dc00a44be0d40022082d15d0004e08006080681700a89c8042080046900f5708030080055d03e070800c08274310000d880b0b4e5880004763a7000c6080358f00690c8042995e2000b60802221004574803a080d8cd000240828203080401702e709c009a08001b73f9df88032,
  0x3744ac003a080be8d0054c080360800ae700225c801241a690001e07f7c4010408002f90800337011e7d0016030240007e081bdf7000084800208674000220427ec005a080065b0555d881ac0801bf70e5810803a0800d3f001f2c804408195a1000ed482d003a504000a55554000660800e7106c5ac8018080025104ecfc805016dc3c00069a2298008e0800b3f002c64802401cf4400020802581003250805e020d84000608007d32d0348801e08212290000b4805001a6bc00dc08bb63f00003c8138080110b03ed0c800608428b70001c8802001b3c8003c4e26e0005a0987a5f000014806608b953f000020802aab52940004080007f080018d027655003e1a8678000c02e030003a080050b007f448102080013300e1a881c80800445010e188288488d180288080001746d0e8805008015bb041ed88012146ce4004c08082f100cb04803cbbe63c002c081bbef0010c4804c,
  0x2fbd940002080005306fcb8800426ded000b40493c80056080010109f14c80e22d7c380356126b2c03068c4b200082045dec00b65c7290000a080307d001464800208067c100635880820800287081d8c8012809a300008035c200046090449d00005480540802ff502ec74800674652000180800f5b001cb08042082d6b9000114808c022e7c007c0800d5501041c8012031038002008064f700db08800a080010f20da2c80420804963019b60800e0cd1fc00663894f800044b47d0001a112b9400640471cc00d258437000380e65a0004e08051a7001ec485020d14c0000c0815871001e1880b00802635014498802408013bb00628080060265fc004008004250ac6bc804e08016af029b68803c0c3060007e0808641001c7480020800119021ca0828e029dac017a037810002421f5f8000a0800281025b9c8020,
  0xb86c0000602a724001e01ffb800ca03693c003e080004f05ccf880f60808baf00033480220c8ad8028422f99001e656a884004203b420003c418e08000c0ba710003a080119b00210c808a05b218009c08001df038550803004b570005a87e82c001a080268f0026788004080364f001bc0800608056f3004d34802a0800bb700ee20804a79b074004e091750037c0803f79000768807e08006c5008dcc811608e7f001ec0802e9301371882ce0a4304005408045d9000a74802a08001cd0101a0805a536ae40024249d5c007a01b9d0000cc061b8001808742730000388060080c031001b68801e080056502d0ac8076853f80004e0800653009204801408ea40100001480166c6b700002080493d000544807e089baa700005081d801e7e00002042fc4002208000c5014ce880840801a4d029c70800208001a502e4248028,
  0x40af401320800649005328800e02b4cc008425a5f4003c082044d0012ec80121f99e8004e08009d994f6c48016aa577000080812fb30008c0800c179e28001c08007c3023cd080140bdbc800540d2f20003650f8f4002a08009eb28ae608012aaadb400c408003df010fbc80cc60765c003e0806fe3000fa0802a3aa30c00240350a40010080084100d26c80a408214010004cc81260802fed00b030802a09243d300003480a808002870214ac81fe107bd00190076ef000a802cc4002dc959fb8002a0800a99012c0c808625c348005401df00003acd7f940030080d0ff000114800c0813fbd001fa480903d8e940086083faf9000038800408001fd06c060801401a638008208426610002f480a808000f108001af0a8ad5000e08003e50066288030314d8800240824be700062080c00803b1b0042e081200450e00088033ed000c8,
  0x801f91010ac480c208061930009c880466efde4013209af0800781c5678001a0800773006c1c80180cb8fc00a0080134f0058bc801e0a87f80032080025f08002e700ef6d0018080134301595c816608021490027d8800808017b3019a48812c08005c9002ef0807e614bac0076080810500df3881340829c2d0000a081560803bb700f22c8210caa95400400818d450000e48012080138b24ce10812008002332fb2f080fea5700401320f16d000180802285002060801008008f50b9280806e026ffc008a1cf4b0001608c482500003c802a028e30002416f0c800180467280066145a4c003c081d7910004bc807e093fa8001e031434005c08001bb5cd97c8010208a34006e0199b8002a080244d07e4b4803c080a7b90039948016080017f042210802408022e5030378800c01b210006809b440020e080194900c24c8360080028707eb7c8126080157f00fdf880ae,
  0x2abda80188045fc8056a0800f7f2f7074803c080020b2b19848036ba002000c4351b28000c0800301b13fc080120802d1f01631480027fe0c8001c08008bf01ad60803e04f7bc001c01db8c002a08a8127000048801208006fb20709c80720803aeb0585f080426339cc001ebcd09000a4080e423001b9880ae279ff4004608000ef0413a0802a0800fd90e3f94805a0803109000528802008019db00b398800c0805beb001600802e0800dd5023d8480080800abd0145f480220804819005070809c08004eb38e0688024c3603000361b9c540162134460001e0852a2d00014480de02dfa8047a05aec400020ae5f00006557554001608005657623488030080108700a728803c080007108001e703a1a1000257605c0016080049d0cf2d0803808009c700440080040800aed0028f880028d86bc001e0927471000038801c080010d0800371014581001a080021d01297c806a84c318019e,
  0x4bb80800c808008bf0abf08801c07eba0007e08cd00d00008480a208020ed0d3c20849404187800844219d0005a0d46a40046107a30011c080328d014828800c08000ef027a60800a08000e50120fc803031b51c0002d1a7b8002a0a1a34005a02996000580800277199bf0800e25c354003006b3840034080571301d9f48036080dc310002a081920803dc1000ce4804839369c003c0800049080010f053d25002603239803ca1d3f9403c00800293225aec802c0801607004f5480d021db3c002611ee5000360804c1b041c24801c08039af02b83c80320800647030fb88012869ad4002a0a9910000c27a9b80006080161928042480b4080a43b00107c800c0802c230048ac80d0061ecc002a95e788002608a32c0034081f8410005f4808408001b708004ff0085bd001e44ae40001e0802e93018354800e506698005e0d9f2c01c2,
  0x834fc30000fc803c59c5bc01da08025e100919880120245f40062023fb000060802807000d9c80120806e1701aba0806c0308180028080ddfb002238802a0801541024384801e091788001e080016f0099e48026080a321000320801272b2b4015008000bf0c85ac800a081190500064880ea67c8e400200819edf00010480840800f950623e48124080019901655481dc01e62c04ec19e04c005844529c001a08009a92b9d90800408006f134cae8800c0821ee10000f08080c136900018080013d3a3520803a01f4dc001e0800185018c908036357894003008002a101ead4803e080a6f10003688036080248500dbf4802e08018d11eb2e0801e574b3c00502b10d4001e050e1800244568c0001c0800577005fe8808c0ccdf0001e08032f30004b4805a01eb000046080003d0f43ec8078080085d331d4c805408004bd0119dc802008006df029a1482740800a31428d0c8066,
  0x461240132086250300003880fa0800089080049304b11500440c769c0016080089f6898b080c66099540024080028d2735ac800647b1100012080368b00117c800803ee04008a06ce68018a4035540078b132640044048ddc0012038188001e043f3c00820805b67007908807e0809a0f0005ac80501bd57c00780804d8d00239c81c804e8a40378082343700046c80ae0348b001740b09480040080062b004ed880360c788400120515b80078080003b080044510f51900c808002f5302bb88094748f500006080741b003f9c805a080b0b100039080060872b770000b4802a044310006008028d90be110805a2fa2f40036c46110001a1c9d6c001e0800b8d110aa0800c08002573b4db8800a08003359b5c448066080d9390003d8801a0618ac002a0800fbb398aa0801c08026ad0083e880d446a00000160800167cf9f9c8398080263b004d2482e0,
  0x80020b165af0807008004258cc2b0804a03edd4001019c0bc00080807e010004b4802e706b90001a080a4d5001144803c064424003608049e1031fb88022080271900444c80547ff2cc0026080142101306081180802a89007ad081740800649003288817a08002a12c129481d4728f64007a0800f5359dd7880366b05ac031c02e37400020a06d000301ec17000400823a1d00015080c6b224bc000c1d05bc00060814e9d0003c0808408003d7008628803273ccb4003c0cc8c91000004803a080134f01ba088014080058f158240801810000352168b080125a88c4000608010730672e0808208059e301689c801a0a19480010080538701ef788080081d3db0007e88016080032b053a0c803c080f8d1001f2c80627452e0047e57e37c02780800ab50050b48016068a48003248f3ec008208002cf0c2b20802608038ff003a34801208004450d92d0800420eed80056,
  0x8003b30baa44802c04ef04000c07b29c00b8084176500006c802a24f1f800e40800199015d50807e08038cf0268ec803603d308003e07d47400900a0024004608001519857a0800e7a4c7c0054080017b00de5c801e0201e000d00800ddb3f5e80802c028658004e08000c17b676c80647cc1ac028a480310038e8a18240182080046907cd90806008004cd08d7f08012187e5c00300800abd005bf4803c0805da3026b248016080009708003350bbf6900420803f59000a2c80483b6334003c2bf9bc00081eb2b4000405142c00621d2540001e01d894001c0805b2500c21c80b602bde0009402f4a8000e14f98c001c0800d2d2182d4807a082f10018408005cf027ee8804e080010d01ad84821e08005bf003110809408082d500823881f8080022d082f08823c080035b04988080780801b730059508010080005302d690804a080041910a0748036,
  0x8005bf006c00803c1922e8002a0db4ec0024131ab40068080204d0011fc8022080d42f001218801a08030c7052b9480040d9dac0006cbbd100008034b8000107628a0009c021288003808017ff009268800c02386000a68424b401be2a7be804ba08313ed00008480cc1fe534002c0805d5b0004b480700ae564001828533c0032081b3a1000200803648087400960801733015e48808a1d971400b208000e54fa43080c20838c0b000184801608002e7014c40801230725400123450a800506e3138000c08003fd0086c08066080136d0098b480060801b41043aa8801c080db43001a70802a1bc9fc000e1a954000300802d49000560805808807070000f0800c08003d1283248802408047990010b080903179700026287b84051c08133d300272c8028b5c9ec006618dcb000ae701004013a15b540000a,
  0x801a890011c08024504448000a0806f3d00021c803008009f79b358c8002081880005408027b90199e88018080303b0045c88004080025700e220803233b984001e0800133025a00800608113ad0005ec800608032ad000ad880222293ec003e0803121029b5880ca081f42f00042c80e408002ab00c77481d63f3fe003ca57330c02486c60d4003c19e9dc00360804549000f38803431eed000800c04f0003605fcd40010109b84006e142a78000408005292b47c080080800b2300ac30805e08006df63e94c805a0800821093cc0803c0a30c8001a08002d700cae4801ca2ca2c000c01cb2400320800c731fdce08030080240b0a990080b819b0f0002a0800f5b003c0c838c3f69bc0028033384053a08017cb0a7b20801417e19800122d362c00342109e4000e08009850b0390807608044f900513c8002752de000102ccb8000c0,
  0x733ff800240336600008082887d00031080a808064c900fdc0801c080005305cbc8803e0800f6700c0bc800c08058d300368c8006080315d0035388018c11348001208c597b000014803c0801a170024a480700ebdc400480f993c008a0801aab1480088002080206500731c801c092e44003c0801f010064ec810401a1ec03840854c1f0001ac82fa92092000eab756bc002208272750003a88012082982d000654819408016af00a96c802e1e9060000c4fab38002a24b4fc0018add4d40072080d34b0002a0801a1ce14c0006047060006408013df008088801269cdec003834bd4c00ac0511bc002002418400be08096a9004f50804eb6637c003e1247f8008e10ed8c013a0802b3d0012388220d19bc803c00800409618df881a4815dc0006e08023f3000634803a08011a5327d50803c08001af180d0880de08011690147cc803e,
  0x4527000141690a800660cb2129000004801e0806c290005c08024351038007cca428000540800b9b01a6b88014080098fb33930802208005c9002fac80420401e8005ab2a814007208000ef12ecd080425d558c0036085ef7f0002a0814608003e55ecccc809602ad580306390554017a01b3280378105988000a0800a8b0161f48068029f84007608005bf00700880020802e0d001c24801608011c300184880680805345001628802801fa5800180821ca10001f8802608000df0bb15c801c02e35c002a08002a50fd4d080189c88e00006080124700326480123d56f000182fc700008c0a1e58001208010b12adab4801c082caa900090c80a208008ad0d207880bc0804bcb001190803408000b510f06880360802f11013ee480e60811713000670816c0800c0b0ef05884ca01e10c01963e1a9800960800d4f0600cc806e0808bff007df0800c08000f101aca88088,
  0x2144140060168cf40010080628d01b8dc801e066558000e080fd970001348102080380b001c58804e080136901e85c803608000e50e9540802408117ef000d48801602b74c005a408e2800383db248003408020c302a6c0801221b094000c0819aef0003848036168ee8001a0429dc0018050c5c001201b1900012080047f13022c804e2b08d0024a080048b0056dc81ca0800b7b0511b882920800c5f04383c803e1a5a98001208c01c7000064818608003cb048418821008005770044a8800a0e781c009208005db11b90080300801bc505dfa080280801f5104d1308062080206901b10c802808000ad08000e902a8dd001810deec002c419ad400220801b410eb9508060557c70001e08004810a856480f602a7f800aa0801c2d06d1bc812c08016e500245c804e2569c0037c08010910d993880500d9a7801f0037ed801860204540026082e1c50002908040,
  0x800f4d00ced4811e467688000e08006c50079fc804225896800ba25162c00b2080cd000d209024c000214a1780006542c0c001208001993a1438800408003970118b080020800683004f6c800408007b502dedc802a0801039001590800808028db02a4c0801602dc6c005a0800c2f074d60803204bb2c05140e3d3c00f84ffa2c00c40197f40044b62db400062e1d0800ba30f67c0010c6276c0104080007f02bbc4801808f93c004e57e120007008002411c6200805008008a5002f60801208001151616cc80103659040002054b7800760cdb84016202a888000608013810010d480ec092164005408022730042dc8046083139d0006f0801805bb600030080259f01dc4082a6080038b06ddf481a406f72c023c08143d7002fe4802a08009a9088820805808005150096f0802c182ea8009408005ad06d7108056,
  0x828ec70007d8800a0df89c005008017b9034874802803cf8400060808245000588804a080047f00915480180540f40024080682d00147480280800e5704026c800208016f90681c88028080004708001eb51d3f90008080a30100c7e8800c08006115960f0803608019a909594480465dc1f800386772a800be93bafc00d20800071023208811a2ac744012808c01f900001c80c00800425522254827a01afd0008c913ee8020408003b90d2cd0801c0376f8004a0b96bd10000048052080096b0dfc80805a02f55c012036ae2400022b2d780082575a84001404d0240006080013d080074500d611002801fe00005008003f5746260802a18214c00060803a27000b0080dc022bd8002a08393e90004ec80120804705011550824608002cf058ee48156cb431800b408a333700003080380800223012940809a0aaf0400423948780006095f3d900002480560329b00246,
  0x39158010008074b9000348810e02772c005c78102403b80812235002dcc826002e024001e261388000a084c6070001148024080f38b0011f4803808298130003f4806c0ac75c013e08008270074688058080179f00f4f8803c0801d63001980805c0800fa7011788801e080051b6812e48034080002b1b926480021986a0001c080028108003df00d0c9002604bd84003c030f340040080275f00081c800e072f28008e01c67400180806943000c9c814608001a3026b10815403199800e604220c044e08000bf044a6080300800cf70030c0803e555844008808014b10079bc80140bd854002a025738008a106d9c002a07ad5000280800e09001680806608068110013bc807ed57ab8001a08001251b7c8480464d7c48005008089810013e8807c0c4da000aa080476f0023fc800a08019a30e12b882d20800a49005974814801c35c006608000497523588440,
  0x80010108001b71caebd00020800335030028800c172a900090086bb69000070805408e5b8300003880660800fef0031b4820208001bb1b38b880a40802ff5097070801c08023c90362b88026024f940046c42cc00024080736100eb9880063aff5c010e042630009ecc9884004c080b39b0003b48018200574001a7931f8001208dc4c0016080246702f6b8801a0800b1b00993480042bb4bc004440a774004808054d10035b480641fcc2c042208018b90039e8817e08059750010148030096dec006608000492610c080a40813dc50001288006080387d06a6c4804617f0a001da0815b3300017482360800b93287fc0801248ebc40012080462502ac888016080169705220c801a08018eb0081c8800408000c5080018d06c511007e08003b31dcd54801a080027708002bd04a5a1001c687b280006039e1c003807b7fc004e080442900ac90802808010730c6240800802b1b0003c9351980018,
  0x3d808002802ecc8001a02971c003c083a51d0000a480520800139080028d019399000287be6c0058080b915000a8c80360827adf000288801e0820e15000084803c08025f70014f4802403ef9400a8054144002a0838dbb0000788002081e9250002ec801608065930015a8801803a3f8045c0800d2b6ae7b0843e20727c000236c07000160801e170041ac8008080280d00554c801608008db02b578803007ff98000801da38003c0856035000140809a0d434c001a080080f0d5c2880124b92fc0006080141b001d688012243ae400060800ae500a40880160804f67020ea480e408018d70023ac805a027cf0016e290a8400aa1882a0000408002ef220c0880020807d6300053c801c080013704236c812e080002f04c900816008001b100abc081a00822f870013008022080b44003833d55c002808631c7000024829608d468f000050803c0559d800160805b19007f5c8030,
  0x1a0b8007a2d3e14004e08008410610a880300d9d38025c0852c0002020b18000242cd328006408001b10e7630803e2f107c006431e414000c084aec300014480360802c93030768800c080159714a2d080620856ab50000c4854c08001fd05a07c8030658d2c000a08007272a39c0808a0800bfb01368c803008028ed00096c800e080022d0255b0805a550e040066080033b0186b0804608006a1195aa4801e0b77f80026080011bba070480300b269c00289093cc0072080163d002ad88072080014b08001b1011ab5001a0802275013f90803a080154301308c802002b36c01120801933000cd8803608017f502c55c804e285e1000023c904400100801e8f00078c8020086174d00017c83cc080006b285f3482c41e9f4c0072080867d004dd8800a5947d4009e02f99800160801a2f0015fc80181345440006473c70000802f020001c08d05b50000788110,
  0x1d4b400360801337008c10804208004cf01544480061a9520000608002bd00e574801e08003a90231188002080135d00284c80c408051490135cc825a0f453802561eb0c400140801ca50012c4801e02cc3800ac080002b080021d0856b1001e01a1e4000803829c000a19c9b0000c1d71080018080cc9100289880a408011a1001c40813c07432800c6161514008a02587801d4208e0000140800fe9266e288004139f5000081fa540001e0800a3904202c80040eb40400240802681037014802c0800115413e9c801e71cb600036082c9b70006948006034bf80078080180704d13880ee57723c020a08015410170b881ca05866c00a003c4bc02600823f7700015480b8080158f000ffc80081e42640006080022301b518800438f460004e5875140002037e80008429adb8001089d70800320802185000fdc8046,
  0x6aab00010080114500dad080180402c000300800407494760802608064f10006748006327158003c0817cf3001010801008029c30474f0808c080011966668885080800551007ed8803c080f0e3000270802433e658000608005654043f480080802359000764802e083e389000150800605aa8c0068080015b02ea3c80a60800fd900421880e40298200126080733d005b8c800c0674ac000602c1f0002c0846b470000f880a0023388000608015cd000c6c807a08003710ef4c8803c08003a90360e0805a080364f00145480300800cf749f53480460801e07028500800811753000e8080df690001e0802608044db00091480b4080003b080006b05a01d011a080707900336880e40801b0500233081b423fdd80090080349107bb58821808019ed002108833c0802ba902bf40802e639f240006080968f0029e8800e08001072f9a64802408059e300769c8058080215f003b94800809d8f4b00001480289216fc00500e40d40094,
  0x64e08c00dc0edd44006c08006bb050eec837a0808425006680814a08044230006f482440802ea3000ce48018036e64004a080051747af20816e1e2cbc001808000b50aa9cc8052081244f003b108030080089f02ca308018080028102aae0801233453c00080a6b8c000a08035e70044588002325474002a03f94000e80836bef00033081ac0802d6500a598809c1515a0003432845800840801ebb0080d0807807c800003c0231a8001a8bd1f4000c06584c00660800e8f159c7080280800d1f0017a085240800ce3045e0880223ba84c002408002bd01284c80200803109000e7480400d289400ae080134906e250801e0b19b400180802275004c1480501870c40012188800005e0800f0702121c8008466a5c003408056890002ac801e08008bd731010800e08371a10006c480282a66cc006071e824003c0800f0d213b7c801a5276c80354,
  0x83ead1000060803e0801acf0813c4803a25c6b0001402cbb8000606209c004c031aac002c222b54002a089cb0b00002880d00ee5d8000208000a7080012502c1dd000a080004308000c503b101000e080287500277c800a082774b0009f080740935080004080064d02802080060686dc015e080ae61003f98813e9182ec002a08c67a3000028802213debc00680eb88c004c1c4e5c03d408017e100e0e482ee0800949040958806019c058007c02dc6000360801d99001ecc8054119f34004437f03c0064080059f8f910c80c60807c8b017df080a46d7648003c1fb790000a1faa9c00140815c230000ec8048080020901433c8076080098f34d688804208016ed003954800c0857a5700021c805a080017500d9f88008139f88009a08016cf0039848056080018500a7988016073f8c000c08000c1089fdc80080804b7700debc80d608006790195d880c81fcfd80012,
  0x803d73001f7880540802e3900272080340bcd18000c12a62000300800293007bc0802c08077ef00ff6880040812e47000660805c08003370606f88018080ae7100b618805801cfc8021c050d3005300806265000410801208064c1008bdc806608010e7313e40800a080477d021b4c801275e1d800140802a4f002aa080ac0858ea10000788086080cd3d00040c80ee08031ed00bfa080568cd90400340802c090a4d6c800e08002570105b0802e08001afbdd29c802609e67bd00000880062a674c003608002ab0a2eb0802a03bf7400580813e0d000c3c801a08021590a48d8800a38b0a4006010ea140080027ff4005e0800b510057d88014590de000420805897003ed481a831c434016a0808fef00486882c208003d7004e8480120800b150023d08006080024b070b24801890daf40066a9bac802420424fc01240807b710031ec80de08001eb08001f30147010026839ec400ae080029505a368801c,
  0x43b6bc000c08028ed00062c803c16f814000a080169f00949881c409a2a2900002080128a47740052bcd708006c0804e5300d200802a0505ec001aa7b7a80016056acc00680221fc00400806d4f017a3c80ec080061100e5dc809c24f5cc0016080015108002230decc1002625702400d60ea138019a0803d1b000c8c80060802519005f7880340772200062d86a1c02384814c401fa0801ec1000fb88058540fa80008ca6408000c030fa0002e0800eb755bf84801a08002a50c8210801c0813d8004808006070402a8815202f41400be602f880152080f5c003018dc84000c083b01b00049c80161f81200024084f18003c08002ef011fa080ea080222b04e30c80a8cf597c01ac0df724013808044d700490c81c606bce800a802356800140e3470003a01eb0400da0800905519e988060,
  0x805fe70002d08012080046901044c806e080045d00731085880d8a60005e08090c1000c3c80660800e9514827880625a8be40066080071309f17880160d93d40012080055702014880022020fc0028080370300213c801a080016f0bfab0810e2a1d0c01620801a9305eed080120806ddb0003d480344f6c74000615e928001e11d6fc0084080011b08001c90f6a2d003c0807fcf0053ac803e080006d0589c0817a0804b85006f2c811208041f3019cc8803008003b90058f8804e080010708001bb151405000204e568004e0800b99002a448016080890b007560800657f804003c530d8400200800c110274fc8070080010f3f0c84815e080060700400082bc0340980006099425100000c80420800f7f0063a8805408002d721e910805c3b0ee8000a080009d3e5ecc8032080377f0267a080a24732fc010c029f0400300854f6b00006c800601f038005659f114000c08219a700019c8232080044374049081b2,
  0xa96b800600800acf2a3b788006878eac00b808becc900006c8104021de4019e0555880430076fc8001a0837ddd00026c8046139ea8002c08c7543000070802e21186c00da0802e5b00166080de0c7de40064939e640054080025f09a92c8054080037308008510058a5002a0801b910163c8803001f548003e08004450232e48096c82d500036080031d007acc80400800f53001344800c0802309000a1480185b7c1c00240800dd3002c4c80ea02286000e008104a10001a080180803be3000a308034080012503217880420800f250051cc818e5720a8022c68bd1001080807603000240800e0aca14001008000a708001610918b500600657cc002c4046b4004c26085c006008085ff000a8c800e080e8ed000c98822002e36800664bbbbc005008003d70105a480164b0ea000928a6b0c00cc18980c0012080003d080004f0ba7c1401c08005d10b07d8800c,
  0x801ead00f45c805409fdddd00000c801e05bcf8000622acdc00300810a030044c4800608017bf002a9080180800e710332a08008cb57f000b4103948005403b98000364eebc40324080652f000994810e087b30002e2e72d400540800a3105c8448012080fe95001068801e0805c77000294802a09439ab00001880ba0800a7b001d1c8032080e2cd000b6080600dbbe0001c08008ad117108803003568800d2080009707290c808608155dd0027b88010057918000c0262e000bc080483d0003988052086416f00006c80780807d3b00284480260463e800341a4de00002080259309a06c80460858dad000030807ed5e364006c08000ef8967fc81b809f4f4002408e2ac002e080010f08e5a8806c0819b2300015080360800b4700501c803023ef74001808001e70254dc800649ccf8005c082e8af0005b0802e0800773002de4800201c6100004069cd80080,
  0x8058a30141a4828208006f1020d888016,
]

theorem S0 : RSFrame.seg 52065125000000 52065125998514 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510510451044414115550015514055450515551551415555555455405551551515555555555541555555555551551451551454515555455455414555555555555454555555555555455555555555555555555555555555555555555555555555555554555555555555555555555555555551555555555551555555555455555555555555555551551555555555555455555555554555551555555555555555555555454555555555555555555555555555555555555555555555555555555555555555555551555555555555555515555555555555455554515555551555555555555551555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065124991808 0x0 D0 7549 = true := by decide +kernel

theorem F : RSFrame.finOK 52065125000000 52065126000000 52065125998514 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510510451044414115550015514055450515551551415555555455405551551515555555555541555555555551551451551454515555455455414555555555555454555555555555455555555555555555555555555555555555555555555555555554555555555555555555555555555551555555555551555555555455555555555555555551551555555555555455555555554555551555555555555555555555454555555555555555555555555555555555555555555555555555555555555555555551555555555555555515555555555555455554515555551555555555555551555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065125 * 1000000 ≤ n → n < 52065126 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065125000000 52065124991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065125 <= b) (hhi : b < 52065126) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065125 52065126 RSData.cov b hb hlo hhi
