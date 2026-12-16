-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999741
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:45:49.53901+00:00
-- url     : https://prove2.me/submissions/9c238295-d5a0-4a3c-8b4d-886717d56a4a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999741. Every even n in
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
  0x83a5af0000c8801cc2742000566fd8f4015c080823f01725481f208002f902e978800a0802f81070c74802cb746e4003608032630185c0806a0c24b40006827ee000120804a5700366c80060800b03004110805a0813bbf000c548056464ab00016080046300843c800208000e308004ff019421002829a030001e5b4fc4001208011ab002bb080a80800f6b018ba0805c0908d8004635bd4c0066024210028478dc1804bc0806dcd011b7081b6493334002801c7c400841447a4000c0203ac002a08001a5080460801e080247904abbc8008594a64000a212b800030bf81a00044080229f04b5188028469ae80006080094f459ef48024081708f00254480ae04f0f8002608016450028948082080065307a80880080917f8003c1e334000041987f800260362b4001c0fd05c000e08001cf00a1c8803c08002570085609614,
  0x1b0540012d4d618001e08005090a7364801e2cc8b000c02bd250002011bcd0000402f38800140800bdd162260803c080085901dd8880de01d72c0028081c79f001d4c80085de384007c0835cd100042c8026086c42d000028809a02030401d6080e801002e58861e436b74001c8bf9a400140d12e400160695a000320776140028236cac003c085a3530001a480120802e5b0012f0807203fd5c002a08008e951da288062080163301694c803c08015650058dc80100804fb7006834806608103910000f081700800337096b3080a6022f2c004e08007450b4fa88066080084101adcc800e26a58000040270480032080d1bd00016c80ac0804ccd002b14800802cd8c005a15da98004607d184009cac19dc0140044f9c026208004bd053790822a083541f00005c80300d67cc00300807dcb001d44808417a994001e,
  0xd18e40022dc8d98000808dd18004202446c0018c1e8e40084080109d00395c802208120170000d8803825d79800881771680048057f48003c52a280006c4d0238008c080721900073080b83f5fa001f208001990fdeb48102080080f023988822e0b808c004216fc6802040339f00012080018d08005c900d4f500680800b110ae26c8006080010d898e708006080112d044bdc805405c7a40042080dc0d00455880606f58d80102ab27a4004c0b75040054080560f034b24800e080bb6d00a14880100801e950c60a8803e0400c40016d7ad50003001c6b0000808000e3028040802a066904059a08005fb0116f882040800095080019115ac71003a0800eb9020b8c80060b84d000240801b590c91f8806e032cbc002808019990528b4801201bdf80054030bd0005008000a30800347024b91003a08003fb00ff3c80c2084bc3d0000388076,
  0x2b55280026201d6c002408019a314e79c802a27c6d0004601c9bc002a197730004808002a500a9808060080010708001990120c10018054d50000e08cf22700007c80163e032800440801db3000f408448129150006006a590006e4659ec00b80800f296aab2c81e6080035f08005cb008d1900500efa38004e080771d015664800c0822979000c1c801608004cd003e2880320801855033f8c804e16feb80016080c065003834800608002c5007020802c08002ab0ae0e880c608410a10004c48004043074003808274870000dc80340800e350343ec80ecc1cdec027c04b3a4002e08001610cc330834a080406d001bdc8070080d84d00441c803c08012530aee7c80807357f4008a64c2b000640b362800300800c8903a128801808019a90013f8800c080c3cb001740807808005955a2a90807e337d04007205cf10009c08008a5004e4880480800fb50010f8802408037a30004208002,
  0x80298f01b018800e0512a4000a1485780236080c0370049c4800a08003fb01e64880720538d4002a088f5000080804283000860800a1a2ac4010e08006bb00cc9080840808e79001368841402eb0000180800f4d02bf50801a0809cc10009a4800c0804b1301025c804e8ad528009c0800841001f30802493abe8000408088910008a0801408007130421788058049788003c0d5b7000501473b000c008035090008b080040804e5f01522881321d1894001443b184001808259ff0008b4803c0885b4d00002c80180800eb9100f0c8030062b24005a08fca4b0000508016a57ee400380930f401aa3f7880031608045e30016ec804208000b3934d10806c0803f8b0058688002080009503785c800c0318c400e81ae614009c0806cfd00065481ee080010d01d6488012083064f000124800a8f9640000808002691bebd080040800125073608809c0800737026bb080cc,
  0x74d2580008080011902dfc8801609c6b4005601f600002408104bf0006c88018387aa8004202086c00820804f6303600080080258d0001609f293b00000c805a14b41000800804efb00c050835208184150028a483bc037d6c002e29daf8000808113590007288024080443f0005c08004da2f980002080c989000df4801c080187d00494480ce0800c4117a0e0803608058f9001a44803a23e38000540dec1800120f2394000608000c508007cd0152890066080bfe10001a4804a60aa98009c35dc70016607b1bc000202774000820896a9f00003c800810d234002a08003fd022ee8800a086e9d100003c804a7f267001d2391df4008608001070f748082d008060d900b020806401e82800e455a9700024411be800aa35c84c007860d93c00640479ac00540f885c0044086c67d00008c801801bd340022,
  0x800c771443a8804430e770003606b8f4002e0802e39001c3880020d2424003c165ecc000a08013bb004038800e221c5c001812f52c00100804d2f01193480ae0800095080010f135c31020c080008b02f2a8824603830c02b80843f070001cc808e08002e708d1e08050131980003a08001f30c1fd480260801a6b0770c080100800059080006b52542100120801d89008e8c809c032d24007808015cd003e0480a408003d10226948012082069b00011880460800095102b4c803610d55000e61dbeac0022080b61b0052e08006094dc400240a6554003c08018eb0132cc8014619bbc00d60801693000e408006080050b0434f4801252c89000500254b00052080011952deec80aa399a1801543318f004f40800be9002728802a080116303c53c805e0657a800900807c8b00fa08801e0842aa30000848048093ce4900003c806209be6bf000008804208000f10f3a0481c608024c504bd088018,
  0x8009a90055bc8054080007106222c805c0804a23008a94800608000f1080011b017cf1001cd218a8008c28990000a209f61400c60800eb96d393080e20804b8500bb8c806e099ad00150086294b000050817e3e604c0084080359b00b93480ec420eb4019803b33c013c0fd6bc000608006c5010c2080440803c53000538802a0800373011594805e08000ef094968810408008692af340803a1e1c7400242a717c0048080094d199344802c080034700e134800413a124002c057c5c00160adfd0003803e12000760cd31400326393d000340800c4100160880c80801511042c98818404101004320312e401e00dc68c00020800eb13dba1880120818d730000bc800c0347e4008808023a703069c8050080107300535c803c135614003c080006d08006f104aaed001e2faa3000700812f49000810806c08339a9000258805c0802149001a20801c08000fb0800407034f090078,
  0x33e34005408004bd01a01c801208011811dc8b08036080029301ae2c80120802f4d0006c080380893bf90000d080602f9cb0007c1683d800180803bb70210d880744000002bf8828c32a080571f003844807c08006f72fcfdc80ba023c4000740f20d8023e2e36bc0072080565d015be8803e08002f9126d7c8012793528006603125c006c0814ce700085480520392d0005450dc180036057474002408d1a400d80802b6f00402c802c0453340042083cb3f000098807608003a900af5c80560801a17078c50807c180000d1172588012391584000e14a8c800421277e40040080c7730002c480ae1ac62800fc2b4d0002ba080055720f5f4809008003fd5d395c81720821e830001c8804808054fd01d2c880800903f1b00003880289188e800440e9a200004080016f03a338800608007f70040ec802a22414800125845440012c87810005a,
  0x7e6f801bc080105101a5a083160803085000da480bc060d3c026a587f78021a01ef0c000e365668000c1da680000608e16af000014802806d9d40054122a84001a51501800fa0800265005fdc801e080842300025880300854f53000048802a084cf2b00003c801e080ed590004388008080003b0a292880361f7014006a136128000e02567c00060825a630003d08082080127902d7a4801e18555000780800425156d8080aa44c5c400060804bbb01d360803c0800b03004a18804c080017501725082120c416c0426020f20025e0800cc70fb3fc8024a8f3740058080023b5e62cc800608b0bf700006080420804d830127d480120851ca10002b8801a0801acf10f384801608026c309607880080800f070012f8800a2dc354006008016f900270c80306c7ac400200a2e44002e08006df02a0a8806c0748e0005008009a300b0808130080259d000f608042,
  0x8184002fa03ba9c008a30ccd8003608012df02a05481b84276e400d8082ab530007b4817202482800480800025093eb8803c08028970201c08002080092b003fdc800c080051702e9348006080021d014ac8800c0816ba10003808084086184f00015880c409d71000183b4b400074090f9c1000028800adaa62400262efa0800641b8970000c0802e97050c58802c0814ecf0001c0803a080202d0007d480268fb880003a7a2c8c03020a1ea80132085a5530000748238080020906902482820811d25000ab08038087f0ff00014080460adfac0048463cbc00500ce2240034085bcd500009c801e155160003c085a2800081c2838004e16ec3400c041ddfc00100bd32400380bc04c30000048022039318003250a544007e0800053038168802403f5c000466db8ac0002081273f001030803a05175c0032,
  0x100000b4b4524800e22fa18001c080013d390d80800609cb20500000c803608053ff014598806008008f5002838819266b7b40338081a8a300057481fed0080801c80804c0d009628812a080d4dd000594801a080dda10009e080100868800026a6cbbc001608002230582788002084d9650002d480acc3db3c00068ed82000620801dc50d542480360812e870042108010080ae71009f90801a0800581079354803a080368b00db1880481374a8003026434800740399d0001086e8f00036087fea10000fc80680ebf34022602c7780074105bc000820800d1300cd7480b492406c002a08000ad0e358083380801613006190801203edbc000c02f6b4005411e3f4007204f9a800780959a8001c0800c2501de208072080566b004f1480380802f6f01ecbc810c080410b00ed54802a1eae6000080a1470009a08012af00143480b003856c00be,
  0x8013bb0054688028188dd800301bcb28004808076db0003d880b00db548000606ddec0088100dc4001208002b34128a880840800af1085020887e080193113718c8010230424003609e9b8000e08000df0769fc805a7668880022078fe4001a2c3ed0000a08aa8c00240813a2d001944801a08005cf8d4780808e0bb95c0038082db890006ac802a082016d000460801294cf04001e0801b55001ac0803408036f70017e8800c2d2dc0006603e6f400420800a854a3670800c08011c30015788008080881f00020880780800233174c38803c0803367000fa0827404cd58007a08000a30c812c8036264ae8018408000c504c8f0817070fa30006c16b98800600806221024b3880420804603009e0c81ec30ccac00a802bffc012008391d50001ac801029aaec0030188004002a0337f8000e027584001010ead40024,
  0x10a2d0023e12fe4c02a008296a70000b4808a04b240003c07d2c800240801af313b90080680a1dfdf00001080340804bd9000348800208002512d6fd4804e08627ef0000c88090080061133b068804603f8dc0132080b053000ca8802002ef48004808000c51f314880724ecf7c000c1e2b0c004eb56a900016080986f0005dc81b6083ed490002e8800e08006f10133b480424288d80034414510000208536f500007480240803bb700ed5c80de54d41800186204380004943ad000147c1e48000c08003370232308084087d4e900008880a8080594500093880160800b9302f844801a084b9e90001e88022080c34f0001d480d401de6c006042b5e403d655c68000d835e95000c20800eb7005c5480104d942400360789c000500801e4f013c60800c08173170011688042078244005a0800bdd10c3908030067a3000460800a7f7e7c44800e,
  0x801a6b03d6b0802c02bf78002204908c009ed293f8008e03ceac0024038ed4002004a4d4000c02657c00581631040032ccbde80004a9f1400090021ea0008c35b59802d00800bcb0cda08805401de4003a8080055700cd1081e63e098400220800ac13430e0801e0806b75017d9c807e1712e80054080069d23700080020800a1f01741c80fc080d2a700169c800c45836c001e0a26a93000010803a0801951009a2c800608004810228f0802405d888001a080266902777c801617cec800060800de5006c2480d20e9da80038117188003a06f27c001a081e7930010c08064080033b080046300df0900240830a27000090803608002bd027474803c0800fb31f36d48020081170d0025948022359cb8004208008f501a9dc80320800cf112bf60800408079c90003d880309d354800929e227c004680e548018204088c005a,
  0x8069830019d48132080015d20be48800c080024b00d02085480800b1b57e3f080a001e21000084e098000341341a8000c279f00000e08039a10098cc801006429c000e08000950dded8800a03ccb400e008006fb002914809c080062f003bd48022080529d0030a8805c08003d765aca08018080074f725cf080464c983c004208009f528d46080329b07ec0006080007f02a2b0805208258590001bc80f8080300d000dac802811bfd40008084eb9b000094801608000bf08001190368d1000e051ab40010080006d036b64802a0800e5701c7408026083e8c700015480e4081251d0003048096080138b001600881a80490c001e0801d7b003630801e08001b71ea74c801a2348e0005e08023590006fc805c04d6240012081cc13000298801c6193b0003004a4900002300000567d39c807608033c100060080180800191233df080e6086f875000074800c2ca6f400820801c55007188803801e0280004,
  0x6bbe8400aa511900006a051534006c0850a4002a080008945d50080240800869410c5880140800c7701289080a00801021005af080a8080006d02b8008074080015d08009d900a979026a0801d530869cc80b233efa002285838f0000808021f50011808004080035b013398801437ac5000300800af11b23b0801608004c73b61e4803c080363500f714803c0933ea100000c80422cfd30001808003c703cea084465e763c002e0665e8003c080163929ab408008080022d007d90806405f6e8009c1d55900078137dc000fe080359b0057d4803008003b906becc805407172c0018080461301692480164aeb60001401dc1800b808f8b1900001880140800c9100d8a0800a0800c4139c8648116080015d080032b052721019208000ef050ffc8022080146f0c025880060a9b6c00cc080253d0a9104804a9ae7c00016080061f1e0f6c80aa0808a49000440802408047870005788028089d6910000788066,
  0x8069e500025c801c080267b04331480124b196800020969c4002a0cdcc0001c080b885000438800801d6a80082235824020408001a502427c81084b702c00860e9c90006a03ba8400ea0800e1d02446881f401ea4001f20803085005e9c8064033aa4003c080009508c58c8018080024b09957c800e02a9d000600561b00028080241900f840808c7858d80022086841f000024816a08038e104d5d0800a0803217011db4816217a1c8003208023f3029abc801c080493d000f24803e3668e001500800af302c600800c0803419005908800601d23c003408d623500003c800c087b28d000054803e0813865000160805408006d9004a0881960629ac0012361008021c083de43000510812816912000d808000b329b91081b60806079000c64803a0801e95085110803202bd54000c5e885c0046080092f0673988032030634001c081cc97000294806c,
  0x8005d175f480823a08c7f2100005480c825774c00188ba1d400760804ce101b4e0802608004b11103fc80facaf4a00144082e1c50002b880b601cbdc003c08009a9185c14808225f2f000b0080017508001a30317910028080003d36d80080122556240020080101f21203c8048080838f00829480b4081d64d00052c807004a58c00ce51fa180192080062f00d58c805808622a900003c803c03e4540066080b7cb000e708002085655d000034802403730c0094031554022a4e968803e4080016728d680800a080b6b3001a1c8024080003b08000492b851d00140c7cdc000403204c0054081651300078c805a0800d8b0d8a08806008002336b3148802a08018711dc004800c08002bd00b6ac8002080b82100b7c8801c0804735002e5080500800a99057790801208006110375dc802808008bd0678548080080927d001fc480b49d25cc004867c834010c572f340074517fc4009408000ad0ad7848104,
  0x804bb30003f8806008af9800b408000ad02cb00803a080080f00791480200c5d6401360800509283020801208007c34902e4809233ab380004080067f0100b0800e4d90d400464000003c55fe880080b83a8002a03346c006c3fc49c00dc084470700021c800e0cdc48004008026290026b88014080c905000950802e085634b000264846a4b25000108080125f3892f08186080296f002edc80880802d8900204c8072031f50001a0803d91004f9480280801ecb00105c804208022ed000ac8802a0800bf502625c80080800fad0312f48076080b59900208880683f9ed80064080025751b4008060777e40000e0801e95051a4c804c09d80c00320816325000598827a042c6c01e808017c90031c4801e1c63a80004051ba0006008003972c7720801408264970002a880b804e6a8017c85ef5000100d539000c60f1d0400480802b310427d4804a0335000040,
  0x187358011241fb7400320800aa90026f08034080949f000258802c0801ead014570805808002951ede0080c6b576c400ae08005fb393d0880785afe58007857097803f6080266504c58480500804633000d0480102d1b54005013864c00060307a0002a0800b6f00db0480d0075ef401080800a1f1da48c80eca2713c003c080074f0ad2b4812608047b10466c0804008000951fddc0801474bda800046677d0003e0801d4b0d64e480be080050305cfe881e0a3b6a800fe586e14008e9f3e4001b208009430118c4808808001510a995c80260800b23001f0080ea83d0bc001e08032290972d0801e425ee40042a197b00046122a540090080903b002d6c80d83482c4005429ecd4024e6f001000485aa700000408008bd002598806e644884000a08182830000a8800e687ca4012a496038032a081b57d00012c800e,
  0xf648001880b70d001a24a265c007a080219500c9c8800660a2ac00043a173c0024080007108003a10c842500660804e170014108030080649f006630809008003df018b108012080f8ff001134803804109c001e2e0c40000c0809af3000d48803008098dd001aa8803c067e10005423ab480052092782b000024803c1000035080006b0622d5003c080c30700051c805a26bb60011c087e4610000f88226080299b0b92d4808c08002e3006a0c80460800b93002bc8800655595400a80f303c011a03157801be0802b970036c482ac0b959c002e080846100c828800e080164f02753c801e08161270021a0803c080037301c74880a00800209050868802c262570004c02a01800300800b8d17f8f88030081a34b000438805a04914c00020a948000160801a05001a3480bc04ae540028080026b102c248002b56a48005a2e59ec02700210140052081a957000a50802c,
  0x80006108001a509dea1006a09317eb00000c806608002e734e900801e0802605010af48026136bc8006a0801d210cdb3c8008bc60a400282313b4003c3b597400a286119800120430a40002080026500ad6080120419a4000608001bb00fbf0802a5fdb2400360800be90754f080f40805e39005f5882f40824551000360801a0f3aac0012129338000608317ff0000ac801e031400002e087c5e50000b480120819955000480828a01b85c049e08f87f7000050800c0816d27000b7880a80f2eb8002a0801a21000b84800a0801fe70026a0800c081d5eb001188800e0c8a205000004808e01e0f0002c27a86800125b0a5c00103e9e2c000608024cd00d518801a522e840016026898008c0a021db000010815c088bc07000028807081676800080802753000c588022080085900435c802408000a708001b7020d3d0018080d77b0015248050d33634004e08121a5003fd083e8,
  0x80198100229480400a35e40002081f5e30000a0801201be8c002e08002ab080037300d4a100e663a7b4004e029d980060081753d002ae880ca04365c00cc01c65c00120800c5b01e5b8801a15071c00062c30d8004e080037104567c802a08003a1b65d6880460802141037d7c805a0913380012084fbd300008481fe08009250519a886d8b1b238001408009ad0037c0801c08004b102f80880320800c111c2d3c804e0dc8e80046069384000808473f500028c80160396c00002081925900013c8012044408000c03b300001e0be2ac002a031b10003008ed5bd000010809408006f7cdbf1880440aa26000880813dc9000150805608008830df3cc8046d22f58000c0800c5f002a0080260800fe90a33f48064382674002a1c2918001e0800e3b057b64801a080ca730006e8805a7fb9d4002a0801b250541a0805e03036c018e08033470004788654,
  0x6c0e1c001829e0d4013e51d4880014060b6000245f14b80066080002508000fb06764d001c0801ac900381c800298d4100058080345503c42080203d892000709a638000c0080107b035100818c080357100c28880c6b3e6bc051ec6d160001603b2a40012073e3000140802033008c48800606716c004e08000650ef300803029a9a0001208101bd00013c8046081ccd5000090803844b2800040124b000074412988000a08001a305f96480140801a2d007354802408002650083cc801e080ddf50046788028038ce80012099c3df00000c8086063788030408000a304995080300800cf70060f0801443b1b8002a080b087001f34802e1f9668003c08002c5397560806214113400462c0af0004a08860c007e0801d7d003ec0817e080043f00bcac81e85e34bc00d866166c023e08042890009a88048080621701e078804a,
  0x800b570495b480120802d9d000de0802ab4b274002402835c000208014b7068200801e0840df5000184801c9ea00c00660cf24000380367d0013008127d3000630806c0812445001ab8819e5db1fc024c60cd4403360800071165798815c0802add005160800203be6400100800509003c3c80080c288400480800be908c4ec80186783640024019fb4002a0804bd9012eb0801c08000ad1123f8801408004450b8ab0805808000650800655057481003808180e50026f080420804f0900175c802202362800080800ec30813388006312c9400340800bb9004fec804a616fd0000a0827cbb000114808c08085a900f56c809a0b21d000e6751e7c066c08000bf01d5e480c40800aa90054b4804a08003f5080052f004671001c85fae8000207cb4c006c080020b277f048028023b2c00780f3e1c000e080892d0005e0802404ffd800a0080c18b00016880cc99fa800006,
  0x80025107c2e4800208000df047a6880dc0802905013fb08012042ccc006008009f500419480263ba680000a08054eb0147548006080142f003420801a05ab84003a01c8a8014040ebf804ce08018d11e592c83e80801c450036b4800c08028bd0038dc80360800d550036788020d7ba6800a80812d910023f8800a083932f00005480383a856c000a0800e3b0061e08014080300d04b5a8802401b8f0000a080947b000e4c8032080079f001fb880220804d05013bcc804e080538f00c048801e08525950002c480020841fbd00008880420802a4f03cab4800408001df0800277008b8d0060435774001e0539d0008a080035f03d9ec800c08001e7080076d00d6ed00f2080065b0b2d80801c2c64d8024801ba18013e2e9bac011e085b0004aa080f6cb00018c800608606eb00006080206a0360001e64614400541fe8a4000608d2083000050806c999218000c336f80003608094690007dc8028,
  0x8e9f000dc139428003e559394003a3dee28003c06a7d0001e26b5cc00360810b610003d8803e02d23c000a09c6180032167da400dc9ecb5c031a08009350559e8824a08001b702145c80aeb04c780048080062b0120488002080024b02adf4806001ac3c004008abd090000248002045820001c08001c900a8a8801a0804c330003bc80cc0800d550033ec806617f29000820801e7100f3cc806003933c00cc01fb3c0008076564001c06bf94008a11e45800d40398f0000a0804955001194801e0806221001860806808000df37e9d080a0092f100164036bc8018a080722f01905c81d6080647500f278825202d10c00f60477c8001008003135625488012080079f00224480140e3d74000608005d501e980807c080034700742880062a0f5400740806c77008e1c802a0801d350121c080643b4dc80006,
  0x8020e301594c8592b340c000120884a9300006c8020080228700d69c802208161d7002598803803b12800120800f6751dc34802e0ff46800240b20200030080004f287280806008001bb3fe4c0808008016f9005740801c08001e700f34880140801d390919608072c0163c0010086299500003c80440822a1b000bb480280808bf7002a24813209c7e000740801a51147c8880040803023000750800808000ad952460801624c3fc003205b690001e04d564004e08046030003c88006083aa1700007c80180800a63004cc4801602925000e606b70400364d8808008438275000de087904005808013f300738c80980800233115cfc8168054e6c01a41a36a401de30c1e0008c080092f002cd880345a4320002619f924003479fa4c00620801bf7142d78807c309e70001208179fb0003cc801408007c382d8fc8058080017500fb04808c0800257a5ee8480c6,
  0x809413000f6080023da74c000a08071c30001f88042a4c70c0126080876b0043c8816403331000b40800a750039f8808408000490bd64080162cdf54001208002ef0068708006286cec002072057400220f16e0000e53831c00061d39f80030080230901a038808808004cf108d68802c16a8700010adab70001e080235300b79c801a08037a90090208018082a4ed00007080e2080031d00b2bc808a0828aa70000a8806e08018e5006eec8268078e9400e6080078d1d02a084ec0800a3940ca98805213428c001e0800bcb01b288802c03c9d0001c08000e544a798803c080230b003120801445ae28008a080b683007c24802a0800ae71081d0800a097d9ef00002480d80864dff000264801e08013f90182d08054080052f0afbd8800810000134692688028080043f035e088066080685d00231c802a08011c326d4388108080013900c708800e08645310000a48030080010f115f6c808a037c180132,
  0x35c94c004e080a2890058c880320c9c76b00000480242e20040042080504500def88016080013d07299c802a1cf758006e036a64009c77c0cc00160e4ca80008215d6800ae311b0c0028083972d00017480ea6fb4d8038a080975d0009fc8072080e4eb004d4080f60807b55000c848126080004920644880a208192b5000e4c80680d77c40028080c4d3000a5c800608079d9000d98802c08004cf00afc0801808002090f2050800408003f1009fa8800c37adf0000804e320003a080006542606c803e374f50003a0943ec700003c812e0800aed07f5e0802a0801615000e8c82162054600048050d7000180813d2d0000e0804c08001913de9d8806202dc7400060d6d48029a080062b37bbe483d2080e90b004660804c7f93c80030080006d0d8dc880120aa334002a080028d013770806c08002a5b22528801808749800120805d6500237c80ba0809ef90001b08018,
  0x8029a10136dc8016080207d01363880060232d4000c08034c9000ec4802612a2080018257c78005808006851414c88008080d4b1000518803608013f302f4dc8016080009d05c5b0801e0a654dd00000c800e08002830105388040080373f0004c880421688f4006e08010f149d58881060801db701a1e4804a04cd9804a252263c04040c508c00466ff4200060045120009e46e2d400281d348400420804c2d0012f080020800a7f20e9b4801e08017f300ac3080281800005a203008026081efc100022c800401e894004246e5b8000202245c00300770a4000a097830001808000df06a0808024080b08d0079c8807a08001cd00c79c80820803f650021c0800208002e32138b480161121100018080a8fd00966080500308c0004601df1c0020083cb410003ac80160873f67000048803807de58000a7abcec003c030ce400ec08001b10145848010,
  0x800ddb275ab080040899fb50000a8801e080d9b5001074801a08024d9000e38800a04dbd400c60800a6109f468804808002096ca09880809ff278000408003df0066008062080b7cb00062c8052081d0710002288026083fd930002bc805e0804ffd00189084f4080556f00170881c008033a301eac8800c084054300033080020800ffd002e3c801808000a30800265098fb500100803991016e0c80245672dc004841abdc000218f0e0006088f72000400803263046f208024080033b00e2688020024ea80016089ed55000024815e14ef70002e20628c003c0801da5008cdc808c0abfa4007842a70c001e098738001e0800283080058100e7a5007c080043f00c27c801a08001750631f0808208018a7000a1480724c7118002617051c003408072fd000534803008010fd0109d480f801d164062208002d701e780804e19128c022808d33c100003c8200029cb4002408014b109ffa4800a0805cc9000c788002,
  0xbc990000412aed80020080017f0227a88082901434000e08045ef00ec08803408000712184008062081f97b00007c80060800925015610803a072a5c0026108010005a3104fc00300901da900003480240800d3d7c0f3c809648b5880012029164003c080bf71000314802a044738040616c92c027e0800fa7001990800c43982800060800d8d07e644804001c1ac005078dcac00d00801b731825148026080f44b0008c0800a080045dcb57dc801e0801e8905e290805408016450390488054080413b003060802a080637f000294805c0300c4001208001cf00bd108048ac6760002808b2d75000030801206776401ce12f99001380803f9103a620835603bf2c014a080a0750007a0804008006c5c3216080441195b80028080e1bf000ca8802a08002a1183d44800808001190a1d4c80120293c0005402ace801fe0803a51002a0481720800cfb019f088044,
  0x80033700f3fc80e00833a8d0008248054080e6950016248046080220f003eb8800e20de14000c02effc0022251130005a14a7d4002a08003fb00b9288048069af80026080125307d21c8280080021d199efc80683f03ac0028083888700024c804228eb2800083a0c18005a080264b03c0c48040082be5f00006c85a2030b20007c080098901f2a88024090a200024080017b062868800209a064002408000ef3519048006080062f06bb40804c585a98005c6062f000340800ed100d9c880cc0800773026b50804808010f120d960803c20de8800f8b1d688005207a72400626e8eb000a2080008307d5dc80483b0b34004208059b30096e8802e0a567e900000c80080807ef1005a7480120809b930011a880360801c3d0012c4804e08011ef0035e0803c33f35800a0080024b08002bd03ffa9013e080085102eb6c82dc08029a70057248228080183b002fc4802c080028d47c47c801e,
  0x1c0d8000a01cdc4000c409b24001e080039703b970802601f8f40016080009708003ad027ee90020080016f299698806a0813a03000534801e080011b07b0a8800e080137b002df4804c15a41c000615bad8016e08001fd22b1a482880e0b2c00380801d390036d48030080feb3000274800a08040db00d6c8801a0841bb5000194827002138c03485beb84016808108b30001dc806c0be6cc000a6a3038000c060120000808002f5014690805808002516986a08018080199301341080440801517031678800a08000a306479480080801733006b148034083b39f00038480780800e5903f084804808006f1010c448006b569b00020635470002808007b5013b00800e05118400220801a930c76208078083b1fd00015080ec3a3538020408052c700613082aa6dd73c02ba08025310478d8800a0803cf700506480a80801dc500ad94804a08001f708002ab02e87100069470e4000401d6340030,
  0x315e400f608000ef035d0080360d5d1400560800cfb001e68803c080025fa235b08088966f600030080009d075000814c09e2569000008820e080078b09702c8162060c1804b008000c702a588802c089206b0000b08006082591f000094803602b85800820800175024ccc80420870259000030803c0802db501162880264f46e400461e49800042cd1b2c000205ead800364d068c009a1bdd88001408000b529d550800608006f113817c804208013f300abe0801c08001330e4498802a03c03c001431bfdc002a0815869000478801e0a18dc002a02a6c800420800b991655bc806604577800d0080085d07fff883ce10f2c4022c084d78b0003fc80200c75f85000004803c029e4c002a4b330800cc08001911fd4808018080036d083e10802a082fa59000284805406860c005e08049d3000a68800808019cf003458812604afd4004e0803c530049608024,
  0x6bdf001e2080bb2700019c806008b01c001e08043af00053080241602c80042030ebc001608591c50000488050081c79f001148803008001d303ac78805206d47c005a06cba00092080130711ed2c8040086030d00027c800879039c0016080005372f3c08002029794008209f648001e0f32ac003c038d5400120764a000066658ec00241e956400420808945000d98803208058f100c4f4805a01d510010e08079ff00071c8552083909100025081aa080035f0524e48046080026500d9508042083fac900057c803008384970000e480c6080245f030660804a232f64000a080a31f007188801a0f8c8c0028057954001e076ae8000ec2a8b4001c08000c753a4d4801409acfc0114ca9f34005e0803b5900b808801201da240002d8f4d00016080139d00536480060888741000078801e08034ff002db4800c0804cf1008bbc803c,
  0x80046918e3b88002080035f2d32748012080115f07a4e08078089f683000050803c08000e3010dd8801e0804d9b0008fc803a26776800180800e590be218806e080169f16a764801e08747dd000040805802d2d00050080026508003590106d10004080afb70001c880260800185019ebc801c0a81ec00080802b2700817c80540806db100364480480800aab00193480c408032ad0062ac802c08001c900e054810e08000a7078f2082380223b0039e080013905818480180822627000074800a0801bd7085170804254f8c40098080035b07231c812608042f10123d0809c0801d7d024428805e2c96640006080096b00375080ea063b040006080326f05feb080c821d7c00046080189d00b874801e08023530029b8801e08000117f2e348066080011904b1b0800c08031f70009a8808008072550003f880780217d80006080433900074c8006090f700082080072700579c801208011f53c86e8805c07b010004624b784004a500bf00610,
  0x695ba80042080026b0b77cc8294080024b027d24816e08084830010a080040306480042080179b17f25c80eaba9600005651254c002431b9ec003c8c7724003a02b620006807d93000a604ad2400600800241b86e3c8074090a24001808004c103155c8118c68cdc008a0815ee90002b8802a05754c0008088274005208000a33ad8208038788890001608003d10058bc81980800551004344800c14eddc003e0801e2f02b780811ec9d1dc00180213b4014033895401303802bc03a80811d310014c48006080017fdb1de880180461880012080020903188480029a418000240800a39005cf8805a0800b111be19480969bdf98001808334270004588024080019102f120800a0800e5718aa4c8032090d7bb000028801808ceef1000068803c0814add0004c0803c0805b67000ea8805e080017b7beafc823a08003131510c881bc08002a51a7120806c,
  0x7871d4006c0866bf500023c8060080015d0800397012d6d0024083066100044c801c6b4654005a08022bd000c48800c1b6840011c080377f016d388024033f40001c082b8af000b28800c02337000bc081cab3000098808e0f51cc014c0800db700b5dc8178085ec510000fc80840801ec5019794800c03a4c40032081451b0001708030080177b02233080400809ebd000f3080060814afb000744800e05fea80060080bf4d002008800a0c7e84003c080114500e2a48582080008b080010749dce90084080018d0b1150802a080c6f10019d4808a0800da3003e2880380a09a0b000008801808002b314a60880100802029028908806808011a5001058802a09046e900004c801809cebc039a3ac140002c080a9390009288010080013700e1788030080292100dba88020310f88001c08067e500b67080360802a4f000aa4809e42b1e800360801997002cbc80306e3c54004208003970c4f2880b41e66b000100777300044,
  0xab6f0000208048ef03523c80280803dc1000f3c801208024d7001ed880b62080b4001c029d0c0092893330024a54827405480807685003eb4807015504c003208000c708000fb0edc5900e408d36a5000020802e0424d40002080328d098bc080720839c9d00007c806a03388800720ac53c0036080d7b1007668800c080d6e1002ee080140805ae5003958803c0801115005000809403070800143d4090000c235e38001e0801af315226480520800ffd073008800c0809f770003608144080474b007548800e0800dc706ae5c80ee27f7e0008a30b37c00b00a039c0366170ba000cc0b9e18002e05955c005a0800d8d1ec0d8803c17a6c0008a0802f6f001f44804408176b90001f480280802ff9004d1c80f008004cd1d64248012080549d000630803c04204800200801c3d1c9418803c08003a902c560816051f1e0000808003d702f71080580f9960003e,
  0xa1724001e0802ec10393a88012080e8ed0003e480020800b3f67ac208004038958002c08bbff9000040800608060df003e5c800608027e30083f880043bd5a0003c084b2cf000198800610aa24009c03c474002c0812afd0037c4801c04341c003c080068500b154809c10e4bc001a08001bb0097f0800a0d959c0092096b18001c080b875001c80802a0806a07005424800808015b50b630c8088096937300000c803645a7a0001e1d076c001a080157d01dff08114023938001c67ff50009043e2d0001408005e700ba388028080010d01039881880ae988013e08007e1011f54801c08001f7299604851c034614011c0fab740006063de8000410f050001a09104c000c080ed55000e9c80540803fcd0013fc802e8bc0e0004408403cf00005880240389b0003a08103cd0019ec80d44b6ed4000a0815605001f2080fe08001150d6f84800a,
  0xa303ef00000c80da080026906c778812c08053410006e08016080974300351c80240800e8f04f89c805c08016d300503c800c11b3fc0082080d6ed001458806c080020b13e0c0802009fe8001ce0801159017e0c81140804bd90213a480400aece4000e080166f2c9560801008023b1006000800608042f10034bc808a62676000480800277080050900b311006604e0240104081f9f900007c8006080019100ba5085920800c0b00212480380801bc50010f4800cab5c6c000c09dd4400040e7c24003c1bdb0c002408000a30800115042ef5003608011e70015d8805602721400fa01f57800420891c8b00003c804e0800fd1095fe88050081f303000358802e4e1f8c00600a5ec4002a7eba48006008004190056e8805a0809d2d002784806e07638800520806d4f0006cc8084045e1c002a0800b7b22a748802c07ac00010802777002100c6a7000e4d8d7480036231a0c064c,
  0x4af5c0001e29c734000c080062b002c74805a0822f8000a01e03c002a08006170800737003271003864dce00036d56154016008000351d333481d606107800d80800cf10a46c88066080064d009b9c801002c58c0066d902600048085fe25000030830c08005650033d8803008058a300c558803c9c91e0000204f51c00240800e6b0a5ebc8006316fb8003c08002c50292d0806a08009a901ca348026080c575001510800a080a2a9007b54801a0493d8006c08217f9000130804c041928025a0801faf000d0c84303a9e6c004e07ea680008086c78002a08025f704d56c801608013bb3168a880121c46ac004a292a80001e0824acf000124802808001b7b49d14801808011ef24eed48056080280d000b7880b80800061080028705e4b9009804062800fa080478704419c801e0248880054019f2000360801e2b1472348056082ec31000218801208016f700337482bc,
  0x8004fd61ad60803c22ecd8000e110f2c00120803103016508802a08024850019c480a20800241039e3080300801e2500679081fc0822091000078804e4ff05c00540e0a54011408204fb000594814023da9c0066080042702a440801e30aafc001808013430cef8c8178080006d2637fc803e9043e80006163814002e08000a308001f701ae8100500800709006b6083520823e210003cc80140836fc50000bc802e1e92b800080ad2d800223ab1ec000c1c476c0026085543900010080340800455011778800e04ecd400a2080f74f000c088054080244106517080540893ec500003880e2acea74039667e16800300800d85006f18800853697800160ad91c00a4080149f023984805419f7b400ac0c3dd40002080263f001f30802808016e10af74080268771840108033b8400040800955003f9c81b0080836f00f474803c556464002a080146f0fae908038,
  0x8012b52908488082080d42f0039b4819a099bc41000020808202061c01401098a4002e0801ec1001d40803c07aa780060080015107b048807a0f05bc017e08003350f51a8813207083c00444c4f5c0064da46540390c2a54c00682bf94c00068bae48000408003f5007aa0800e080efc50017b480460815593000d08807808003ad00b9b8805a0804897000e64805c08000610800083036845003482cdac0008d7198c000c08000a3019c34806608004438fa40080400800137026b8080ce08005a77a78248054d222fc0034080046303f4bc813a08065ad0022a081c815455001540800c610621d88020353fd80064080ca390004e08074080314b0081c8802208129e30004148078080156b00546c8006080ba7f0004c880240800061080007f0415b100148e89b8003002edc800300800aed01cf4880544e18a000f46a81080278091d80300002880340803f0d018720805a0973aa700000c8006,
  0x30b92803960800095086de480b4028d3400622f9a80002e6e2764000e08000ad022af8802a0d8644002a08007512c5ae0800a0804aef00057c80080800cb9001fcc802ab6e0d8001c08003010a3c508018033d80006ed315640118079344002c04903c00480801fe10058fc80960834aab0000a082346f8a28000a75b424007e0802ecd0047b8800803cd58003466d5f00062087ed4001008008cb0036e480180802ff5006b4c80381a5394006c080110b002adc820a0ab100007608012fd0d925480ba5cfbe0005a080b93900018c805c3b5c7c00a0027984000e0801e49154388803a7e524402a8081fae3000254805829a93c004a6afd50006003ad90000a08002e706a554800208077d5000448803402a630001e08009050099e4807e080bdcd0065b880140800653084cb080220803bb9012d74801e0c7950002c,
  0x4f9d54004003042c006208001cf00ac40804c0823a2f000e2880180838c090000d880f6600ffc002c07f4bc003c0eeb1c006a080e9800686b6d5800d00cb868000208026c306803c800a154fe0000209b444000a08079910001f8808a06cd44001e422a7800380de90803ba4cfcb4018c0803a5b00449c835408371410000dc80280800d0f04a0c4800c0806bdb005ed480a8a018740050afd50c004880486c00160645c000120803be300086480083d2b74009a08e2a8005a65913c0030080062300696c800c08000e908008dd014db500600802ce3000a1480300802f7505b4ac8036126660003208009e300578c80460802afb002f108026b29f6c001208019511cc9c080cc080061102d32880240800377ae5860819008007d3034140823a08136b100033c812813ef04004e16b32000829ff15c006c046b540156,
  0x803455006048802c080093500224080280848f310004508024080048b0a47d8803c08079b1000570803c08014b12d83588024080009508000a3ade171000c0801367002628809c08004e10263a0800274e94c00541505ec005864ea5c0030082856d000744802a01dfd0001408006170c7238807e031d24000604fd60028e082d77500007481961db45800ec08002f5281a40800c080142f002e48801008004555d72d8802a0801949021a5c8030061b9c009008004fd00d98c801a0807063004780801008000ef772e60800e08c900d00001c80060802f81012388809a08004a9131a8480360cfca802d6080c0130021b4800e0808f4b0001d0800a08370c70000cc8066080c7c1000330800e080113907a14c8046c05ce8000c083d07300069080026c22cc0064431e5c00a20812eb3003f6080e6080c197003d3482100800463272c44819201b250031627bff40032081debd0009808030080098f004b20802a0800649015e2c8024,
  0xd97f4005008019b5002554802408070ff0025e4802804bb7c003208007eb0b900080520805527004b6c807a039278021c08518e1000070804608009f5026b2c804a5ead500334cfb6580036080089f01b3fc803e13fac0009011ab60037c6b122800260800a310097fc8052080adf5000e88802a0800dff027054807e082386d0008588014081dad10003408010080035915a9e0801e08016330d5a8c8008094c54001c33435c0012432078005a1882a4003c48e184000e080052700d7b080a80800043080033b05d3e1401e08180d700017c806422680c0030a0c28401dc0805e3100a17480ea0800b470096b0822808002650e81208030080d9b50007c0808803b4f0001e80dd8c013208002b301aa90801208031f705ee6c807acada2802b204a9fc0180c502fc00100800a8501d7cc802a083a2b500066080060a0e3c00060860d39000048803008018a700a7288048,
  0x80060d0056dc801e0800d5501165880064fa2a4006c2c8f2c00a40275d400f00994040006080bfad002bd0809a0bb4dc044c23353c038e08008db0049388030cd4268004e051c540038af50ec0022080302300076880140958a13000010800c0469d8001e08329ed00017c805e030b40001e19d01c0026431618006a37f23c00140803cbf00338c800a496e18005c0801387020ad080222c66c4000608101590010e0802a08089ff000a5c807e0805c4d0007b0805c08222550001b8805808000fb08001fd0f4579003e4a4a0c006c0873565000044802208002a500d590800c1c6c0800e00802dc5010598868a08050b7001ce4805808001cd07cfec830259a970002208047bf000cfc800e3f9eb000040800529002bc8806208012370190b48004081eae5000ccc805608003c700415080041411980012080015d080056501ed75005a0802185146d90801222f0740018,
  0x8063c100d994801c85e474004208004c18713c880124c911c0032372950004608061930009b4801408000a708001b116921d001e08004cd0d9240801209331400340817299000c54808408001850740648080a2fdcc001c080c51b0001a4803e080927d0001e8802e08000a308002390a761d00380800c95128654803a85dd78001e7c4d3c00383f923c005408e1e6b00001c80523fa44000386f9910005408014e30097588012404b6401ce09cfaf5000008823e080421901b11480d419391c001e080229108ad1880c0333328001c053d90000e080dd170004e4803a0800b6f0aecc0810408000e30384e882be13b7fc0114096c31b00001480c0080410b02b0b480162c2fc800365eed74002a0800a679c2d18801e080821500d6ec803c0800d811d72348054080229f014a24800808002dd0848d48006080062f003cb080180375800010081631f000ae0802c08002330dcb0880480802875006da8800a,
  0x80040901f50c807a08005cbb2c3c080124304740010154ecc001a080201b004088803008012af001058805e12416400080800fb50f11bc8004080247d01dc1c80060800503009c18803008028d9012618806808016bd0027b880a2081ffa50008ec803608002f50180f880ac08055a90289b0803c08001b108007b500ca090018a53948000e080dae90011d4801042623400420406c806ec35d11001560bbbbc0012081b13d000ac080701bca20001a0845a4300008c801ea1fef00064197418000e3d5a9c00b408000590800089029435001008002b38e93ec80547c3a64005a080015d0113b8800804955800340802f41092eb0806c08381d100028880080801003006478801c080588d00693080540803db502c5f8801a080141b033c4480960e64b80046081e46100008480482b19340036030000001a095788900001480040800b1106105c804a2e4350067676f8fc016a080c0b3000130807e,
  0x8001fd019de08030080f4030002808036080037150bcdc8046080075704b5588044080051b312b00801c16ae68001220775c0018c5d93c007e587e9800900802f4503e1d8803208170ab0005248034080704f012a8c80860802a2f03478080a60d2da405640800d0f00af2c83f60b6e80002c028718000a13f494000201ba10003a087bb410000248026080017b6dee30801208052bb00846480248fdafc004e08012230012b880160800449080050900510d0026218870003002aa300004146ad80032a4d374002eb22e88000e01c96400101109040032080425b0014c880300fff5800e8d972680096080663b000ce4812c084726f00038480022bbcb000102d1a700032081f849000214800c126c7c0090080050300784482d64b21980036bab0a404ae0800e3500d1a08024082d1370000a88068080cf4d000278804605f28c0024,
  0x803085001eb4806208003710800493006321000608c25610000448010080139d0016bc80320800eb1048fd0800c0800b99286c18810026c8680038345b7800061b1a5c00961ed070000408279d10000d88114b77aa0007a0f0b24000608060bb0032e080340804e35019a28806605655c00080701fc001218e588000c0245e00030039a00006008a4bcf0000408028080100f0017d0804a04f324000408012df005c7c8084080392500504c80123443e800600990d9900001880180805a29000c78808a0294b4002a080623b0072f080d22d8f6402e4080011b08003fd01ff9d02e608012731284a8803c05232000060800293184d0480180284dc00960809145000af8810e04bf6c026620d07000a008006d90a4c70802006469000120df2c40064080066500df8c800e040838006c080c433000190800408001c9023c88802c08023b1006a30800a084372100024c800e,
  0x810f5b00049c80786f467c0094731424000e0802a4f00adf081c83fac60000a190ca4002a080205f001e78804e0566ac00c00c0abc012c080051504ecb4803e0af24f9000008802e0a86cc00960591c0001a08007eb058f3c805e02b7d00074081fb800a809d8d51000008825e08004c70085548004b44a34000c08005fb8268e480240b0c3400c808070ab003b9c81380814c450004cc8060d649a4001608cb9dd000078803e0b6c0c004803b2fc02702f6054002a074c48005a0800a7f00600480160803c0d0171488006080128f00390c8002080025f02505880226c4dac004a0807fc9000800807c0815967000738802a080652f0123b4801e08000b308000ef0c81a9003c0b160000182442f000541b50880032b431fc02760481880058032a78047408001c904bb4080960801cb701485c800c082643d00039c801e084c1110000c0804e,
  0x80051700e3f0801204d9cc00300856c2100019c800608055b70008e08028080103d108390801408083e70088e880220807a23000c9c800c027dbc00545323a4005a08018c1000db080c62810ac03123261c0008c26c9a8003408050c90102c082c04a6a4000fa35b62c0056066ee0000c8427e80088081d98d0001f8800c08012230036608054081165d0001088008066f280024080010d20ac20802a080029300ff64803608b1e00012081df1b0007ac803c1144fc001608001cf00d008809608125f50005c4800808002ab024e2481201a629c003a0801433031c08807a3190fc001c088bf6900002480b6080055d01a9f0806c08019b50069b8821c08021af0040c0802808008718790f08002081f5c100071c801e08003fb011990803a0805dd700075c800c0223bc00960800b29001608801e56ebcc001806f444000e11f47000040801b3b0f1b48803c0800c1100e1308206,
  0x800335023470800a01e6fc000608001cd00eeb0801e16826400380264a4002e20659800260801aff003acc800a08003471802e8801808006491168088020080df5b0011788004091d10000c080144d000bb8806c08000e3080010705e2c1000c08013933c5208806608013ff00591c801e080163905dea080440801619025a0880deb3c9fc003410f05c00b0080065bafeb14801c0803d910005f4800c08004bd6c078c8026080b165002b28802a080aed100080c800401cadc004e0dc980002a0b9ebc0072029d18003808002b3008668806005def800a8081417d001e988004080095fafe540807e13e42c001808078d3003a4480120804b1f00069080203631d0003408040910054a880c608002e75d76ec864808023bf053c6481b2042598000a080011b26580c809e0815d45000968803cad2a80001c0234d80018081dd61000dc880440802a6500a57080a20822ac000ab007180044,
  0x8049d300d6d88040080047f003258805a0f3bac00260809d15000a48800608001e700884c805e027780001e9dab140006088bc1500013880780230580006045b3400080872adb00002c801c08010bb37b0cc801808007c90055a480120802b970554a0802408004932cc4a880840800761032af08096080033b01818c81b87216540022080060d00fed0800e01f9c400a2080027700e290810808021c7096b0080180816a750019d081720843a1d000114800608a5bd700006080241641a8016a080562f000f1c80dc0a99ec00f22e9ef80006346c640018724154004c7a7f24003c02010c002a0888873000048801a0801b7f013454807005150400300ac20c003608007f704eac8800c08002bdc8caf0805073e67000289c83a0002c0803ee10012588066aa0564014e11c520017003c40000a208004077360b480a8081136500031c86f01d3d1c00ae,
  0x2f504c009a0800409064f08800637f70400180800a7504260c806240c388001e773ddc000a08001150293888014080161b0aded0802a08018710eb69c805208010fd1a8098806c0b59e0009e080f3770001048040063ffc003008084470009b4805606cb6800fa08492670000cc803201e1c00016080222500279c809834402401f0050b7402f0080016f080041b01958d0388085469d000054805408008c3002514803603b28000023efaa4006c08076db01beec80be1b4c3800080a08980016080786d0137ac802a04a568002408001a30800347023af1000e08c2d2300001c80ee080008b08000b50501a9000c0806b93001bc0804a4bc94c005e083b09f00009080440800bcf003548805a080025100646480e4080095500b924803608222a7000f808076080cb53000384802004ab9405340800c5f17ad9480d608042f101e6c0808c0807d1d000bf8810808000df0bbe288048080148d003ff8800abcf0c40056,
  0x2de26800ea080026508004c70112a500f80802875035024806c080649f008e94804007698c003c08029f301220481aa08016d92bd130812e0a985c02a605aa7801f2148dd4000c0800b2900bfa48054080186700e8fc801c080067f179dcc804e04dc10000808000e908001eb061e210016081be8f001c5c805a045240000c083ae4d000048804877938800680541480006090fe97000044809c0b3204018608006d30060b880e4296e300018169c0000100872a000961dbf7400202c04d4003003f92c005e09b386300001880b40806f11000810802a083b3b90000cc804210d448000208bca37000044808208000e9080018501d311001a3c539c004c08018b91434fc804e0858285000138806c0807c81000690812c70c0380488021bd8029e08003d705957480c66e98e00068ad0ff00012587d34000c02470400060801af300c86880780b9648001e,
  0x440b300006082d349000a04801010000710eb6a4811a0d7fd000bc040718000c070360007008000250c6000c13a0832d010004cc839c08062530002fc801e081f633000568817a16c2a4016c0412a400600817d730000b480c608011630c0600804808001d35c3550802a89d054004818bb8c001203fbe8005001fa08000c08003730251b0800a08019510067ec80780803b2d00375c802608348670000e0802e26162400540800f5300114c80087e539c001e0424f000520806efb003fcc810208001c1054a38848809daa8004ebcfeb40004080154333c2ac8020088861300011c81200800f0d0020cc803003a78c003427870c00740801a2d0017a480220224400084073f680018dae8a8000e0800239080035903a415003068d404004006a044002c0b3edc00540f9d54002e08000470500d0801e0807f190005f4807a080e8070002808064,
  0x368fa00050046b8000047d2578007e080629b001a94807e044e800044212dc800221e402c00140d06b4000a082cc8d0009a8810408059f300f1f0807e0f97dc003608504bb00009880580803dbb021c788020033da800060858dc900007480e204c93800c610b354057608000250800259139c5100201ebc5000e8083d5430000c0801201fc7400660800d8b029490802408000590adb38c16a080204d0024648010333594000e23b718000a0801e8f001d9480142df0ac001201e668001cb870a0009008020770552c08008027650001c5adab8000c08002b3022ce080180d335000f65148fc000c080083f0049a4801a080089b00a298802e08372a90000e480180801c13001ecc800246a48800fc080b6a5003f50802a080092b00230c802414bb94004e06fc38008208004bd2b797c8002085e2230001908004142128002c,
  0xd97d8003c08006f130f43080040801edd00bb3880363c96e4001831c7c40020255284000a04f2780032082d4f90001248094099dec0092050c680082381504030208008ef033c808136c739ec002a08008db2001c0800e08004556fd19c801e636298001c08000e302ddb080c81080200046086c3190000e480d8dd8a64011c080dda1001b74807e08001cd01a9b0802208011a700762c81e00805989000804801e47a4b0000c08016f7039d38800e62a04c008403505c002808002cf01953c804a0800e9500c770801e1f8a6c00e4072364003c5f4e9c005808009890e05ec80960437880338080107903519882da04d94c01beb565f800044c13700074089329b0000288034096180000c080fa6d0015a8801408001071432c080a62adb54006e0327f800044466d00006080025160156c80082182c4006a,
  0x16b0ec002ad28cf000120802c3506b26c809c080745d000454801c0639cc00602898540090072684012008003010766ec802c080035b0524bc806a01a130067e0800d2b00807c808435b50c0078095156b00000c80080918dd700001c80060801bef00526080420802d4300c07c806c13294c001e0800119080047f01edb900347e5a600014080221b004bf8800a0f6174007408e088b000014804808040b7027a6480300834b2300006480a8043e5c00041007dc00562ceb28000c0816a89000230806c08013eb035cd8809a080059318029480a2097f20002c0844ff900024880340800c5b0023a0804a082d0610000ac817a0800fe900281880dc0a1b20016a01e044004205c8280064100001d0924008072080be2500024c81ee8c1740019008075eb00e220805405230800140a2b77f000010810608973270000548074080281301af2c8018080106900d52c802822ce54001a,
  0x31afc0096b648c000700c35a0001464aca8001e16a4a4003c48fbd4004e0a36a6b0000088072081aeab0000f48076080064123c9b8800c08003c700e28080c6080d8cd000564803c080025f098f9480d201abf801220800a3d1980d482286d9a5401f608008c300b808800808013ff0c5c7880a0080033b005a18804408000e301fb8080340d35d8004e080085d0986348018080a301000ccc8036021ae00060080170f164be080f60810c87000bf4800c0803a6d000c9c8038b08354004273076800300461480016080023b159324820c08009a30192dc80100801b47003684804a08101f5002470815a083975500009c83440810dcb000334818ad5858000cc0816711000918801408006550d10c080160801e2f08190c806625c9f800080801ef700e58880ee0800bb70024b480a228000039684a8c02c06a0c00060080dd87000c80800a4da0e4002a03b5980002080bcab0003148018,
  0x80062302482c80280800f47161d3c80d2023f7000a808009ef0088e080020802c17002a8c80340804a0f0026dc80240800bfb06bbd480f8082060f00013480422a37d800040806f0d004ad08036081b2570001d4801e080013901534880660800b2d03144c81b8023684002e08008230ca350800e080541101c24c85a0282a54019e91db48001602394c001e0478b00020080064d005bf08034057708001e0800d2d00ed0c800603fc000020086a40004c9d3518003608006cd00282c8078081a245001d048012084467b00007880120801c4b0059ac802008000ad035174805e10eeb800440800029074000805a30cb74002a021b1800401e9f48003e137d74003c04eebc00fc0bf044036408003dfac6674807a4ae510002e0800511008a2481bc475f4401520ae718009408001bb017970806e080229d000c8c80460800a1316e19880240800a3906df80804a,
  0x358f3c0024080958f000824809001febc001805d91401020800185032050802a08206f90001b4842c06c28c0162339160000a080f02f00081c80a801d7b4000808001bb025954801e08005b320d9108028037320004a080010f0e3c44800408090e9003c84802a080a1ed0004b08032080060722a45c807608000b3080021d1699e100600809b1d000f6080b00b2fc0002208115450001d4813407d194002e12c108002008003cb005168801c080003b08005a704314100388cfe7000100b8bf0008c0800067080011922c65901ce0800ae7254a148052080025f08003a901540900b0028028001608070570007748006082db390000c0800214ddcc002825173c006208019ed025b38803408025cd004ec080f86dbb30050a15ba5c0180080009d08002410831a500700800a7f07ae5c801e08d69ff00006080060800d79001e3c801e0801fe7002aa880304f0ab8005408190fd000090811608017f5018a24801e6e4bc800a2,
  0x80594501ab98812c0806b2700138081a408024cb02d378829a914afc005a08004fd022770803244e3ac00d20803a1500df18801878d0b8000c08158b100020080421d877400666d4cb00016a20f3c009e080238f019ec8800c596d100028445860000802b270000c30f6b8001c0800089132480804808068ed000990805a3b4fb400140800779547d6c813204ca90019808009e3005f80811208008f510fb24800c098e4400aa0800b29001b7080a8082549900086080fa0314f4031808007eb03210c800808065530037c4801c0801f7501b6fc805c08002b300babc8030084fe950001f4807607eff002c605fe34002e05f058006e0b3ad40004080036d0d5a7480ecd0d86400d2c8bc78000a082477b00024c8006049188000c020310000c08001df038cb8804e0802b5500162c806c080033509a70480440800e4b040c94804808d2fc0030,
  0x8005f3537be0800c080de29000128803c0801591002650800a09cec400023279c8002208cfbd1000084803c080244d005814803808009a3002a34804016b72c000e0812b69001430802a080127d03fb6c80a6082f35d0000f08090027b70001230921c0006654240001e2069340002080001d08001bb0f4601406c0802333000928801601be7c01880834f1300007480e408345d100008c83be3c9708005043493800960802683000b6c80be083b47d00012080180495300038080017f46c64080160800b29016ecc806803c70400420801f0f087dc080c6d229e4000a0800377011be0802a03456c00480c294c000208001cd06cec8802802a168001a05407400fc0b9f0c70000048010080a3a500023480aa0b0f480060d8f0f8001008001191c50488050080766300ac58802a08037ab00295c80060d71f8002e080e7f1000144805a0808a770004c88132080021d0112ec81ce,
  0x266a8006a0801ad70c09fc802408142b1000114806081225c00261bf19000221169dc008a3f568802fc08008e10d6580809c852d4803f0424c28004608000c103b49c80fc047e14000208054df013820801c8c1a6800960803dab001d4c800ec63920001c08013f303ef8880841330e0000808010e703ae70805808450b90001e0800e0f0df4000a29b6b00036080047f014c3480780c16a4001835c3dc004801afc4004a055a8000060cb108d000004802408003fb003ebc8034080089f026ae4802a01d8b0003c082905d00010880080800083034bb88006030dc400220800359004cf880ba03de0c00b4080bc0300098483ba0805c33004008801a06095c057c080b4c10023bc804c080252701c6bc8018193ecc00200802fed002c448012080560b0021b0803a08dd70b00003c80360800427019830801408a17ad00005880180800c2f0de118800c,
  0x800f0d01f528800408015c5004800802611362c003436f24c005608002f903bda0801002e98000380801c8d008e30801e02919400360d61680010ca8ac8001e03d20c008a3a5eb8001a0800f4724811c801002fdb401680801f4900102c8068ceeb340018d79d4c00c003e13401360800049080022303ed79015c096990002a081b2db00030c803008000d30160748086181fd0006c08a0e3500002880ae084b70700025480240800bf500bb6c80120801ec5003a9080420809ca30001fc807e08005d13e1a7083de080c8950024f4807208005030044f0800a08002dd04632c8030080663101bd748006080312d04e6f0800e085836900007c80760803637032d4880804e3988004609c922500000c808c5fc5fc028e06c62801ea5164bc002646a618002808002510be758803e08003b3d6dce480280354cc001a73a3c8010006a57800380803a130008988048,
  0x8001df009f2480bc088d7af00002c800616feb00060082808d000190805e07f77c005408014b7163a948036334380005a08008ad164d6c8026050c80000408010870036488090103ff8004a338ce401240801583032de48206783f1001200800e170df390818a080013d02e4ac803009cbf400608b16ac0246081c90024c2f21e80020080e7d70001188046d4d6cc002a3139f8001a646c24001e0204e8000408d3c000260808bf7002b34804601dbc8003e0808a190040e4801635b5c0031497e7180030020378001e08005d50062d48004aeeb44002c72c1f4000c2c4cdc007c02aec40176080015d08007d300c02100340377580008080876b015508802e082e54006eae9e9001c207e4e4006a082100d000168817a21012c01c811fcf40042090510003c08004d55cdbb88008,
  0x800fa30011648132b6c760002c080335b00d85880521c689c000e0e0f6800040800d8725e6c0800c08188270001f8801a08131990001cc802a066460008a2d3ebc012690a1c002e20c240400a808001f30124e4800a08025e10146b8805c081e515000860802e94ef24001e089c19f0000d88024080161512870080263639dc00120859d0000460f1680014085b331000160801c08010791c05d8800808000d31d7568802209d054900000c803c080b83900108c8012120b580042082f69b0007ec806608000651cb94880200820b5d000778819209a2a6300001c81f0619a04003c0804ccd0009248200080048b004a5481d42d40c400224d6dc0003837181000040806c5f000468803c0829c5f00009080d2080128f13ca1c80140800e8f0043ac8010080018d00a9ec800e5b6e38001c1f7e50004808ce8000260b0ce4006a0803c2902af6080480800071029a90801e,
  0x8010790b9e3c800c095ca400165b02a800a2080030104aea48030081237f0004a48102080035f02526080f0080002908000ad06aa410062080eb4000408000650a70ac80da08066c50141408012080032b026aec80540ac604000c08308b90004b48076080b903008b5080324a644400340803191011fdc800e0806c190090b8803c0812cbf0005b0805a4b8254025003602400e605a7d00310026a90001a080013901ff54803032839400060806a8d0048b0801e51e74c00280800a8b3aee4c805a541dd0000e04f214000a08003b33b9dc0809208001670beb8c806a080028d17572880bc72ccb00004425178003076d65801b20b88d400720801a23016d6080100801529109b0080305c71200066115cbc002c0c03e6700000480ca08bedad00007880bc080346d0657b0832e3dd2d400260800b290591288064080026b008700803c1fc818004a08000a308001330f845d0058,
  0x80017b9f57188020b84a68001208024d900123480ac0b7684021c33b004005c0323e4002e08085fd0002d0802c2f0a3800c465d6f0003602ada40026301fa800b405453000ba0800985007a9c8136524eb000865370f400820829411000a80802008000e3106b40800a08000c1045954803808051a70002bc806606d6d0003408006490026b883f2361cfc0088c833f40020082a48500077c809c0800449468c9480f608004e101193080101d1870002a01b6b40002080edc5001048803a01ae74000c080569b0068dc807e083862f0000f081ca081bc13000584802208023ad00b058805033f3c800060800b110052b480549bb72c006670955800a0080107311c4a880b401a55000560800481021c14808e08009d900310881881ad4780244082b72f000570804a08002ef332b848064080005905bac482ac084a1bb000054800c08000b508001df12459d002c,
  0x5319b0003c08072fd002fc880fa081819d0003cc800e7a6f78002402e88000a80800bc3001eb082ce080269b0050dc809e074848014e044a540042342228006601d40c0018b28984000e080210d02d02082a4080094fb02848816e0800551317a5480320f11a80018030f28003c0227b0002208022ed02406c8018b277b4006e08001c902cae0800a0823dcd000e7c802605834000360803f4101c20480b20800a610a81508062080033b46580c800c0798bc007805fe0402bc080260500168c80780801da70c018c806219ebc8012c0808f53001720800403c0a80080080037108005c900cc590060b2cb28011819b70800140815b890002008040296880002a8a1764005608010a3001b8080be0831fbd00021c803e4c617800a608001f70acd4c8018269004004408006df00332c803608002ab00d89882bc080224b00246080aa1456dc006a,
  0x80244300e9b0802e08030790006cc803208003710237d0805a096147d000014805e1d2d40006806863000160803f91003444803206662000040e479800120420e400c6080023305abb8803c97d1f00032375f8c003c56930c00181a8b94002e0800025080033b1a48e9003677bc2c00b40431f40072c358b0000c08001615d6678832c08000a704d7e082f8080030520c6708120113550005a0800e2f10818c8032b4e4e8002808083cb0035e8807a2108bc0030081799500231480721ba7300036086378d00009480a608005d50800653002c59003c0b742000740fc1e8003a080136d0e1f84803c01e714003e080e323000eb080186916a000b80802135024d5081be03dda400720803b030011f0801e08099cd002734800a08001d3049f80803205ffa4000408000490aa2ec805a08013570326a0806609d5fc00e4159dec003c080014b0a752c8002,
  0x11ab1c0006080dfb5000ca880cc08141d90009c0800608001f70800293018aed005a08000ef1da600802008004eb00e540801e0ffc74002e0213a800a2080d0ab00506480120800bb7063cc0807a08002cf0054c483b818c7a4001a082b980004143820015c080010d054b2880440800065221560807c080014b08001510c277900480804bf100658881860800a6f01cca4804208010bb00dea8804ec3327c008c080016108a2cc800acd1100002c0823b2d000928801c080025733ccf0c09808006bb0041c08010080026b00bca080fe0800ce55ff15c80c00ad5940040080010701e51c8002081292f00082080185aa9f000b43ab29802f2080295d00d86c80380805b4b027b2c826802b50c005c080007f1272c4807e03df7000420804f49004514800a08001b704efd880080800cb30014088024203ec0001e089974001008008a54708d48054080015b2d4b0c82cc080017b01063480120800c83004900803460cee80014,
  0x9459430000248048080012504a4fc800cd6b27c006e085c1f1000038801215ffa4013e080374f00806880b40803b45001e808118080011b06d17080fe0804ecd00200c8330057ab400ea8b19e000d008000b3080057703c7810080185980000637b854004c073104002a03b148003008009e35e12f8800e33f6ec000608002a1016300805e08000f137c77c808a283d7000427b25ec00380808d5f00f5fc804c08000653aa64c80180800059080014b7beff5003c0a781ad00000c804e0557a00014080f86f0000f88154080094d0046b081920464dc00c208066070020688202054c24003e080aac900878880b20800d3d31a5a4804215b880005a040134000c080033d2b8aa4804877f8a4009608002a103a488801422c970002e02f4b40158080100329d6f4806c0800f4f001cfc803c080949f0032b482be145508003008003d1683468804e080013303249480360267700016,
  0x543b4000e023af80016e08004d5a51d2c802808001b1075f3c802a081219f003c00804e080132d0031a482c034085c0010da592c000c0800fad001eb48072080076d020ec88036040c44007808004cf01518c801a0800577006b18803c0379400102080856300b09c802808000ef080051b014c4d004208190f7000468802a08005ad011724807a0805957015ce080160800a310bc76c806c080048b00938480300318e4003c080384b03d644804456c4a400280808d0d001bb4802a39505800080801369002848805208007139ca89c8096084e3e3000348803c080024b320dc0801e081b07700012c823c080166f0145fc801e530590001c08a267d00007880500801ec1001bf8801804010800ba06886c000c089c69d0000c48006080143b3ad3508004b375e80002080b5d50013dc807296b9c0006035780001de0800b2900449480420393c0004808001fd0257108008080023b0a60a0800608000b306b0148004,
  0x2bf28c004e080eed50028588040075c480008af34a8001824aa78004e230ffc00240801f4900dbd4802a062cf000366813ec001008007c30ef664800e0a2541f00000880185b25d8016e05c86c00940828697000a5c8020080d2b3008cfc800a080176301686080bc0802afb000628808e080285d0710dc8026080006708001af09df01022e08de04700001482bc08068ff0007bc8008026a7c0022b619d8009863ea88017a0802627002e3c806c0801499028ba480ca08002d77c24f880060801a1100681c804208016e501de68803c11ab400060080010d080044901c98101080800047034410802c5eeba800100a6b4800626285dc00780802141000a0480be08006796559f8801a078364004616c9380050089fd8001e1c49140018d8b49400300803e290192bc82a608142610002b081562849d400641e468c001808000fb00ff9c80180802443000fcc801e,
  0x4f31c001213d750005e08014b700993c803c73e7d4003826b814004c05d6fc00e612e888000ac5a63c0036124a280020237508000a0895cdd00003c8080080049d50e3ac80705f076c003eb02e28019209404c02f81de65c039e04f538000408007cd008c40801808012cd001dd0805a080022300a41c808408044f9001374801408000d305c7c4803c08000710800617034abd002a0aaae0004602c7b4003e0cd14800300809de700f5488064080044f28eb1080805398f00004080d829004068802408004a346992080260875d49000124800a034680004a0805c7700052c80c0019f9c0036081693f0002008072080187d00270481060424b0014408003130ebd2883f608020ff00a0d482600801565150464809426cb8c0114048264004e4aceb0000208031b102c654800a15ff78000613680c000e0817c950001308006,
  0xdde6bc001e26dff00036082d2a7000c0c802a080001708000831148110066080109d0020f48024243b1c000c91c29c00b4080153d0340bc803c08001cf02952c8050080007f056b1c801e35dc98003a021e64005a0877e0015e081040b0024148078a754d400181d86c40034233f94001221c0a800240805d170029708006269c04009c080093501359c80320b1a5800cc08072f50005b086789318400070080385f07c020802408001c903f108800cc24c00000e080c0190002248022080137b04cda0801e395244000c34353c0018080026907fd94801e081282d0002a0800e08038470006ac803408005950c8154802c08045ef00c034804e02ef88022e7e4ec400c01b06f40058084c21300003c80180705cc007e080d2f1000690803c03e508001e06a98c001208003e502fbf880060807e910001d4809c08002ef83d024804e080038f0b27888002,
  0x1fd1c007a0802d07070760805e08043250053dc806008003c747b40481d631b2f80064080092badb830811606b3d4009a08f37001aa244c5c00f205f39802ce020d6c0018050dcc001e08000df055290802a08044d7002fdc8008080017b02c0e48066074de000fa21d74c000e08068d1003670800c081e3d7000b18804e05552c001e84e060002401fd080082081704100009c80060c127800300800f950079988036080010f0744cc8362082bf69000298812c08000a307bce080220801fb500126c802a13bb5800900c2b380014080001f107800800c080038f0079b880220820a650001d4801e080033b0e0298803201a83c00280adcac001e080032b0c2b988006456c6c0020082090f00022c83d20801613004088825220872400280addfc0006341c280020080bbf7000818802e0800fa7001aac800c080049325d0648012142bf00042,
  0x11863800b05c5e88005a095ecc00043a443c011c18ea8c0222080566b000520821c0dc628008408052130339a0803a15e7cc00420802605009738802c08028d90024b0800a747474002a08002ab05b428803c055f50004e080033d00665480d20241b0000c0804c1500bec880200800dcd0d1c48808e0802077154ca4807e080058f198480807a08043af0011748070080e747000a5c80d2080074f001ea8809e06d214007808007d30c15a4806408001c191037480064762f800380aa0a80018081ca690008f880425b1efc022cc1005c015c9e8e840072080023b331110801401b608012008081df010b0881da08050290058cc81aa08087b30002808016023484000c0fa32c000e0819ab7000a60800c28e448005809b050500001880a20800509108e34800c02cd54002a03c5e8000e33457c003c3c84a400360f1228006a,
  0xc411000482884800020080018501fe4080e401b698013808484df00032883c008012d10026f8834e0ee41400100f804c00420802ae3000d98802a278304001e057168009c4e288000540801163003eb8800c06924000180801bbf1b3570807a08057050093bc80340800c2f0330fc803001ec6c0030081e4c000e07c888000c0807b5f0004c0803602bc1c00280d8e4c001a0812c01000170800a078eac00ae0ae1e001be08134350008bc84660800a99cad98881760805dd700c4e48028080247900a64480060803c8502e3b0802c080f8ef003118801c02ff40001a7c138c005208000ad080010f1208b900480813f55000e58804408002570480d0801e080a8550009ec80340d5b1c00e608085510048208030080011b066800804e033244001012f99c00141d77dc0012022478002e080049300711c80ae0863f070000c08038080041b022d5081cc,
  0x26c9d00060080150b03d1d0802604f444002408003b90daa44801e19f6c0006a113eec04aa08180ef0002b881bead89b4001e08002ab1f5fe08018080771d01a47080d208004c708009250035b5001c2c3fdc00aa34630000a80471d000668d1264003001cf8400040803581003a4480360e0d90001a12c9f40010052bfc005a0801a110055c8803207a42c0052080007f08001bb023401003e08006a30085948022031bc00074080a74d000188800408001c90ad730836608002f9010e54838aad463001dc08035ef002a0880660800d0f008b1c80280801b6b001b9c801e08028970150608020080da1d0003e0801e02be8c002e04747800260fe17c000608341950006d0806c08006f10024f8803a08001c90a9a4c802c4baa840022138c4800d40818707000aa08070080af7500144080140800a97004a688028775db80080080f02f000cf8800a05535c0012,
  0x8fdf2100004c80720817dc100085080520881fd700017480300b32740006199200003c08105f10011b8803e08c9799000064810696ed00018685e054001e2c854802b811edb802281afdd800e602f594001224a438000602ec240088085584001808e344001e080ebb7000a8080386823100030082179f00013080d8083a85f00040080a0080368b0014408008080064708ffb08066d96bac00120ba1400120080028d2915808072080013d037c3480d0080120d04146c80920803f59003848802223211c0024080009d05856c80380dc93c005e0845be9000060827803e7100084080a31f0029a881aa1adadc015a08047dd00ebe08038dd8d30002a0804a5d000494806a0836fd90004c8823008003df023908805e0808ad100108c806c03d2fc000e0800a7f0033f8809408023530009f08020164930002410000e902f4b8803a080017f01da6c8042,
  0x391540106085728003203d5a4001e080062f01484880040871867000030803c099295b00001880085265b800167d06dc001e0802cef03330080385aa7300046048e7c000e0800c8903348880581857d800920813db300082c80107e4f4400122b8e10003c08001df3f4188804e056a54006c080ee8100015c802a40e930003021b7f0000c86152805a80e942800060860d1300003480102afbac002a0800665056fe8800208004a3005d44807208008f50292a0804c080642100277880900806ee3000738804808003df005118806c083f5b30000c0800e080052931e8748070081ab7900147c8006ad2938000c081ea9d0011a0801a5e4cec002208007eb01f7b88020080325d000538807eda9e04004e29f47000100d257000740902cb30000288046081d7890007448084cff7bc00800802c87037dd480c04617bc004808157030000f48018,
  0xa7ffc016c08273f500008481b0046794001e0800115042b58808035979800d80dec280004072b40008c080380b060e38800c08003ad00857080220bd2c4010408028bd002c14802e08009ef3ea8288186089471d00003c80b60bae9000a8080013d074ea080d00800281009300808c0800f290017d88034ca0f80002608001e747320c803c0860dbd0000448016080055d0188d0806c4455a8004a081d7bb00083c803006924400f408000ad0da34c811c0800859080fbc8018031f6400be562f6800b02a768802580800ae5060aa881f608002394e7cbc80020425a8000a0ddc4c003844d4fc006a0800935030d20806808000e30800137020bd10028080008352308080780800b9904497081580299600058189390003608002ab046134801a03e8f0005a0800b5177e2dc802a0856b802588ec9a801ce98d2d400ba175598000a080760f00111c8008,
  0x39dcd4002408007bb07b024802609d7c800fc0800985001b20802e08018671eb5a480a210aa0000060800ed50043748018080640100dc2c80205a00ac006a01c6b00020235310004608002235a0ad4806208011f5064960806404f8a8004822096800a8080133700e4488030080002b0c12a88056080005908002e70b399d006037042400120807680064080025900aa40821c0813753000138827808004810039f8823e262a94000e2920000042140b34000a01f6c8003c05f61000cc08006a3080ce8806e52bf7400280d3fd4001e080654d0089108024057c78004a081f8fd0006ac805a080067f00c520802a4ab67c0076082a335000060801e08000b562d954808408001250170ac800801d9ec00480800773c6956c803c080119b005b7c808208077590056408002080460900043c801e080155f18c980803a07b1ec001e0800c91526890801401b328019e,
  0x8002cf00a434803008096ef0019bc802a37b1e0005008008bd2a6a00803a02205c001e080a2b300141080240802e2d044ce8800608006a300b66480180801afb0afb6c801a0800293853198801c080b8af0011a080249397c80386080122306fa7c82e20801ff3001d68809a080139d01260c80268559f8002a0806f61001e2c8046080078d007248804e0802ff5041ab4801e0800e5d07779080ae1bebd4001a08007cd6d49808034031b48003202f81c00ee080074f001e78800c080013308001af0258c1009602ca5400380800a6304dc5c804208003590cf86080540fd9d800345bc6b0000c08011152f7618803e1b203c010c08006fb00410481ac080630d0004c48192081af650000e8801c178950006c734d48001e0803e0500246c8042028f38009e0577ac038402d9bc00a847b4a40174080061f3652848012081607f00291880166e3f6400420800fb50063a880540ef22000ba,
  0xcac2c700000480ae562c1800041a415001b008069d3012e10874c080233500ca78806c304760002a0835a950001dc8028082fd170000e48012080049d06ee38803c08002ef216420800e0bfe2fd000004800a5852d000420800f5900a9ec803608000a3080022d0907810032269e6c00100801ab10014dc800c66b67c001e31588800240278a000200f6fe00018080059900a2508072b196d40060080478901b8e48006a549c00004080015b0164e8802c1287e000602fa3e000f40808f6500775880a408001190ab910865aac46840060020c0c010c08001fd008acc80061532e80050080163d0029d88004081906100009080420a87fab00000c800c07d67c00148bc66c000c080aa390066c48034082f85d0000fc813a37469800520800139080085100e1b5000c080160f00615c8002082bdb1000c88806c080277f050c608058080166f004470805a1af4b4004e019f200006,
  0x80164f01769c809a10f08000805675800186080357707b9648286087c2a70000d8804a0a20ac04fe08037df019618801e58f37c00120ea23800180bbec800820800a8b0ec1cc805c08458e1000044803a0800cb901bf48803008000e308001cf1ba0f9006c08000b308002ab0821a1000c0802d89003408800e08000490800053660125003c0801b59052ff48072080161300349080406c0ab0003009f330003608000ef144b7c80245f9e5c001e0e7180011a086c9050000fc83fc0acdf5900000c825a081bd5100176081a20818bdd000ffc80060473d0000e05ac74001e08003976f3ab8804e0eee94001e9d8460003a0801c090064ec805c0ad00c003c199fc4005e086940000e63386c000a080074b0050d0800e08002f9080065b007a750016080384b00a2188018d2d2d8005a080009508003fb01b715002c2f4e4400060800527006700805e6cdb24001a0e89f000360c29b40048,
  0x1a8b00054080103d033c18810808006f76db40880c24558c4000a08002930a83c08012080028d0125ac800208002390112e8807e14770400180800c6d0db89c802a0804ffd000a5880fa0807b3700093c80080ce80c004e08016a90db03880f00800db71524f8800408048e5000ed08024080013d2403d88002080020b008324807020d39c0042080001d080050b142da1005008000670544c080220800f171e61d4800e0268600022024e940008080c17b000adc81fc0800cb3001a3482121e791004a808003290a37a0801807059000307124d0000c08000d310cd588008081169f0043e8808e08004eb00612c802c0271f4000a080d15d000120800e08002950e67348088cd0fec0006b2e888000808015170095f8802a1c7a4c004208005b3028dc08034080018d080019901387900060836e9900009c801e08016ed09909080542a8e08005cae8dd0001e70d8940042080055702fe908004151248001a,
  0x80e1c1005a1480720523d0002408005bf16e568800c08004c10a12d0801c08802d9000078804e0406ec004a030838000608294dd00007c804608014cb0063f08036080020900e9f4803c08059db0003248030317f7c00020801a8904fd68805a080006b0450ac8028080ab0b0008c480600800a9f0472ec80360803ae1031c3880e408003b91989308264d85328049e08178bb00276c806814582c001e080667d008bc0800408007f707e43880501cb488001203747400644905fc0002254438001608868190000548014124a0c00064f521800ae080993b0071e481a208082f10003d880440be0a00018ac0cd000120873c4001008092c3004b9c807e1c4190002c0800ab50b5aa8800a0802f27014a6c802c0837da5000404808a08001b1013c18801e08128dd0014b4808e0804a1d032b80807e8dbf7c00380800dbd00313c856208001bb00f390806c08000ad16c7b8804414f6500070,
  0x85240f000030803008000d363a830800e08053ff000d9482a408022e109fe34808409b706d00000c801a080ee21000110802a08b54c002202c7a800382129380004080010f02a3c08024080007f080009503d519002c0973b0f0000208058080d823005850822808e3bab000060807808012410364b0844a47928c005a08016330018a8801a268ed4003605d338000608052db00d964806608023e300f5f080d24b83540084085ea270002a4801e578ba8005a1ff294000a0802bf9001d40815c0801855001158802c080f2690010708024058a9800040800527883c20807e079dc400543d90bc000806259c0064084dca50000548062080049d004a60800c053ed8001008184150000a88014080008b036d408024447c98005e088884f00002481f44bff94031c10893c0032080029500ffe880060800a670088cc805e42afb0014007b79000e2044304020c080243d0296848060,
  0x53181c002c080003d0c9db4800608053950009b080460800e8702a9548072c51b4000c2189c4c002210c3080026025f1c000a0818d8b000bb8802c080050b0052c08006080005902d244824608092bf003748807e527a340324080095f0094948016045e28002408114c50000f08098080035f00f040803a081bd790014dc8012284c280002080010d08001c9033af5000a08000833cd4d080ea0801f0100609c8024080013304239c805a08057d1000b40800e04a3fc00100f210c000c08077e10008c4805a080286700103880027094740108080ae610003c48220075c6c000c0804e67018f84801a0801615002e18803abf4054048e0803a6d0008c8809a08073c1009bac801a080410b0006208028080085f0800907001c5100bcb85068001c0800c31007da080844d2b480002029f0c0030039304006c47467c006c08f0eb1000034801006267c00305a95dc001e47ac78003c,
  0x1e6f0007a080016f0111f481b40804d9b00288c803c08000e312f6248066091d12500003082225867dc00360800a131305c0803802aeb000b808124bd000c6080320800a970eb37c8058080024b00e6dc807208001af015918806c080020b14f13081c20803517009da48120080039701c41c8036080139101eba080800811c770002208024caba1800361add54000c0800101080010d00fa7d002408004271fbbfc80a208012470016b8804208512bd000214805a080bd95000430800c08069a300048880ea0801cf3097c0480fa0db570038c0806887001a48803401a610000e080ce470004cc8036080ada5007fd8800c0c97900010080259f011490808a08015250073ec800c08001010800241060e650072080795d0011a080320802b3300ccf48006080df3700037080125b8df400040800fd9442944802a08009c703fab08042083e4ad0005dc803008020c5000b4c8048026dcc003e031dc0048408001e70800851008bc90122afe52c000468ca84006c,
  0x80039707a648823411ce900072088b8bb00002c801608001f3034da0808a0803b03001584801a8543d801da080017b01be5c8070373c8c000c080224b002b8c80c6b6fb20004a080671900ce6c803608002950587608010080064d003780800e29a6ec00462cca78000e0c949c03b802b4dc0006080222512a5c080620844f29000034801681cdb0001808005ab038460803cbc9f28009606e8ec00b4090b54700002481dc611aac000408046030007a4804e091596900004880624f1a8c008402b454001608002392151c080141feda800e20841aa900003c806868dc1c0198bdc1ac003c066a4c002841e1f4005603fc2000100375c0006c0800049600288805a0800101019c148008428bb4005480435c024008000c108000e906118500e408021130021c4802401e70c000408009230a4874802c1c06dc0060d8ea44005e,
  0x45032400800803d2100698c801c080002507a2a48056080009708002510360d10010646ef0002c081d80f0001d8800608007cd0b426c800c0837b0100034c801208001f70073f0801e08002f564ee84808e0b0ef8006208041350244dc800c081fb3d001094802424742401961abba802f408021c7006540809008047230007e0801a02a1fc0012c7752800240f8b0000420800ac100319c80160980100038096e20000a0804fff00114c816220833800f8d99748012c080008b029a40805208002a112f89480200813bd1000124801c01d27400600206dc003865762c00a808002335fba24807e080032b004b3880460803a3100375c8050a1acdc00820802351008dd8808c8e96a0000c08001379bf52881060801c2b08462481ce084e68b00036080540cdab8005c08011272ec340806c0806e450002d880881302a800f608088ed0057e4800c3649a40044097cac005a,
  0x283a94000808030cb00dbac801c08007bb00bf7c80080800d0304bdf4801e35cb70006408000b314d3a8809c0d599000f8bd3ac00028087caf5000150800608008ef008454803608003130120d8801a08003f540aa7c8052080146f0027608062080013d0800359013e650006080312d015ad080781bea2000060800e75024a04806c077b5404c075f50401ee20a4a00046152bbc003e0656f800480804c0f006a4880060394b4008e044ca0001408013ed000c58805204f9ec004e52519800080802a97045b1880060878bcb00004c801c080015d0523a4800208000d3068c2080940800125080049d0205c900a808039bf0216d8802c080228700ec30803c186ff8002408001d312ceb080dc080032b7627f88030746fb804080806e7b0008e8808a0afaf4010e080085f0bca1880840852f003680854cdf00016080840801931023788801801a2b800040803b230082208080080d2110008208016,
  0x871c0800620af2dc003a080139f000f00800e08022750018948006383128005408172810002b0803a08014a1001ac4831808d742f00005480260806b0f00cd40804e08001612b38748048080038f08901480120875623000050801c0800e9b0097388020080066511aaa8800c463d20001cdd0658000e6b8054003c184f6c014a8eea0001de1076040024080156700735c808608489af00007081060802417001b0c800e08005db688b58802e08006d3075dbc805608012410044c080040800551017118c01a0802b4f006f7c800a2c6cd000c669a2b4001e01f398009c08000f1080048b047f71002434cb78011c0806b27000a7080060800a3101faa4803046070c002a0837dbf000050802808008c30090608014129508001c0802c2302cb80800ed9f78c013208000250b480081800805aa300290082380800035080041908a93101b2080201d0269ec80f608001bb008840814e07148400d82286fc0018,
  0x116fe400e2075030003c08000b30d9e18801202b9ec00420801093003a5080680b992000362c3dac017a08001c10f58c080b810000437fd07080ec081e5bf0007a8801c0800623150fc0809c0469c800a4081f6cd0004c083f60447f4001008041cb00782480060fd788001e05405400b409ee0ad00000c8030080f21b00330c806c52e234006808212a10008cc8018348ed40004672cfc005a022ad000120801a93000dd4801e4803f00068098cb87000020800a1b73ec001808004a904983c801a080076d00c908821608027b3002714817e13e840000e15c26c00401ef7d4000608158c3000a0880121105ec001e12f438000c0d7a600074080080f003368801c0800101487980802a0801391000b7c801e139110004e0800827023ea485c40800a990065dc80aa7b2f48003608289cf00041c800c08001cf1084fc80280803b7b0299648036,
  0x8945b500008c80128ba398002ab2f69c00cc08001bb1f66e4837e21a9a0055e0805ed90025b4802408b086300005c800c08033d3003c1480160a6ed80062080694f000244801c0424ec0024080529301eb4c80249308dc00200802eb1033c8c800a01c2d8000c080094900de60801e08011a53bde64805a081a7d30005d080122f81c400060816bf10000c0802a080007f08000a73ea9cd001208022850016388006080020905438480061e4290001e080127900e3948014080006166c40c802a0800fd90019e8808a080044faf5794800405a174002609a18ad00001080ac08045d9002bf880060805c4b00549c800e08019db0473f0808803de0001f8261b70053a0800cb504395c80ce0802ba9001a0080060802f4b00c1dc807804ce4c0018080a53500058480540954f4001608000d3225000803808006a3c9a630804662bb3c0026b5bc08000c86b0a000462cabdc007208488d10001b0806e,
  0x13ffac001e0800aab014ff880fa0801247014ea480560800e7104ab4880480264f8000a03b4fc004a34f79000300800175059b90803a0800eef41669480a4772214000a0800cc7001980801804bbd00162080c325000684803e076b5000a808009e300c7408102a688e400700801159001434812e17cf80004c286608008008001910fda18800c080961f007a30807c080015b28bcd8855a08044590070c480720922d4f000040800408002814fe4c88032080022d01d74c8046080254b01ecd88038080006508000a7038b290070080011903310880184b8118000e080553d01d1a480642dac5c001e080025f011ad880060801e8f05c9648030035544005a080224f031158813424cca000180800199024e30802e08025b100099c8008c0e474000608028db000b0880180839db700018880480804a5d0337e8801208023e300658c80de0800a9f075f58803408067510016508014080170f19ee08801208069df00bb1c803c,
  0xca738c006a29eab80018080066506d008801a080b01b00016c800a0552f000323b7d8400d808000ef015dc4800a1172b8003608003d712380480320800abd500a0880100801e07001d88800c886ce00006080972b0005348032c7ac5000fa1c49940024082bc090005ac800e02f99800de03b68c02ce080a243000180830e0ed3640018080022300bce4804c08015972beef4800e1fc180002e16e8c4004823714400b404c0d40008080031d0288d4804602337000b601e01c00880800065080059504e325003ca53e7c002407cf14001a081c5910000a0805a0f116c00280804d810004ec80680805a5b0020a48046081165100084080c208c5ae500007c804062d3b40020792b8c0058080013d07b21c802608004cd020f8081120830dc03600801c4500b6f480201ce79c0298080098f001ca4808c0807a4001001c5fc0098,
  0x801e17000f6c832a08097370003008276080a585001d7c80380945a8d000014802a3a98d0001e0802ec307ed048012080cf0001e2368c4004e080078b04e308800c0f8c000048080025f008030801c0237a80026080b201006134802408027c1007c1c811e6817f8001206ef7c00420864da10000c0800e080a09d000fbc801823f054000a0801fa5004260810e0800fe92615ac82ee08002d701ac8884860800ce301ded4805c0233ec0016041ce800142eb25000548367f800100801b3b02f448801402d3e00024442a780034080056501e9f080020800665335c8c80360801297019c40801e3c496c009607d3f800ae0800a311b4fb4815ac6c9a8001a080062320314c801eaec50800461852bc002608011e7027080801208004ff0800577003995000a0800c11001338804808000e308ec6880480a009800ba0327e406200a042c00e8080045500e7548044,
  0x80035900b4c8805208004190ba09c80de08006fd0092e880242b6ec000180800eb91bc63080ae0828f5b000204802a080074f0c2a60808c0fbf18001c080262904cad0804a0801229012b3c80340ad1e40054cf8004006e0827b2100059080640800d4f023c2880cc0814b0005c08009d919fe288030080127d003298801602fb8c0054164db402ea05c4d0008814f82000bc08005fb03f9388196d83fe401aca2fe7400769c4578008c0800fb5032aa0805e030dd4006e080143b014a88801e422d7400b807b0b400c020448c00a40c6766f0000048006077998000a087276900003c80020411b0000c3fe768003c2973a000042328180020080cad9000208803a08029470008c4801e08001f3a27b18820a08005c900927c81440811f59000bc4816408018d10421e480300a44ec00160f3e580002080574d02681c805808004cd080050900594d0018,
  0x273c540084941a9c005008001f374dc04816c4afe1400060802ccb000ca88026261fdc000c9bd3f4000c080074b007eac803c24a29403be0802cdb00151880360801aa7044e5c800608000830800107a5e2e1000e080194506d07c800406f60c0038039b74006c52640c008801d07c02840a7d4c000a0800095054c4880020814899000394800a080006108001f7050f7100380800029173e0081062c8c5c00029117b000d2579e0c01980803ff1001ebc808e1e72000012a63c5c005c083924004c0b267400360803e57000de0800e9c44bc003429787c005001b97c005886ac6c004805489400360801c33009450806e0c3844015c080020b080037300b59d034879f6dc001608033f100db00806808008710837b08016084374500003c802c08003b303242c808a080dc6f0026f880b214733c00a808000e5206754801405bb14002a,
  0x8006f100833c812a28c3c8001e08009f500e2a48068080189d072dfc806009d2ec001e04bf500052080033d00663c80de0803b8106bb5080ae08000470800115a77ef500240800b8907c17c80140800841001bdc80220807af5001200814602504c01083b53b406226af7a0000c08000e5080017b0165a90012c0cb7c002c5761dc00241f534400067f34080054158050006a080004710000970ca59d003004032c00061b0090001e081e4d900024c80060f7608000614058c001202b758002c08009492baa80803056d1a000120913a1100001c80363de31000125434540036080035f08007cf007001007e0800137016bac800a080020b00fa5081560841d5300033c83e051e864006008009fd00f49c803a08007790124b08066729084000e08123d3002368803a0800683003654807e1234f8000e080062300454480060e5370006002e79000960a39b401a8,
  0x9d79400384b47e400dc6113dc01fa0800b9b001cc080369cec3c001802ee1c003408050ef001644804a082227d00056880124f83ac00600800bcf2e0e7c8010080069d0406a48030d272e4007a08021f50b05f0805e03d62c0072080281b00f81080420fd7ac000e08009f546bf50804612d9ec00325d6160003a0800065080010d3800f500b408000670800119268375020c1efb8402da7f8f18002c08000e5080017f03d4e1000408003ad037c3880140801e0704e0d080660806ca900644c800408002efd737fc8084081399100021c8014084236b00044c8028268914001460304c0016080188f00631880fc08002ab08a630802611134404240802db503165c802608029c30bea50803a01f944005006470c000c08018e50009ec814a08000b308001990f75d101d808001df008a0080aa6f44140084027044000a31fc50003008001b11b35d0801a106f240016080038b08009ad0044710002,
  0xc6790b00000480f6080673100c5908040638310001e2421fc004401d18c001808015bb00437c8090021e7400168043f0008608003cb1b5b948024080004703488c80281caf3400da4e4348002408274a5000070800a01ab2c003809684c1000014809008088eb003af48012abf6e800640801c4b006d20805a085666300006c805608002e3009f40801e08023a7002084803625ec5801500803c35007888827c07388004a408007d303abe88120955678000c08001cd00e020806c082349d00020880580802795000828804808002811a6d78802a5dbd54001e080445103700880120807c07002f1c80a82edc1c000601aa48002408016b50377d080080804fa5036220801608012b90048e4803601d9b80050080b4c10002d880220800d03023b8c80240803821017c4c8062080007f43340880122b5034012415aa9400a80c7b3c01e80800025106c0c82b2d3da280046,
  0x20a9800222a372c002056047c002e080040f08006d3003e590122081436f0005b480540804417009fbc81a46723f4000608000bf53018880160806e1501e7d480120800137407bf8804808000e90246788078021888002a9ce5bc007808006b90031d4800e681458001e086929f00004480ca084eb9b000078810808112ed00079880180803edb058b1880321a55c4001e080010102a3f8802a0fcecc00b2080f38b000510813808cbe000180800c0b00153080e60800ae704a554801808137b900055c8006080013905bf28800a082452d0011ac80122cb950002a1853dc032a08033ad00bb98836607f5b4014a080017f065ad88074080005923aa008034080247d000dc8801401f1f0004c94a2f8000c111840002a0885559000114803e080083f007c70801e819c04001c0801ab9017d84801a08007f7005288800c08099cd000230800c196228001208d54c3000064808a08149e90009a08072,
  0x7f01f8000c07a120000a01a5a40012d62168001446088000706fac20009008004d50670808080080ce51004580816e971e3403100801bef04ac1c80060d15f800060804fa9000324801208006f701e0d8807808009891c13e88012080002f115f44801e4fcba800140695f003f60e3bdc00f010e194004201bf8000045c326800620e8c34001c080016f06570c8012c279a8001e08002f5038b74800608006a11f683080f8033760002e034c14008608041650060388016572eec00920804c2d000ed880640b892001b00800aab58ac40809e08010b10752ec80640803b1102925c800808371a10003448010028bfc00f0080020915d6d480600800011100001d20135504e20800a810202d8805408007e1007400804c0fcbe8000e08003df0d5dfc800a0801e3d001008804e08006fd013b5480140809b6f00532c80a80800065080042d0276dd00160315780038,
  0x827dab00030082b41512c80274080c51d000150800c0845f7d000108801408013930cc710809c0804db302b13880120a348c00ca080094f076980803c08cbce3000078808c660fd0001c0802225011e08803c5a0540012208014e3001d5c80360803cf70017f080343130c800d8080041b003b8880300d1e68005c0a3de000400b15a0002c0803cd100594880723545b402fa55eb3000d808030e5073a0080120800c73003f94806a080118103a488804a106f34000a080812f0002a080184050900006027aa4000c08002bd033c84800e0bcdd0007c028bd800200800c25092b58805e0800a1f1a207484d427897c01160802d1f002db8820a034c2400161342f8001e942d8c014c027bd4011803e2bc000809280c000a029ac00030080004708000652effe100782445f00048080139d078ae0805008006d308a2c0800c080078b0068488018,
  0xa2a2400d20664e800040ad91000320801af3004604804e027d300012074ec40034165d8c001802bd64002c080296502cb548088080011b00efdc80c8085f1f5000074801c083f4ed0005c480b408036b90028a4802401c38c061408042f1002914803082ddc4001c085176900003c802cb449640030080a301004afc801606e4900008080836f00dd6080300800fe9015f40800c09b5e8000608005d1027854802e0584400012910f5c001402fa34004c080079f0054cc802c0337f4006a081cbaf0017d0808608019ab0009a480302b891400360800acf009928803a081d8cf00015c8024528d2c000e5dce80007032b1a0004425b8c8021008030d1015ab880647a0fd0004e041b5c0024080077314f214800e0810f610029b0800c088a8cb000028801608002930a1db4809c1e5ebc005c1cc85c007c08001b70f264c8102,
  0x81079500202480a00aa91c001e080aba7002b68800c08000e50800199040e010018167250003e0801a3f037b0480a00801c9903e88c8110076e14004e082487b00039880229806040032c09cb0005e081db7f0002c4805adc3740000c08006a1059e98808408002091fba20803c0800ed10589688038081e34f001078800c0804ac3000320804e0941440022080e761001740804e082d22f0000b4800e500c68004e270f5c035e0800047ccbc1080140976b8056a08115570001f480460800a7b026ef880627840f400221e55200056088038f0000c4800c0800067080021d09eaad00120add58008e08df4d700003c800e5d5180003608013df02243c8004426e1c009808724330000348036042d9000241311080004080018d05f520803c0800fd101cc98809811cf3800180484e800040801ff30372c0807e08054df00b1b4808a16ba50001a34ce2c006a27aed80086,
  0x822ab70001b880160800a8b03d22480260801e3d00ffa0803008cb37b000040801e03d4ec004004b96c001202fb20000203598c000620aa9000d605439c0012032a00003623f5bc004208003fb015db0801e08001b11c311c800c0800071080015b1165bd005c2395cc002408004c70233d480b2080025912ceb880cc080201b000cc080b0338de00006116b84004c1bed9c01e28a425801f2020e7c0090080019990889480100800c61005514830c1e06cc0012080039705b458801a08000fb01586c8012087c06900004080f601ae4c0006080ffa9000128801cceffd0004408003710077d880f0080127310ecf88078030458010c78fc60000e110bf4002aa65e300082080036d0330fc8030775ecc001e030b7000024b424c001802b6cc004608000b5643b9080180ff12003d403cf080204080011b080065301ed9100ae,
  0xd82680001024576000b00250000078080011b55b0b081aa082060b0000dc81f653f670008a1b876c000201c3a8004c0580e0000608191150007d480740423ec008208001390a3548806c08005110164d0805408003551d24b880240801ec519dee0801a080023900ab4480300825d3900046c80704cb75c002c0492d4003405d534027e039610016e19261c007604a5f8007e08000a708000b3111b350024080771b00bfac807408000f1080013304e05d025008009eb005544807a107308009c080060d16e7708040815a9000360801ead0024848038080007f0ac1a4806a0911400044035c0800c008334330001b8803c081eab1000140808257e16c003e0800d8d0ac34080100800191020a6080420800f53097614801215af380060080106925e2288068c747380030080425503446882f80801bc5145de884c80803eb90271088006110e2c0002080018d08003b30371c90030,
  0x8027c500303c80380802f7d002434810005472c01920bbcf8001e08d9240056093ccf300002081360381b400d81ae34402181ee63c0036088897b000038813008014590095e880200800c9d005668810e30a44400460f8160006848ee1000240f8f98000c080cc890003b0801608021d70011ac80300865269000024802408000ad02894480680808b07000b6c802a02ab38001e080c911002d4c8010080004f03bde48090af14cc002608015290031d082c444775802e807f258003c0646a00058080016701f470802a080690d00749480425c83980014080463901d290803a080103f52604480d21be20800560849f2b000094800a08d8e80014080060700e410802408050c9000cf8807c0800233345bd0801e0802fcf0034a480901a3a54006030e64c0096051ac8004e080044500341480aa0800761002348800a08031f70038dc802a086e6830000908008,
  0x4c06b00062581794000a08005fb003738801a3938a4001e088c08100006880340230a0009608002655217b4804a08c8a77000020802808006537efd5080540d0128003c068a30015004d4f00072081f4bd00009c800c118c44002c0803d3f000a0c8012bd7618016008032ad01d95881d6a98efc024a080089bd77eb882c6080039701f2348046080001108000532ffd01002a04704c001e4741500008370960001608048010076bc8014096b28100002c807808001750b547480be0a8f600006080045d056b2c80500800dbd00ef6c803c0913621000044800c1395d4000a019f50000205cfd4002a081580f00018880600a89f801440894b0021003e47000060b600c00160f9b2800182277d800240bf220015611951401aa080017f07fe6080ec102c8800060800359017a34808a080037702223880281ad018001e,
  0x8281870000fc800c0802fa5096a8c80440939ac002403c0740064082169b000264804e4cbd80005a0d209c00060823a430000c080200808209009880801c031cc80114080061105a720803c080ca9f000228809e080134f2b1b0c80700808b5d00dd1c8116080211300086084fc078fd8000c2a4b3000841b9ee800780f12a80014062450001608000670b3ba4807e06880800080b8c5800040800eb70887d080443d2b380052080317f005f348024043b3c000c08038dd006504806808000e50bc99c8018d40ffc0004081878d00057c803e06b720001008001c92cc04080860800b1b001a74801c2116bc00060819f5100081080380803635005800804002898000b0080187d001d20804e08027b30152bc802a05f2f0018a0802c170410ac84be08aec6500002081320800293014da481303018b4001a080026b080031d00ca1900061000047131284800a056628003c,
  0x1e7dc4005082c6040046ba4380000e08005e7002b5480241f4b0c002408016eb0058848016080b65f00307880442ea0e0001e080871f00134c808403b4c40082080e7f1001788818c082e8770000c08014080eb39004148809a0805c470007ec80020247a0008aac75940136080fe1d001260813227936c000208002b3034fa880fa080440b0005dc819e0801f1b005b08824c0801e0b0106b080c808008a500256080100800d2b00240080200801f85001f40801e0801e25011f6c8022080028d019d4080ce08004cd0032148016080007f08002510f0cd90020479678004c080028701de20802602d31c00249a204400300de2bc004c08007ed0e736c814682d6f8043208600a70000448174a1eab400ca0803c4301f4888078717048001427ff50000c08080e10052888004064d100018080090710674080120844c890001a480180803707006a74806ccd59b40008860894001c,
  0x80158300253080584e6b4000c208274f1000f7c814a08080e7002068838408058c7000620833608050ef02e91c810e08021b31299f8800608114f5000514801608015410017a080020b4f5c001203f1e8000c0800d550013a0801c03d098006c080013302a3f08018080875b00042080420800593002bd4802a1a626800124882bc01020809161000ea0802c01d2a8003a039a4400120800b29005e5080028968cc005201ba9800420813e01000a4480b603dc4801189d9608023a080113901110c80a20209d0005c080020b1860e8843608030c700105c808a080013d13198880260800c25005fe4802406977c0012080be270092808010080051530eca0801e28000079cfd8c800e01bcb8000c8044d000e408113ef0003f8800c08002f50800517011b11023e124d4c00027459f0000a08003a112b934801e08007e100b7c0806e08033830008fc808a01c7b0005408007730b7448817e,
  0x1201d40030080327b00074480bc4bc14c001608005a7320730810208913c0390081e413000834817a06b028038408c237d000030802401b8e800e4080afbb001b00804e08033ad00099c80141700d4001208005ab04b4288036080a2230002cc800c08005a7007144803a375ae000020804897001a44801808016450041a4802408414e900007c800672ae98004051a96800620803dbb00f57480c609d5080012080263f003ab4800c08bbc7f00008c80040416ac003021f294016803f2c4023a0891600026080bb270003348036335dc800f408101bd000240814c02db68032225385400600807861001b3c80140497bc004208034af000a8880100801b7f00f8e88032080102b00448480300f7ffc008e01a56800300801cb50ec7a8800608b7c400380800c914d939c80287db91400020801079141c08801e1869bc000c11336c0042,
  0x1cd0b8001408020b109eed08046080042d0069b48014080001f080028d10ab9503040800eef0d1d3c81f2080059fb0b35081d0082d6290002b0800408041bd0006d8800c08000613a80908054080690100a3c8800808068630007d8801208026dd00292c81ce03bbd800160800e170b2b0c80d808002e30290048018088ce810000e4800e0814c230000b081c203d64c00601b15ec001c05c8a400060800139d3b8b8801e02e6140018041f4c001a0800f5b614b18800602e4ec004208011ef014b1880663735bc00d004c554013402d39402d00caa8c0250200000308000e39a98cd019a080013703287080340805cbf005dd8801a0803e87001eac802a080008b080028108002100040203b8001e09e49c0018080023b01f85480062135a000b416b918004e01ee3400620701480022098319700000c8056cb8a6800182260a800cc3c94a0004202257c007849e28c001c,
  0x8001190150788008083036700048880220802a83047304806808074b700329c81c6141dc8000c6b0bb0002c080040f2f4cf8803601d2b4003c0c0a54003a0812dcd0001e0808403dc3802941ee91000b6080514700086c80182ef474003c08b93d700001c802a08000ef08b85881d4080001708002f911aa61003c0801bc5005a08809004aa2800c40803607072840809008054fd000720800c175fc8005602469401f8080134900266c804ebbcbd0001614a1440012080009508003550d5a81000603506400423a8e70000e45814400a00c8904017c31b70c03061bca7001e6080962f003fbc80040800dc701fc2c801e5e5180005605b94c00220800209006ff0805c1f7fc800b21990440056073be80006050fbc002408000c74403548022080150b01b630801802610000060800cfb002fc480300cc2ac002401cc74002a,
  0x42dbc00320800c6124758080600800edb1581408082080312d05640c8024177c3c00380807621005c6c802a0824c1f0000708058080062b00c300801e08006471b948c804a5ebc5000820800c911747148096080187700240080120aec9c000c020c7c007208036e30446a08018045870003e18152c00240800f310ac15c81eab0e5780534321f300006080038b080038f012c9d001a0804ab10273708162052ad400c40839827000114801417d94c00640968c4002c166654000c02515c003a080f1000325a52ac002208043c7003018800281830c001e08000f1018f08801209ec6c0042b85d40002a08004eb0038a4800c8cd914003a41d2a0015c260418001e08021e5005fac8018080909d005cac81980942b8b00003c85040800a9900266480440240640012080349107faf88012080252700098c805a0823bc1000b008060081aa9b0009408094,
  0x1bed800d80801bef008ba880a60800e2700ad1c801808002b31259f4804a034ef800164e0a44003011099400020802441089228804c2156100080039d90009017d490000cc661a800640846cf90001b0801201a60400749743440004080004909d074801a0803db50055b8805272ab3c00120800b892e75e0804808033eb04155080c008d87004d6096faa100001481e40890c5b00002480360803cdf000ab0805c2882c80034080011b0107d080d4081524700117880a808210b3000338803a20be6c008a05e9b0003201f9ac002e0803c2900093080060803e29001c5c808408000fb02472c802408019a900fcb4803e094e11d000028805419e6d00058080ecf5003ba0800811ae90004807a740001e18602c003a0801e1700429080900801cb7001d7080920c65d40022d8ce88006208a72b7000044841a046b1002b8059320005e,
  0x1af900016080239500090c80142c6a040046080038bdc58d0806208006d94929c484960807fed000fc082f60d540c00120807f190025d08040080f403000150801e25107c00c20cf050011e0d7bec004a0342e000160dff5c00320800bcb003610801e02ce0c001e349f18003a066a74000208008158d9820801208000a7037ef480700856e6100021c802a0a1538001e090a7c7000024801e0800119014970803008005cf5a96f0805a08001b104c37480027e36e8001e0208ac00121cf318000a080e72f00030c800808017230bdcac81421ca9d0002a0800a9300171c8024081f1a70001ec8002080067900a730801c08008e16c4a88806808005ad018458801c04173000aa0800137020d8c81440800eb708c93c825e080c395006f688058066b88008408344e300078080aa06476c00b814ad740024080041b02c31c80c0080302300548480c808048790030048186,
  0x61d40003608041b700054c8020258c5c0012041510004c08004a3b63da8809c01ce6001a01776e000c00800745083420801c14f3e8005a04167c0002cfb350010608001a301a454810e0800815037e18810808002f5177f488188817838001c082d6f70001b0802a08000350ace54808c08000a308000b30d23ad0052073560008cc435280060081b5c5001348805a05f68400c408033cb00108c80600800443080047f00f99d005c67b1840066080038b00c7b8801808003a93f461880040805a770009308014b41858001c06e91000540e99e801140880e00002080041902d8448256035bb003ec1e9518013c080d4e7000960800e0827683000784805e0800281017e9880140801381232d20802808005cb1adb70808c080205102aed881260d1fcc0076032280006208022ed000be480ca08002950083b880480fd668001e88fe9c00060800f6700c2d08020,
  0x4d174000c04eb24001208068170004308016ac2b64003cc87d8c006e0897e3100005080180805cdd006ca080360661c4004004875c00b627bc7800360800551365df48046080800f000390804a0801d5d0011fc80e408000ad080028d019d5d003406e07c04160806fe3010a608246065edc000a080013d691e008014080268309f448802a080759d00059c801c080010708001c9022efd003ed82ff0010608399400260800d0f06eae88034080076d0064b08008048a00000c1377f80004d723e000320667ac001008018d9001adc80bc080094f15ca94806a2ea970000208006d30292fc813e0f26b0008806b880012008021dd0b0dc080ec1cd908007e0801d09007aa4825c080059334f284800c7ea02c000c08002410157ec817c08022730082fc80600801549003fec80f6080fc41000220820208027770029ac80020803215006dd8804008020b103ff7880a808011ef029ef88024,
  0x801bc501e8cc80060800ed5002288805a0800dbd0df4448058080195b00c0b4800201e050000a0484a401ce0800c7300540083a80800e2f00db9080d808011a700570080bc0800eb7004108804e0816b0d0003ac802808157c7000e4c8096080083f1ae7d0801ea6d9ac00123ecc100002080570103136c80180363d4000408004eb37a544800602125800080800cb901824880463179ac001a1d5648004209d6a3d00001c80ba08000b508001673cdc01001c07b1980050036908007039e568000202e4440012082b82f000320800a1321bc00c805ea9c004e1269a0006008053450012a0801ea4966c02742f01cc01fe0800727068a00837a080af7f001fe480d0080454100e4848062097fa8009c03f8b000043c550800020b1094004008004270089ac806e1110b8008208008210abe048042080622700438080260801faf07c71480a008003cb1eea3c8014,
  0x8005d5009f348030080047f25b37c8040081a47f0001ec8008182e4c010c081f5dd000bf4800e08008291945a080f6796d14003408049e7006e7c80e650ba0002dc02e828007c080b24900015080060800ab5091d1c8018080052f00c4d480241afe4400786a911c0024ca4e1400300800f25008cf4800201cf7000ac0800e75088308807e20ba7c005c02cca4021a08005d563789081ec082072f000078800e08021c1002cfc80ba08023c5009d5880126730e4006674c1880016157434002a080164f2d0c188068081fd21000148805a0800d790012bc819608010690d8d68822e0801e4903ee5c805008041110003c48078036d2400463c86d0001a080a5cb0006ec800a080c3110001388038bb1ba80028090b67700001880260a8004006c08bd1bd000064803c2e129c004e08002410c3350806025b350009408008db010ae88242100b4400540804db3000404803c,
  0x7ee82c0182045cb803f44a0f4000020800dd5001b8c80400800d55001d34816e100002bbaf4208038991330002a1f38c40048080098f0025ac8028ccca14001e0bac000018080387d00093080180805399000720807a0802077006904808a0805a1f000278804624e5ec003e08027e30220f08010080091d35f0708008942560000c080233302bb38814e0d51bc00c8081cbd9000e2c807e0801a4d001ae080840800ab526c0a8801c08224330005a081b619a64c00600801d53123f848038be508c044e035fb8001208005c907e6e48062080128f018d40800a0800d8b0cd374803808004ff02591c80b2080003b1e0b588014a24990002a082ec1300061480126d43a8004e080058108007790036ed0018080723b013bec82740b0c64010457cc1c0064c821c4000208006a11a42f0809c01f65800300801efd00ace880541df1d00034080069d88a7d88018052de8004a,
  0x85f9bd0001dc80549bcb7c0010080de7d00014481080800089085a6480980e8eac00581cf43400029c5e880054028ee001da02ed14017827981c0060080025f0139448006487dd0008c186e38007c0beb60003601baa400200693340072080052702dd9080f605fbcc025c08009fd22b624804a080042700b738807008002e302d438803208001bb08002690090ed008e20134800560878a310000348052080014b00d7288020153ef8003408164e90000c0805672b38401f20807ced0149f080160e5c2c009e593ea801263fac4c01d4080188f1caf0c80347010dc014a08000975a15d8802408001010ec550800c4e496800623fe54c025e02922800400659e8002c2ce7e0001c08d3d800200800a9702ed7880280800d010c4ff8800c1725c0007e0dfc1400680800eef4598b4803a23dd80002a,
  0x40819400a808017630093bc800c0b9374001c08001af09450c801e080112d2932688002887564000c080157f004e1c806a563bc8000ecd8784006008019330009ec804e08003fd0044e0808e082a263000b7c803cc94e2400683722fc001806a64c00360809521000ce0802838ead001860801c27004dc480f8cafe040072080321d002390801e13873400580302ac002408000df039b94802ca011ac0292080006708000bf10d10100d4066068013608002d708003d102184d00c0092094004a2da7d8000608003a900d43c8040080175d2823fc802a08000b50708788026080009508005e701ae9d000c02addc001202eb10000c080743900ca5880182d49d8003001ec98006c0736900118080187d033cc0800cadc9e800c60801f97004efc83ea02cc58005008b05800bacee69c000c0800ffd05bf7c8022af636800145abcb00036,
  0x5ec428004408000fb04ccf08084b01b98007c09b2b000380804c93025c60807208010f300236c80360800b9308a91083de08032f900282482280c63f400180b01c400a60800301007ff880a4080aec500218080f652ef2c000a08000110800107116e81006c080202d008b68802c08000970800283050cb1002e139ecc00242e3944001808056ff00066c8024921414003004e60c0014258044001040cefc0014085bc1900005c8004029fdc00204a98c40036084ef29000290802e086622300018c801808590c3000234800c09cc0c004e080553d00207080b008068ff0006d0800408004430089b880a408455e300004080e806369000060835303000474810233d32002700837589000300808a025ddc010208107950022688462080006706cf0c800883a6c4006a0804801036e40804a27e0740072086dc37000148803c080014b08008f900ccd1000ca3f5f8003605a6c40054,
  0xbfe8000780803c0d000510802c0354b80066080ebfd000e74809010432403ee080463d017bb0819803abc00114080071f0068e8809208005db002684802a092e89d0000208012ab296c001803872c009a08102fd0024a8800c07620000121473540002153cb80078080158f0767788058029958001a23cc5c00600800175046c948004094256d00000c80508028040148080265302a8ac807a3998a8003a0fca5c00aa47273000283bdf00002603e954000c25a30c00580b2df401080af9140576086e4d7000090803008142370000f080542cc3b80060034f08004a08013af00289c8022c5c490004a0803e4100961c801e0802d3b010880800c080013701350880540800d81016040804008018c7004d40802646add40028084cfb100003c80260800de7003758803630b24c0058062fac00b408079670025bc801e,
  0x8827390000fc803c6a6a34004415728c001e0801645054ce0802a0800241008e34811811ee9c003ec88c600012080051501aa7481780802987029bd4807e01bab0001e080181d0136bc8096086ca49000048802603ef0c02a637db1002a6080033700874480161017d800442a5cf0001608023f3001dc4802c08011a700130c8094080262700c87c801208007cd0099c080a408008e9007498802e080016113608c80ae04a94000120801073006c9c8096080035b0047708014b3de78006008013ff0a4fa8805e0c099c0038022ebc002e080204d0054008060080142f1c0d40802a1f350c042e214cd000f6080006b080018502e33d0052061800006c8be88800060801ea104f4948014080045d528f2c803a080bfe1000180807ea853340096080092b1099c881920801247052ecc805c08000e301fc04802408014710f6e84802a298ba000b408049370076e8800c08080210012a08070,
  0x1bd28001810f618005e08001390800223089c95002a08006838819b8819a094dcc006cd9340c033047b16c03b4080580f00065c80a0075ccc00140800139179fcc80284a0f040012080006b0742988084022410005c02b08800248769500034080109d000d68804808006fd004c988038216f3800760a01940054536784002ab3436000960800d8b076254800608005950125e880080a1038005408001cf01ff70803c0818e9b000098806a080041b912b4c80de080042d75226880da080026bc5848c80ca22416002e208005d5109554848010098c000e22ffc0003c0802a8b0027988028019f98001a08036d1000d348018080552b003a3c800a080004908001c156b981003628d1cc002002f404004e08000c5116c08800c558b600004535218006212de1c0012084392d0001908018080016f08004ff00a10100e4080fa6d000388801008002e7140268819e,
  0x8047830101e880d408007cdc44030802808003f11341c08026cc77540006080356503e168806408000470f47a080b4080076d008508802a0807b8b000fb4801e0803aeb005b68801e378ffc009630624000721dc904001e0803ba5000c6081e60800abd1f3b3c809e10677800460801db7002d54832a5135e8005002c4880022080059301044c80da2c7c20000c06a2f800640805827023c40807a09014a700002c8088080078b2d657c8036c37830007e08000a34b353480b6080009d01e308805a83236c00060349280034080e37d000b40803e1c8c140046080013d080050302ec090092080015b080085300d5a5002405bd2c002406868c029201ba20012e0805399007184800408061ff001fec80aac5aec8004c080020900da7080ae0800097176b74802608020b1003da8800c08018d90042d0805e023e8c000c0804b0b000384802c0801a3f01399480460809113012018801a6ec38c001e,
  0x807f87000b48806a0623dc000e3b7118000616240400525d81a8000801a9f8002405b7500030080a897000250807608001673366fc820605fc1802f2080062f9dd8ec81e00558cc008c01cef400060800841003f50807e0809bf90005d480064a0ee8000a08c759b00003c80320808909013ab08040080016701c230803609d598700000c80140808821003a2480788b23ac003c080f859000ac48060caae4c002208000e5028ad0801a053edc007807f3040064080a09900039c804218000055b8a2080122152ec007a8cf0c8002abdd84c00a80805527005e24800a08711850000f0801808002d70073208054081538b00013880560816a75000a4c800a08000c104b0488102087a19700002480e604f1f802929db87c008c080316d0010cc80160800293009c0081700ef7e0018008122ab00056081b60815adf001cdc8012080478900f4108096036a4c0016,
  0x84d4400180800067305db4802408004a9042924804208043cf00c4e0806808003550b7df080400800acf0129f082ea2651e4003608088eb00589080100803b7b000570804e08017e100126c80ba0850abf000060804208000b308001750f759d00240800df3298ac4803c08001150a5dd4804a08006650291c8803a081f5010004bc801a0230e0037608089fb00048c802608004250c3778801c2b4c1000121e885c00143a844c00220804b49003060807e0803b7100114c800c080003b0556a480f808aa50300002c8084080481d005bf4803609172ff000038801e08000a728d1ac800a08000ad08000c50320b9004e080c51b0012e4801204756800081511c8002408020e3016480802e08002ab04716c807a08009050799708442025d040030082451b000ce481f215157801882645f8001601fa1c01921f906800e0033178000660038c001808002a5005cec80046d97c40014029ef4001c03f174003e,
  0x3981f000300800d3f0026d08008080ab71000fa0800c2c1088002a0812a0f0004548256157d2804101549a8001208169e700143c801c08002572c9db480060800fa700420080120800b47051b34806608021fb0dbc308036080ddcb000f54804808000351c6f74800c0803ffd001d04802013ee840004026e2c0074080107358c45c801008026d500dee4826a08011c300cc18802a0663b4001408046b10083a4803008005810052fc8090080cc190078d4801e099e5e90000208028080015b00bc10800c029b6800f8088036b0000588034089dc73000060800e08003051d955480de50e9e80174080013721bf20808a080094d00481c80c0080099b06f6dc8336081b20000a74d87c003008c152b000084800608004cd0034e0802c08050b7000b0880780cb82801f201ba6c001802041c000408053fb000444801e08001a57ce900806603906c00540570cc003c2a0e4c00060800dff01d9e88036,
  0x384f4000ca02c48400080801741048a7c82ca08128cb0008c884f2080035b0166948048043a6c00164f246800600805e7301ef18805403e70000120800d816ce1fc8032132ce800660800c9500ea2c802803009c00061ad27000020dc294001c084b7c001808003d12c223c804808014330cac14801e0805bd502407880360fa1ac00320801279013c78804601d88c000608001f70127b080060800be9001cd4803088adb4000c080010f0800641010825002a0555a80014b69d50006a31cb5400380801e1300223c80062706a00070080220f03c1808098028750021008001151b1f908058252d800048b04b1000060805bb101518c805a389a30009608076c3001b3c804804a6dc01b2d5dd9000a60800295005d84804408184eb00043c80480800c4100664480fa0804f49001158800c67e060002603ebfc00126880f00010,
  0x5b528000608000c708002f90975c5001c080fc9b000aa4809208006a3004a80808208001c90f19a4804208008c300262880688eeff8005e01dbec02f4080134303e1b481744e7f8c001842663c00320848b1d0001d880240803a790116c0807613542c00020802c39000d70800c0800065085bf8801e09416c0010023d3c000e0800029242b408058080007108000ad06e371003602d45c000e073f5805b80378880066c55d74001e08002810cd75080540800049080009d0b087900046c8be0004208001f3090bf4800e0819f75001840800a08003f502bbfc800618c420001808017a5018db0801a08111470033d480f015c4fc00a60804d6b00075080140eeeb8009a08002ab01599c8018026b2c00b61adaa8001e0800a1f11285c806c08116c30009dc804c081ca71000bac800608014990c32a0808c03c9f8001e0faa2c00100800779026dcc8066080128f0124208042080052f493584806e,
  0x8051c100db5480240800dcd01752c800c03c03c004a020248000452afa0000215fc5c0096080068517881080169a8bc4004208001af041d0080782e995000ba0802443003b3480bc0763b400e808001c9012c0c8452d2c670007808008537a33c0804e0910cc300002c804608117ad001668802008005cb004b288048080009d5e6e288174080326f00ab2080420801f9d000f6480700848e690003cc8012080007f080013901d719000c0bf3400050080036d64d72080300800fbb0e074080520802bf90022a4807a2cba080028061908000e07e1c4004601f530002a02736c001e08000830800293064e61002016f420019808016a903241084740976e4b000028812a08041ef02f2a4802c04fbbc00165675d00006027bdc00fe0800bcf002038805e080006b080015b098155000c08000656f7aac802608c3559000058800a72a20c00060333780024080acf70023a0807a1e53e40042,
  0x20da400094080215907ad7880b4034ad0000e080016f02005c801c02282400440800449008b248018053c24003c0540a4005e0271b0005c472a98026a6c9c44001008005ad101dfc80260803c0d0018b880460800d4f03efac8060080021d00f09c804808015f718522c804408000ad047834803c0ed5b4014208000fb0bf29880b4cd6950000c08a13b300001880120d677c00cc1bf05400260d16300078083eaaf0000e080dc72be980062080399103b61482160e8b8800a80a8297900000880161bb6dc0038071ad4007c0800b6523871c803202b33000ee6ca74c005a08000d339d920806c0815ae10003488018083f48b0000488090080a4ef002d48801e080229f0399fc80960bffd0000608118bb002c7c8014407cec004066198c00b608001910a717081980803c5301db40825208005d5115844804c08fa0f9000024804208003df1848008012,
  0x30e15400421340a00024be3908003008159b300022880060800ddb00230480920807ca3001888804602727c00c005fc040030080006503708c808433afec004408002f900bfa4811208002a1007fc8824e080094300188c801296e618001208016d30234ec8058805bcc00a4d50db402104eae9402520f7f8800820807cf7003114802611fde8002408168c50017908004080063d1483f8802a08013bb004b248006100002f0bc868806c0802dc7000510800c0ae85800140800dbd01e9b0800a1fbef4001e080092f00a3208048904ad0001a0a433c0088080036d009a8c801803f27c00061c9770000e0812bad0001ac803408673c900003c808608000710a394081082a2e30020e093953700000c8252082d7bb000270800603b36400f80800257058c9c805a08d3643000040800c171b18002e08007cd01188c806e08002ab07535082c80800e57046da08050,
  0x802f750087d48042080004708001753b3cd9005207a574009e02b3b802da082a4d9000744805a319e3000aa27473c007021c1bc00b010f90400dc05f9ac00f608a085300004880740804f2d000af08004080009708000e903808900060806b2300021c80a208000472097d880061223c40038080312701576c801287a1f8003001e398002a0f72dc002a08005653b91d0802408003b9028438803c081df8100037080482aa780003c08011c30124888322080161500ef3480120802fdd019ce080248b0638001401f0d00040080bd71001410805c080712100155881da0675ec024008004434d633c81da0412100028082341d000840804204edbc001a134bd800120802a6d00bce480040800959013c4480240806b57017f7c8002084a3b100023080ee1739f400060801b7f042948801a080055702dd8480be0802263001f68806e092b94001634d8b00002080017b02689c8004,
  0x800419148c54805a08000ef057f50806c08013570012b8801e12db7c000cd1ac44020808001a50548dc82900802ccf006f2c800c08091850068a4801608001cd0c4c5080e0080028700ba5080b8058920003c2db208003e0800d8b70e074801208019790027e88138080b01500107880400805683007518808c03014000283700b0000edb6044000a33b7c0000220dfa40010080029500855c81a4080002b0b63dc8002080238f00abd0811e8bfd0403de080050300a5a883020803b1b0176cc80040721bc006608000430d7e808006080074f01c41c8014025d8c0004080cf7d000a5c803c02e5fc00263bc080001e0800a1f82063c80060b2be8009a096ccc0078080038b00d4c4803e0265a8000601dccc002a08006f11054d880120800529018574800c119024008852fb24011ca3c4b40052053a90000804b100000a08073c10046448098,
  0x800dab265d4c8162087521b0000c080480800047036c90818050cd9000143e54d8003a080033b15027c800208000f1080014b284f5100305bb0b000341c678800120f25d40020,
]

theorem S0 : RSFrame.seg 52999741000000 52999741997830 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404014514004510414514414514514500514504104114514514510504504514104514500510404114500414110110404514504510010510514504514414544554555514555554554555514555554555555555555554555155515555155555555515555555555155555445555515555515555554555545555555555555555515555555555555555555555555545555555545555555555555554555545515555555555555545555545555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555515555555555155555555545555555555555555555155555545555555555555555555555555555555515554555545555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999740991808 0x0 D0 7606 = true := by decide +kernel

theorem F : RSFrame.finOK 52999741000000 52999742000000 52999741997830 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404014514004510414514414514514500514504104114514514510504504514104514500510404114500414110110404514504510010510514504514414544554555514555554554555514555554555555555555554555155515555155555555515555555555155555445555515555515555554555545555555555555555515555555555555555555555555545555555545555555555555554555545515555555555555545555545555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555515555555555155555555545555555555555555555155555545555555555555555555555555555555515554555545555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999741 * 1000000 ≤ n → n < 52999742 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999741000000 52999740991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999741 <= b) (hhi : b < 52999742) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999741 52999742 RSData.cov b hb hlo hhi
