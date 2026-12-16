-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065089
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:38.292323+00:00
-- url     : https://prove2.me/submissions/5b501afb-d2a8-4a8f-b44d-15a11355694d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065089. Every even n in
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
  0x85e5c50002708014090aa8001c080154301e4b08054028338000601e924000835efdc002408009ef005314804065cd3c001a03b9b00054776a080040020bf8002a1a64b4001e08002d7022938800e09461c500001c802e372180008c0470380024082172700082082be08168ad0009f4801c37b93c001848f5f401dc080819b0006a481c60807c81003f78802c080281b08c9e0801008049e5000d8080140809095008e7880a60800c0713d364801e0801f0f0bf6d0809e083b3bd00004c801831066c002408009eb0023a4800404d25c00662b8918003808000ef0646b8806c08133bb000200806408016150031f88024114990001403344800100801d3f002418801e08078a1000474801225e9d80014c447e000fa08014b700a3ec802a0d77a8004a0800f31022804802e12a54800440800f59005b60800c08010fd00a988800c085ca290000b093dc,
  0x801fa5020364803674b4a000e6080e4b5005594818452349400bc080263500f67c80300800a990072a4802e080047fdb2778801a080492b00409c8028089721900003c802a0800095053880801e0842557000114809c085b4f900024c817c08054fd000e6c8136051d98008408016550049208050080011b109f0080345d4638001e0886ba9000024802a08036e90037088086215bfc0054038dbc00240800f0b000f0480060ad60000760836ac003008008bd284b8c8096038bf80068abc8f800e408172810009708028203520003e02732c000608030910093f88040080790700aba881200835f8027625a754008a08006bb2e0f68800208087cb001da48066081dc6b0010a8805e080044302a834800208000f10a2f0880040546c0000e19fbc400060800a1f0245788082294f0c00561e66580018081e92300018880300800ed533978881f208000df033b6c800410242c004e,
  0xb87c20003008468a1000040802208000e9080011b393c8500c6080c9190048308026081711300025c81120813429000480800c01ed68004e080034701dfac807a0801aad0b0c6882b80800a134bd868800a0fd14c003c028dac00445f1a1c0070080262706c2dc803e071248003c08014a100e4808016750bc400540800b6f00315c807e03153002243acf180030080070902fcd88054080cc230001a0809c08000530346e88052080ed2f000e348030080954b0046148050161ee400340801f6700089480240805f11000fe4800c08000a70800649022a4d0012295938006006613800801b11a80088027a68002a0800d030068c480020802069026510801c0800577042f1880da1b689c016c080010f04fbe480aa1fe158001008005c90029288050544a3800280808ce300067880320801a230040b4805e080095f0bf95880740809ef90025c08126080033d04b4ac803a14a7800020257cc0003a,
  0x802a6b01cc6881dc07c5d001001718d000260806d3f01770480ca08000c507d550805008054410016d08022080038b012984801e1350f00038080050b019be080de08060f5001cb480d00800119049df4800e0800b6f0332a8801e080087118ec5c800618c2200048080254f03f1f0807e0800c6d2060cc804c08011e7008c3480720c24d80042080071300a2fc803868afc400160804609005088805c1ab3c000a00805efd00030080240800329013a8880a214b4f4015c1158b4014a080227f009c1880bc080b4170009508226021a7400c80fce5c0016080006508001cf05e12900c203a2bc00060807267006ce8803696d48c001c08026d50441b48002080247d0084508018b362c000220800053080006104569d002608002f555e290802209279db00000c8036080076da1a3008002088f04005408003b900598c807c1c4a9c002c0f274400700815f9700243c800808012af31df3c80c408000478827bc80b6,
  0x800167080030103793101bc080782b010408801c1649a00008081315300013081c808000b5080082901d181012ab45a6c0042080042d01d148800c080004308000efcbbfb1001e4f13ac000208001bb036cb0804e08003d1a3e47c80783729a40022080010702ef8080060800c252d6234803c090ef4f00003c80c24be968004008003c7119328832608a720f0000a481ae0227100012192f9c000c0806d3100942c800e0a34395000008800c080028718f1a0801c077b68000e03914c00d2080161300185882aa0802f110028d480122286f000080800427329f608054027db8002e080004f080035903951d003e08007130027a0802e3c1df400020815133000280801208017a501f4a48016d77d50003008003df00423080020891b670000dc8094080c2890057fc802c0802b3300820c80460806511008dc0802008010031a3a80809a080b9e700032480480800035080007fbcff3500e4080004f08001850b5dad00200345440058038ea4001408026f5003efc81ea,
  0xb21ab4003c0809283001ac480da080076d00ea1080180803aeb006ce0800a080022d0104f4801204cc08002008008f9004328806008000c1039418c0724e524c0006080016700d2c8802a080bcd5004c0c804208000d302ca20800a0b2dc4002009abdf3000014802a022748000a0800ed100123c80e60b1998005a050ac40006023338000c08000a7080055d02a1c1003c02979800342d84600084063e2800c8020cf803ca080d4150019ec807203c81000d40800e2f03a13880a00800a9f006a68804e1417ec001a08057b500975880100800b1100e358800808007eb27d10880465681f400686419fc0016d090e00056080a9d900724c805201c710000c082ea4700019880183abbe80006080025f01119c80440a109c003c043e34004201b028001e080016f0800313027f4500caaa566800840800139080020901a0a101500800dc700144080962aab6c0122,
  0x477780024209640000607bdd4001a080169f0e1a00802885cf5000180800053bb428080681dd6d0001608000c740ddb4806e1a4c58003a022e54001a08019cf002500802201d724000c08140770001a48030080c853000f0c803e06114800d20f634c00128920000118081a7d7000210800207ea5400b402b37c013e080050b57eac8826e0806a4b00ff3c80300800e0916143c806608000492ab52080140800a210025a880ae080403100371c804e080175d0972408016cba42c0014080021d0151fc800608262390000a0803c082830f000de880280d0f98001e0650f40002029908000a0831b4002a080106903eeb080446a24b8001691cbcc007808004d5003234806808002cf0c224c8052084ccc900007880300800b1504dd1881f808063c10037f881aa0806e7b00027c82d6080821500f2288018080033d0193c88038044ff800421205840034,
  0x6b094001e08019b1172a28803008bf16100001880180841a2900031880120800329045bdc8050601a6c00300861bcb00011c807214605000120801efd0a049c807c58d90400720ef430014007c7b002f408011691f51788346473994003808003a1094f64800a093d56300001880140a5bb950000108010083111b000270802c080164507d45880be064824001a08004eb011cc880100801b7f003138801e84c36c0032080894500aac88046823854000e08016930069408004080017b031ab8802a0800a1308604c8014080b92f00035c801610000135ec2f080980800a9f1005a08028080102b01c1d080140bd7e8001e0804bad002fec801c080319f0352a4804e080e131000bb8803608001fd0eb98c811407eb94002601c9180078081a797000098836a0802f4500080483200c421c000c3afaec00420811ccb001748803a58c254003801b44c001c11403c003c10b2dc001e,
  0x8001190af170801a08430970000ac805408001e700a15c805e302bf8002a0805c3900d5b480060800281097e78806e0800a393372dc8018575f2400301383f4005a0800779c1ecc88006084ac5300028c80220803d790031c8802608008bf250b3480ac08014330015b4804408002770127dc817a18770800280b839800e6083034d00005c819e080f8dd00017080de74e7fc0102080116f0ad3508070080b57300033080540801a7d0023b8806e0801273300d8480182b48f400ac0d0614002c08017090024ac8004080215f11258480240807187002cf4800249a368000a277d4c001208004eb12d20080c008033cb0205808036081351d000fe4800e8d47d8003408000b501ce30803eb2d3140058601b0c023c37546403221fae3800362abe8c000c08001152e9f8cc00c01b9e40020080151f01238c801e09bebc700001080243923f800580b3238000e082001d00160c801c,
  0x8037f7010d848058080018504137c80060800065257cd0809c080246b03d0088254081b7bd000eb081f208052ff017dac800a0518b800a43d6330001008041150003f0807a08001610c9cac80a214ee3801b0080983b00ca78801c08029f3000f608024080358d00064880382316e80094080010f0af2c080140801357004dd8806408e1f5300003080120802abb003174807806cda4002a08079b7000be880ba732c54006802dc04006a0856159000150803612093c0002081529500142080120217c40088080015d08001f700d98d005a88b3180006080064902cf34805a08a494b0000188018080a72d00814880380b1bf8018054ff28005a54dd840016080024b394d888030080153701ce18803c218ca000540800bf503bc88814c08067310012a080f404171800060841c410001bc803c0801ca50215dc8030a4d5ac01c83bc18400849a7004023a0806d7301c54880360b7bac0036,
  0x80069d9c21e48060081e92f00009c8014080f0cb002a5c805e08003d106838880420a0e84005608009250c7078802e05e43400360801efd008dc0803c080e6ef0002e880241c4580002c081646b000188800625db040012738c5800180807dfb001238801208073c9005a64809a082314700009080808f0450004c08166db000228800c08004a913bb40802c080534500071880eeacad24012e93833000224827fc0006080033b4823a0805a09b529f00000c8114080003512339c802c080036dd0829c80a672876003fe08540950003048046023da8005c081651300016080240807b77001b588022842d84001a0802d9d01d060801e081cfbd00080c806c3971e40028080040f08004c700993d008c2cadac000608005990370d8807601e7a4007408278810009dc807208000a73d4060801e06ccc40076081a62f000ac8804407955000100845f7d000090800808005f3008440800a6eac240020,
  0x1b39e80276080473500442c80c6080469d00a640803665f5dc0030080549101591c800a62532000420cea9c0006080332f00c870801e09b1dd500000c800e03db68003408042dd0089d08050362d10000435f8080030081b22700076880ec045b90004cd1f028004212aee400260800a396e54788250068718000c0802cef0053d08030080652f008610800808177c7000560800a028df40126080019118cb40829008665f5000160804c08000673308b880d20c2bec00360800139080015d169f090048080635f01402880441a15e00024115d6800240800dfd0974f08054d90ac8001c01abb000260804b43001cfc801286ad000072942cf400120832da3000208805810dec800840800089123cc0802a0fdb54003208001df008b588070080002f08001611709b90012154e8401be0835a1f000598840223d86c00240800329005c6c80483191440028,
  0x800515702340804808023530025f08012036d540012273698000c0801c0900c8308088080003d055a4080540805b7901eb88803c080035b0073e0803e0430ac01020801c2d00f2e08138055390005404ef88000408000fb84ae00801e0675b4000c0804c21007f14813a74bc48014e080062f29ffac811008005bf01d854808808380990000b4800c0800e7167566c800203dc10000407033800320f539c0022080181d0799e0804e0766ec00500ca634000a02a5d0003e24fa64011a0800fb300452081180800b150028b0815c08009a300be68804447239001a4080293f015ec8810608408fb0000e48008274f0c000a08000c70219a8805a08000a303d194800209710000160800cfb11eac48036083192b00004881d08b79d8001c08084af000c30800c080031d00f5888038046328000408033eb00a80081be01d17c00a60913380068080033daeeca88018,
  0xb728c00f408011d7440b4481d41c01940002080325d0010f08004025368000217cce4003a4668f000660836e03000384801409f2d8500001480fa3fde7800026c7964002a08003c701873080420801849000e9c80d6089e20003c080044502a048837e0394bc0014086d9ab00002c802485a21c001e0803805000580803c095ed8000601ba94003c08030010035d4800c02176c001e08011a7022f30805a08024df005bac801e08193310001c08046059ae4003e8ae0180004080586f00039080a2cfcccc012e080783500ecf0812c082c08900005880163d24d40006b76600005a08019c70237e480a2517b48001a4c7bf4002a04808003fa08019db0808bc80140a46e40016800a4800542cc010000e2f809c0066097fb7b000028801c8bb930009044e3b0002a4408d400360800083080014b1ca6710068,
  0x8002330ab8e880300800d0f003d98805c0804e5f0004a08010095c40002010002a5005f80800a08171f500243c80260e27200028080007123f730802043ebf0005a080047f08005510054d50012080062b3d290880700823a1d0000a8803c080008904c920801e3987540044080cdf10003ac8046031290006207d9b4007e03c6d000c40800a994ecac880b40801307004ce0802c0af6d8001808017230998c8802e1e6ad400da09b91800103d3d2800900800b2d016578804439d000005e0802051069684808008046d300d67c8148080d8fb00012c804a17fe6001d201a5a4003c16cac400801a4094000a1d7150005c030a48000473815000142ec378004e08128bf0039a480585bc2b40248080cd0900052481002c624400540803ffd0003b48026259f58003c03e2c0000a178aac0002080894d004f2880240800c9d14c620801e,
  0x79c56c004a08000a708000b50312a100289b4870001a080d7cb000f2c803c082a0c0004080f9110002ac80024fb0c8003c08001b74c18a080400aaa6001980801693001d70806008063b301b750823c080006506e1b882081d85a8003e30df3c00480800517054be4803a080076d00a4b8802008035bf00a53880b80297d800140801511018c508016080637d002ea48066160ae80014091e5c1000010801ebab6440006122038000aaf2e94001807e81c00b0120d1c000405bd040050083e3b3000544804e0803055013880800c107a080124080003b08000490ddfa100800991cb3000020801e09358c00469d81c8000c0802a2500c9c0801a01ecbc0004218d3c00140800a1fa5dfe480040dfecc000e08052bb00d62880120664f4000a065b80006c034ba8053c080463900209081e61a9434008a707690005808007bb05f8208054,
  0x80062f002bc08028080f1fd0000f080720d7cdc0038083cad90003d480040803e1100045c800608048e5004c68805c0a537dd00001080160dc4ac001a08055ed00343080300806faf00a99080a6600eac000e35d2d8000432ac6000621366f4000a080001708000c79ac519000e0806f3d00032c80282cc094003608010f31d33108048080386f012a20802a068bec001e080016108001c1133dd1003e0f68b4006a08027350be500802a053a6c021e0e61b005400805b4b002230801e08000f108001512a410d0004412f2c003c0800b99002dcc800601e5b8002c08002dd5d9970800a47228400800808495000794800c080f5400120f848000a02b14c0001405ebc8003a08082c70043ec803808001b10553248076080563300f5e8800c01f350000608224ef00030c80300820a01000c0c802008038ff001b1c80ca159db0003c080033b0103c8800808004c7008a988094080008b02e5c08006,
  0x8001910f2b0880180801a03005a4880aa08014b10986a48006256178001802bbc80058c64698005c01c3c0001c0e2158001e0691a400c603c240010405ae480010081ee350012a8806e08020630058e480220c9a080074080033d045df080040805cd70003d8802c08024b5002830803c0b368f3000008801c921a8000120801bd7000fcc80cc080122b034b9c81280800f310035e480e2080017f2d1170802410498800020801cf3009f94801c4fb474003eca6ab0006608100610003c4803c08008535ad424806485704c0012080029300d680802408168f10000a880ec08071ef0008e08078434150001c2d7db801460800443082544839c42b444006c25010c000c02e85c0076080009d033d38807862aa9800628550bc004602a1c8001e6a323c00061a4cf000060801855002814801e080991700304880d2db10140032,
  0x8042cb00a07c800a0800d00042080313900ef7c804e019710006c038ce800a42d71f00058041220001e08003290097bc8096776d780230389f48000c1c8ac0003c0800371006e088006080043f043684809a755f88002408001cf025bc08048296af00080085acb900005081ea080016708003050466a5002608011c3038a10800a080031d08005650054b50048024d74006e080366d063470800a08003730b7d2c802602329000a6080935500a7ac80621e2ba0008824b550005c0817141000898807602e3d4002408526e100018c80060812785002d788008588ef80010080170f015e88807818d66800121c52ac000208199f3000350828e08024a104c63c800c0464ec00ea0824cb3000458816e0a931c0052b7d0f8012c8ca990008a2d4a4c000208001393226b8801cc81ea00054080215f011118801802deb8000c0803d2d00a5f080e4,
  0x800209091eb0803abe269c00360a2750005008002f91d0170804e08000c1080016702c1dd00340b5674008a08006cd53a8b880260802c0f01c3dc82bc080276b0021b4807806f5dc007e08004255bb04880140804fcf001d2080040261a80084a7fa3000b408af0610000788008080033500d9e880100803eff001998801808081a7001548800e0814a350006dc80246bda04004008006f700345c80b6080cac9000388801c01c740009e53212c005208004cd090de08042d8a8fc00f608830e10000908044080587b00045881143b99c001500804f090044e080240805d790003e8801208071f500220c80340409d4006e08032e9003a7080b411154800580801025005c288020027128000a6782ac001209cba0003834ab900006080016f010ff4809a080004f1badd080ec080039703afe88066258664008862522400660802afb000e10807816f440002008000d3770180816e,
  0x2d86c00400800b3f00465c802aa2d57800a205709c00089e131c003410cdac007a09fd639000008804c0800fe9068b50808408013d5007218812e2d3f4c003c08abe400fa080023b04eea084100800107080016f091701000a0800f67016b3c80420802cff00331880300838f05000768802a3acdac007808006df004c2c8014080343703b614805e080293f0217e0802c09e8d8001e0861dc500002c802a0800827579ec8801e086fa7500010480520800d130123d8803c633360004268127c000208000951c66788018b4140800fa937e9c00140800a8102dfa48006083edb30001408004080008902dfa88018c0aea80002c1393c00161828f800420807eb900c69c8002054830003009614d300001080040806403003a6880420800c413ea1bc80a4080c7730001248016080291100a6b080ba0800287014154807802a1d400e00efc84002e0801459031470806e080089b0047a481c2,
  0x802f410222dc80ba030cd0004e05d52c003a04a6a000d40800029c05f68805a021c7c00161b4878001a080334700044c801c08007bb6a2fe480e608025e1018f2080520cd9ec032a08003293668e8806e093317d000014806408002a100954c81080812acd00282c80f60800133059e988014b93a200022073d4c0038080084101f874804804a5fc00302a6d54003c08009230f5dd4801c0e94b4001e08003132b9950801a01f24400960964ee50000108030080022309f4908010764af000141b1988000c08004cd035e30806c43f44800060800d3d001e748090023a34008e0802113001590800896ce800082083cec300011480d244854802120806f61008ef482940277840052080169700241880180d33c8005001a738007ca478a00068071830001e36ec2c0030080136d324ac480220800377037e30800e080edc500029c8024,
  0x8000bf08000e502141d002806a73401042f9054003408001df080025f0799bd00740800185009fd480160368d0004a811cac02222217f802100823d59000ce88138057148007208035d5002a7c802205e860001a0807dcb000344808803d2fc00120bcc88005c08cb4000160881adb000024803c01aeec003c0800dff002bec8030080a20700b43c800e080098900ba888010169248000e3484b4005e080214901d7f08002080058120b73c804008045d90121a480c8083e1c70000ac800608005b331a1508004290688002408000a301be4082f0080030500e4a0801c87f7f8021e221fec000a080a463000858831808022a3000eb880063dbfe4000c0821ed700059480300d587c004e080ea5f000c788020080561502ae18808a080017f080028d019e95000c0816abd000c948030cf6974003408000b3c932048048080f96d00096c801412f5b4005a080667d01b608802a0305240018,
  0x8338b90001a4802a0d3260007408000ef02b0288054080010f0800655012fb10594080ba550001b88016118044001a08043ed03704880044b8280002092d2c0004c0802c870008e8801808020ed001b18800e08010f10374fc804c080044902258480060800aa90b68c8800208247850010b4800a080497300102080660804e35004a34800608000ef080095f011e6900bc0800283713e30800c0981e8000c1ed3a0002a16fb2c0022081d539000eb8803609348ed00000c8006634410004a08000490ee834802818d7940024080363b00b4e482fa08026c30d2e10815608002efaeb8ec80260811791000118801c4ebac00084824bc8003e0801ead0070f4802a0804601010168802e0d884c006208001af026c3880160811a3d00012c80020807ba90002788006084b8c004808013eb00880480900806d7b012c7c800608007f719e0b080700800d01001a108024bb33c800560800f0d03b354802208013691c70e8803611e38c0044,
  0xdfbf80016080af8b0008ac80980803c7100383c80106199a4000e08002ef3859308016414b4c00440628ac0016037530001aa98814001208cf565000038800608007093f5fcc802408001af196b44803c080017f00f9c4806c080563301ca9c8022157650002008017a5013d50801208170ab000bec800608022730c1820803c02bd780064061560001e080671300039c804a0353b004bc0c4ad8004e08020c5001cb4800a0817add001e4880a808002e723aac880d41986d0000608cd30900002c813010131c000c0adcf40056080013d0ad200801608050a100174c802a08000d308002dd039181000e0839b2300047c804c080109100366c80361205a00036080555b0296c480020940051000010804219472c000a731b0800322ddbec005a080032b03f5c0817208e4f4900003c802c056c24004001adcc00020800e09014c80801c5ba44800200801ad5072e48800a,
  0x1dce8003c08034d30196b08030081156f000c30804408019db0181a880366b6fb40010be6c8c0018081c9ab001254808c05d5b400106d68cc009808406e50001f482920241e000e60fe02c001605548800080803cb50012f8806a0801d3f00534c8056af6c48003603466c02580a15fc001215c358003abc28fc004a08063c10189b080a80ff7c0002e034eb4008c0800f0703f514800a194ec8002a080044f0066e480140756d40070034c2c001208000e5084738804403655000040800d852f23988008080011904a128809423cc70000e094ab6900002c800a0800f473ce1c0800c080018d08c508800e03dae4005e080092b14d81080420f92ac0068082707f0002cc8066080c7e10010108028bb0fe006540821dbb0000d8800e1afd14000a08006b9025de880ae08038e100045c80140276bc004c0987540032,
  0x929ea400b4080026b08002950202d5000c284b1400022c41b8000c10f5b0007e4e5f5c016c02474401da1839d8003e084697300024480908f42b4000473d61c0006080051bda4b888012080076d2e7bd48014260af400121a9618001602e794001208005030037c880180802f410013c88026085fe1300022c802a020338009608037f103173c809a0801ddb0e665880d4041b40007c1a30580026074d340024080384100175483f643f478001e084a52100016c800a021af8000608007cd1eac74803602bf8000565189bc00400800509803a84803008222d3000c6c800c080001308001e70bbe9d0092080f38b003bc8802842124800420d63ec00741f5824001e080018508003cb010cc10058094bedd0000308066080015d080017503a23d00180800fef004224808008004bd00ecfc801c081d4490000b4802c04cb14005e080050b003c48815602afe4020a,
  0x606d0002208007511545fc802c1abccc00600804c4b008e2480580803d1902307c802a0800d3d020610803cab382800600800c9102a3788014604910004608043af00387c80f010c49400de080689f01507880140800107014b60804203161c002484077c004e0801d1b0077a8804899c0b8004e802f94007029b6a4002608016db003be08024d5524800ca080133707b35481704915840232080002f7a5800801206da04005c0e801c003c0588f40072027f280042080f79f00049c80402fb644004eb85b88000ca5cc90000608000c10cee8c80540c116400443427c400fc4c6b7c00240d082c002a080016f08006d900a7c1001c080025700bce88002af98a400520800f4300e76080720811c0f00324c80d208008c3410e08802008023e3018da882762042d400fab7d6f8001ea0bedc002c0603dc007c,
  0x717628012c08004a3007ea080c60c2764008ed5d5780026080d459000394800601c1e0004606b13c002c411a6c000a080087112e028801ec33504001408193b5001c24801608005fbb9f4a8800808070c7000cb8803a08097250025bc800c08008ad00611480380807d53007a2480160807115015ae080440f6d4802140de5d000f036231000ae01a13c03ce080364d04d3388046080281300cedc800e0801d63003530800a0823d8300023480260802c590083908004089e353000018800e58d3b400d608140db0000c080206fd480005a08007d301a3d48010080c12b0033548026080008902212080060812aff002af480222498d000360802b6d05d57c805602306800361ddb8c0100019fbc00380216f4009a1f1f88003c28d79000380800ffd0db80082200800125adb44082760815a5b0007a4800eaeb1c800160813cc000e0802419003d1080c0,
  0x871ca700005880120800fd100292c802a0293e000c40803e33000e58802c080186700568081fe03a40c011a883570002e0800233cf033c803c70a1fc00f208001bb014db88034081ec55000150807402483800280804423009d0880080800599377f788004080760007a08004690108dc8024359c24006418702c00140805a0d00d304801608003f502e5d8800808001f349b218801c0800b510063c08020080ae8b000500802247862c007802b13400a8080cd3f00150c81fe08005db02c580809c0e7d98013a0801ddb0296fc801c469efc006e080a8e5004c40800c0801a4d05abd88030093dcd700002880dc08009a3a0e51080320800805013c0480160801d691a0d00803e0c6e725000004805407f57c002e08040eb02e98081140800c5b0012488180178188009020d6a8003c4f14c0002001fb800030080dab30002e0802a080181d01f14480300406cc002e77e1d0026c,
  0x7f44d4002208031ed004aa08048019cb000120265bc003c0800161034ee48002080163d0196d0809a034b6c00c82ea54c01da08201790000b8801c1200c000780240900012271ca4007a4bc5f80012afd824007c08004bd034af4805a0800acf03d6c88012090815700003c802a2fe290003270ddbc00068ede00000a0801229009b0480061da1e00012215544001a01b38800b4086fe000481cc0f000121405c4000a120ca8002c080055d3a190080a205b99c00220cc25800c0129558003c0806fb5011580819ea76ed400d27dd1e0001e2f82b40062081237f0001a0804c0808dad0019f880ea080bacb00804c807e7a7af801aa097d0400120800d8b0114c0809e08041bd00eccc80e4080380500082480240801d5301ed04803008035a1025ffc80061c3a0800061ab4240012,
  0x80374f004f58803c0811a950020f080280d2a80000e0800b3f007e8c802208038b70026a0801a0ecf84000c08001cd00fc9480d2080316701d470800408016190258d88024080010f080026b0c40e100300c8b80000c05962800080807a69019918802e08032ad002a9c8078099373f00000c82c608040b700158082200c8c4000540814f150000d8801496dc10003a1f539c0078081b4510000b4800c168864000606ff48003272e6d40022084cb010000c080d8080a2b300045080363593f4001a08006b901eb30800c080364f045da88030147038003403ea300066275acc00f22e0be00012c389ec000ab66b080026080001d093f9480960859bc9000190801c080011900c9a88090040e18002414865000680800ef90fee4080160240fc0054080b2fd00023480200802291000dac82bcb91d74013a080132d013040808a0803551004a548016033f00000e,
  0x9ff75c0014b52b84001e2c40d0036a08001c9080030503054d0014050e94002808000b30c0f5480668cdeb80072080037326001c80606ec5a400320806ef30002b08004026e980002080205f0c4694808e08a27d50000188008080094f01e6b880d28bf7cc00460804339012a988002154f7c0046080081505dee8805c08001070800557022ae1001e0815c1f0002d4802465a52c000c080988700083c80a60ad808000e08083dd011ec48010080038b6c8844803e97f180004e088c3c0042087b79f0000e08022080186700b64c800e05060000a208001c1a53734803a0802089001668805008000b30508b880f608087bb000ff482d43424bc000c0800c3100174c80182fc46c000608000b5c174c0800803fcd0001c10000290a0c08801208000430a6aac804a9e5940001e08232e70008748006588788001608010a33b0ed4823a1f867801943970d0005e080723b008ed48056,
  0x804fd9001ce880041cdb50012208135b30000f480461ff3e00054021648007808021f100f0d8803c080002f0800071545851002a01bd14001e0800a8113a10080c2084e0cb00004c8102080296f013568808208001f703bdcc802a08005939aed208012081512700071480b608016f705621080c603128c02260800ab5054918802a0a41d6f00000c804208013911690e0805442ed180006057d8c001408001e70f358480781676b4003a166ce000482935b00066d069ec000c029e440014038e34002208007bb024840803c1a67a8000c0a41f0001e080090532b89c80180801cb7011ab4804e08003d1080055100c2b90026080c461002a94800a08122f9000618804e03a89c0068bda85c001c0d3dc4001e0800233042108801e080ca390085d4801408001eb144c7c801203d8e0004008001372d19e08008030610003608002690250ac800a276ab0016e01d04c0210,
  0x81e31300008080241b6368000c0824ec5000520805a096b5c000a0803f59001758804e091d49900003c802611f0500010080010706b7308006180001d49f2b480080800d85025eac800a0801a7b002ca0800e0c979c004208000d3165c808048193cf0004e078ae4000603e8a80024080001d080009dd67e01007001b5a0011008668570001008006025c9c002a19e02000249a55a8002a1da0ec00480b9eac02c204c6b0005c08064670088b8800cd93b2000060800e2f22f5bc80160800f473766f8804408022250034a08016ba660c0018080033b16b0cc80a4080d8670001b4804c3677c4001808003779013ec8048080002f2be7ec803c1aee24007837e2f40116433df0025c03ee38005c088f09500002080120807ce5001db4800a0800a21488ad8806608003d700582c803003f81c0038080306700839c81c208090fd0001e88018c0e1c80030,
  0x806bbf002254800c0801597012494800a0800f0703291080d22afe7c00020800427005c3880120800a674b2c9c803a08005f30032d0805401ba9803f00800eef002148802c07ee900030085ea390001108048289e8000120c3c98b000004806008210590000ec80480800b23375974800c02851c0010080a59d00ac5c801e36967800c008002390a8b88801e04df94000208018e504d8d880fcd542a000e48b506801380800c8393aec8801008000c7340878802a0804dfb03cfe4801a043600003671da9c00100d5eac005408009350cdf5c80203891bc00247cfeac0012080102500baa0800c6870b8002a0800607008a9480660844c290003c8800620f13400300807e430013e4801e2988400016095a240014080c9af001144805a08b93ef0000288142080219700a0bc83120807f63000b10816e08003cb01e54c809c0367a400080a525400661fb3a00090,
  0x529f8003e0803a5102e25c80460800f6b00168081260a776c00f00805197000e64811c0814ed50002b480040803bcb00420c80300803c7103933c80840800727026b448168026694019808000b3080017f03bd6d0194091071900001c806403972c004433e264003c13c99c004e23e2e0000404db68003808bc765000028801608009c700267c8080417b84002a4d9d58003a78b87400d21ef0f0003e080043f00a98480120800eb70368308034080048b01228880060863cbb0000e4801a2586f800240fa28000c6080f377000824819e080048100654881000c33d8001850cc58003c49d670003008266890000f080120800c110064bc801a18e308002e088719900003c806608000c505cd9082fa081c30d00017481202e19c4006001a0dc0032218de8003c0b1a6000548b6df800120800a9703b9d4800a08003df050280804a0800ef90511548018,
  0x8f349002e40563980016080118d011f94800ca046ac002a2e1af00030586d700038080002f08002d70510a1000a6bb7c4001e08003c73476d08036080006d04b98480020800925188b608012026834004e08007eb022420801e28f99c00de0f0cc800ca5533d40182080047f00ec908012629d4c002e0806a4b003e10808c08077210002988018080d72100027880040e6340001a0cef6c001802c9e4003408014e7057c3c807e0e6a7800a2148e8400060461580020c2fb78004608001cf231324820608243a3000070816808300650005808072036f0401203c9b8c01ce08000711b41c080781000059cd50d08060059cb0000408021c700c31880121b597c003280b880001e2ec0ac000c080154900907c80341977e400961e7f38004e08ba34002a0874f80038d12ce8000a080307100657c804e,
  0x803d0301887080380803f650069e0805ac18c44002811586c002a0800139064cf880300751c80014c64e80005e0a812c00060984a3f000018802c0b73200028ccf0f0004e67aa84000804166c003c08037030018ac806a080510b000e58804e51b964004e267d20007805ded000440e0b18003cdac11002c80800359ac6b608054080413f000f18800e0270dc01620808f53012488801e08004d537fc54802a08039ef0028b880400800d8b00c048803650fff400788ac9cc02e20803b1b0081d880081c961800060497bc000a09bfc73000018800663f90c003e0824f290006b0800a0800287153cfc803e08042dd0003a0806a08055f3000dd480145898dc00a20801981011b60803c080017b0277a88064782be0000c08000a30800239022399002482de800002095e24000a0314b8003c02fc70000c0800be116a1a88144,
  0xceeec0116025af800641b08a000a408004cf09e1b880960acdec00f608059ed001400803008002930109608006105c1c001002baac001801fe6c006c080201d11ba0480320421e80016089aad700005480c6080099b001890806003ad1000660802351035e44815208001e700ade0813015774000c00800c8900534080440841675000098813c1b474000843758e8002c08043b5001c608072086888100016c800c080263b004d4480160800fd30013c880780773b8000608138a7000174803838b3fc00f41c7904000c080067f0148d480a80800f4f0486e4803c1b809400020800053432880806641456c012c26cac400c60801c2b040ab080300d93300004080179f00157880120800347009f24802a08056150003f08044080035f417ff8855e094474001e06ab10003c080636d0004b880041c161000321e24d400360246a00028,
  0x820eb5000998805a6fa7540006190e38002a046174001219910000540802e3f000508800408058c701e090804808003b30fb7c0802a2d87cc003008f4d8700003c8014028e4c00182c1df4009c08001c10ffdfc80120802f5700b008804c08001d33cb640805a0808c5300294c80da287df8002e22929c013208000ad676878803c0811d4d0043e08032080099b0024ac800608004ff01f270803068abb0002e424d94007e0803e1d02f5f880200806155000f588096080175d00269c819c0385d402fc0800d2b16f0048004a538640078031be40084082f35700009c80bc8a8c8c01960816e05001d58801808000a731b9a8806001ada800180800d79002028803e080e0f90002cc8042080010d0a73c880180aacb6f000008803008031190064b88034081d5870002a0801802f130003e8d958c001808000e5cfae74802e548aa8001209279c00c817e27c0130,
  0x80bafd003f6c80ba08605800060999e4003c07911c00120845c5500009081267deb24007a08073e700a99081e4290358014408000d3080023b0dd6a10390080c25300018080540802c0f0011e8805008002a10800355027399002a08006f707277c800c23c32c003c084ee3b000344802a08003d1030400800a19a79c00382e8b8c000c08003ad0cda24803a5f4330008008001d3007bd0800c08000710d379880940805aa1000510803c08001e70d3e48802a0806ee3000f3c80e6080ef930002f88078052aa8004e39b884007c08022e5014634817008007550d0fac82803a1de40002080dfb5000590804808000f101d4a0803056f0c0001e08000ad157054807001a454003008001fda0a274801209876000620801f990860a4800408b955b000054801e08000b5035aa8802008003b970acf880244055b0003a06276c01be08043270033a0805e65bcbc0024087c13f00002480060800355108510802c,
  0x6f6438000608012af165774800208221b100009880283a8b28000208003130d5cc4801c5145cc00020330980054081563d000700802a0800cb3045254805e1860900050080361100083080601eb090004880aa0000a202a0c4015072c1940066287690005201a5ec0038080813100319c80400802881016c1480ae5cc0a001820802d3b00077c81980cf46c03e4080ea4d0061ac800c01efdc00460495c00020051580008e2ecbe4000605bba80002abf634004609225db00001880300505c8000c1791f000620a2897f000014800409015c000608000ad0fd368800808039b3033868803408024190a500080181337700030125e50004208004930f3b1c8072069c18004208005cb04010480200851b4500017c801208008bf0022a080d66b1ec400384cb32c003c7634e4004c0961c6500000c8054,
  0x972fc000c0801fd3002f6481c22288880026a5ffdc00184f33340006c0148002800800397010680807208019c70a68cc803c08012231cd66480321f18c0001ec46e34004049365c002408007d3005dcc81080315b4008c081d1fb00149c80ba08056230214608028080a6cf0037b0802408001e7019c088036087f165000024801e906de0005601a02c00ea08020270061a0800a0829a0d000264804e080946d000e70802602c5c4004e60e318001008023b1001ff880087b7f48008401b4f0005e080302300054c801808dac8f00006c809e62d838002875db18011c081b1630003a0812c0802db500d3788538182658001808111ad001e18801446a6c0003623ae5400407762d40008080527300dd54808e25f8d8000c081428b0010b0800e43d3a40018117e24004c2e9c7400540805a3b02714480a828000039a77348036,
  0x8001df00be4482dc08002690209648026866c2000340824a3d000378804e08173ed0000fc805610e7f0002408088ed008de880883ddda800120ab5dc007a0801d1b006e00801c080219702aa3880d80801f85045d38805a08032350054e4800608007551aab588026080acf700014c8042080120d0011d880c6080098f00524c8078080582700068c800c081908b00019c80540805f3300c7e480060800bcb8d84408186172f0400b8220d7c003c08002cf0187d484ca08d7d8004c080d2170001e0806e08096ef0018c4801808024c508c86c803a097da0002a5171dc001e3586b000420800fe9025d6480180c05640074977944001c080610f000c24801428fd3c0018080959b00c2fc8034080268f0128ac805604c27000460803df3016404800205cd400016080159725f0ec802603fa28007008030d100136880920801369162164805a0800469098530808408332e70007e8805a080bac1009d348058,
  0x8025f90005f080840d5338018c0808b5d00563081440800f670f3e18818c2f2310007e8ae53400c42752a402c08f270c001808000a7080026901621500060800115418af0803c08089c3000808806a0800623023e7480180a6dccb00000c80120800b6f001fb0801e0819cff00018c803c080b9470015b4801a14e4a80006d3c2040004080253105451c800e0835ebd000058802e080150b1e1fec800c28c29c00840802615007d1c815cb9dffc003608001f7079b18833e0812d0d00031480066833f0003c080535d009e98805a0d5afc01b6080015100cb1880f6c6d26400960835a8b0000e0802e414dbc003605f23800360818721002124801808000e92bb24c8006080e0270002108060023850000e2c05ac00420801a870008f0803a0801615000cb4801a01b398000a3ac65c005ac16320003808006cd00e030809c18dc88002a081df1b0000c480dc08043e700fffc81a4,
  0x19a94009654a4a0004ac2507c0024080f06b000134801e01cc18002a08008e90726148018087256300019c80820801237306180800e08009d908453c81263f197800100811be700262880500828f03000188804c080023b0e64c08038098030001c08000ad080024b045e890018033c18004408005810038e0800408007bb6562f8801a0806d3100053c8048241ed40034080ae8b000d7480687d9324026803fa7403a80891eb900003c801408000c1141284803c3d72dc003408036cd02cbec8006081e44f000a3880200800d85002b4880124b997c004245c34000284329f0008c0b2a5d1000008801801cf1800040839ed7000660804213d07c001e0800ec3000f60801e08264a9000b34802c02041c000c6a80bc00300369c4001608009ad415788800806df28002e0800b5101194c806e6b42600028044af000d41020e8001824ada80024,
  0x6201c007e1f1d90009808045ef00064082461387cc00120800c0b10fc708016080151705de0480060803af30004f8802008045c7006a18808e03f9fc01043ed12401b608068bd0047188156086624001c0800e1752998c800ec9e18800f405dd20002a829e840044084650700029c800a387ff0005a443eec006003531c0152080082950fe2881ec802ac0002209a40400360802ba5031710801a0ba6e670000048004033f9c00084aaf4c006c080164f00153480220807fb5004db880029c92b40036082043d0015c8809c0800b511fd480805e02e7dc003c0805ae5008a3c80060800d81009540800608d6d9f00003c80080800649019cf48034021b4c001806a7c400384b238c003408130af0002dc803208003fb004ed0804c564dc80084335e50028e4c8fe400ba080003d135f60826408002d72bfde8800223bf240004,
  0x1d814002056bcc4001e55e1f00046139ee400b4080008b57b3f4804a02b97802403eb13802140802beb03114080380839cc1000490800c01a6a800a80813c8700012880160807f4300099c803c086b7cd00012c80a80801db300138c80aaccd2a000180800593007150802e08038c9051a5c801408388db0000ac8024d116c400300ea6a400060dc37800be248d0c00060849a7100003080360804be5008e14802a042db00020080045505e5508010021c30001408951801780804b4900a0f880380835eeb0008488058022e7800842c01f0002a080085100447c8174560a0c0324470844001a08052a5000b3880100800469005a788012081e2410008648020028064009a05a120004408009a914e3b8801e0800f253b6764806644b19000420801ca50c623c801808a703b00005c802408dcf9700001480161ff3c80014058300000a,
  0x3aad000180801c81000c00805601a87c00540351140118080ebed006024804a08338f3000068802acd6814000608d47800040805a6700888080447fdf98003a0809b170001a4805008001c91268e4806408001010800287057d1500320803f6700296880288b31e80002080035f00a28c801c081b4a5001cd4800c32fc04001a080074f0088a080900ad740001c4f9ea8002616ac5400463045f0005c08000970186c8801685638c0030c9faa400a8124ee4024021288c02d6080e471000ff0800e083ffd7000274802408028df0021ac801e1d82b0003c06317800a005f2f8004a080154901a36c8022080044f015840804808001390b26b080202bc8100016c565bc0056080004f08000c50ad6d90090080618b000368800639deec001608046d3002040811a0d81d400081796b4001e27eec0003c069008000c1857700022,
  0x801b6b09f330802a0803a6d00165c800203de5800100802c69000708800e08670c9000164805808023f90841148006a229a0007879f0500006081dff5000bac80180800b890473ac80660800829033f18809008003d701aaa8808a10e5f4039e08041930005d88016080046300c68480146767cc0040072dd400440800e17001c9c800c106a24004008412c00240813a9900018c806e06c320000408005cb0b3b08800c0800095159f0080440800d1f06ef18802e081507300024c801e154f200012058e24000608003fb163b30806e3b1b6c001660001800680fd5f8003c08001c100f7a0801203b66c00940808da7006e64802a0267c0004e6d0bb40090080045d00d884800e0e69780046095774500000c80240831d8300020480300816cdf0011048074c7705c001e0801ead00f5b084c008037d5016b90803608050c9001254800e31ecf8007e02b22c002e,
  0x80065b01cef082d60828ac9000174800e91e9c8000c18475000181dcec000120801d09026e0c8034081a6050003cc802c0800c07544ea4801008028d900c45c8054099cbe5000024800232df7000160803d6f0084b4800208007db0fc460800a0800e870093cc801486c42c001090e99400720814d850004e080240800059029a18801408af14d00005080780800b231ecbc08066080588d003014815a100000bcf264081a605e6b4001208001f30076f08466080b6a500077480060803833035a48800c080003b063c60801e0801241006a5c80440800949b2c6f4800c080002f1436a480520802e57000de0800864ab7000064e808c009c0800191013e648022084d4dd000318803608048a10028a4801e02cfa000740800fbb0029388066080143b032d3481380814fe7000ff4808e2039a000440a3914900000880243788f000281e66c000060800bb701251c810e23f718003c0802c77003d208056080069d01502c8082,
  0x61218000e080691701f7cc8070081177d003b04813a558518009c036ef0001c08001c100bda8801e08e5e19000024801e04fda0005c0800bb902eb98802e0800089080049302ad1500a4077e9401d408152c900013c84bc080a1ab00022c802808004e103bd84804a08099910001c0800c08013af01f6a880042eeba0001a02a134000a0290b80018081401100103880061769ac00140800b7b0013c48076bb6068003c051c90006603aa34000e0804b8002844cbf80026056e1c001c020904002a024780001a08001a360733480820301c8000e1f0094002801fa1c0006047b5000067d8a7c000e95b88800040800e2f210c60805607c214002810ed8c004208001a50447608038085d1bb000050800a0c38340036080006d074c10801a0813391001a2c80dc8a05ac026a0828835000bd081fe53f1cc00d2,
  0x821b750001a4800212da300048223a0000b8082eb790006308146166c4c018a080055d428130814a126924001417b4ec00040813b3d0002c4802008060110010fc80dc082223700132c80500ce014001e0839c610003b8805a32080400280800281096a74802c095859f00003480180827f31000a34801e080058f0c1d30800608032cf0015ac802a0b5db0004601c854000e0808e73000c888022080017507611c806e08004a3c50db8800c0c6430004e0804dcf0009dc802a081c489000fa080122a26240066ae0d30002222ffbc00060800d3f0010e0804e01baec00cc089b3bd00005480421296d8002472d86000780800dc702d9908470061c10007cc717d800240801e0b1644f0807a1a7eec003a0866ba1000168808013d278002e08008690030b480269b9200002402b928005a08a06370000bc801668c83800120d45ec001e,
  0x91ffbc009e0803e0f00ebf0804608061390008ac8032024d60006401cea8009001cfc8002474d6f000b48f2578043228b17400321ff000006c03da38000a42780c0024a2516c00900800185d1a5f480de0882981000030803237b764001e08007b5248a70801214ae3c005827bdfc000e080177b0090a0801808016db00ae5080366c449c0084bf10c400180803979000c6480044729740008028fb4005a01d9c00094080005308001392b6849004808001fd007e188224080394102d34081e4082ab530001088044742ed000040800a570020288092080175d0ef81c800417202c006806718400960800f0d000f4080b4080251900177880ba080438b0006ac8058c4308c00a20a7d3000120800bb902331c800c92e61400421e02d00018232380000823093000100283b000b0047510002e,
  0x80004928dafc800c08038dd04c56c801206cc78000c080006b08ab70805036ca70009611c1a404a2190380004808000e915da1080260801cb71c86dc800a0802e9d01749080b6080037348f904801e08009d9002698802208005cb0416c480c2081f9f9000260807809c54cf000010802269d4c4000c0838cd700024c80563b0d08008a0804969001a248022359610001408018a70c50c8804c07f29000020801003068c5480760800727027ae080240420780006080006508001150751d5002c0256640118089c4310000fc815e360838009a080acd90002f4821208038a7000c50818aaaf1b400300662c400680b878c00400800607012dbc800e08005030d6f7080a2bc70d40042094a980016084759900014480261899d0001e03eddc0004080861700126c805a080013d11e3088060086f737000078801208003dfa95c24801a0800397013700800608003c7194f74800c05b5d40028,
  0x80079f2605c080460efc7c00120541b000500802b3f020cf080342822880026083054700097c80822021b8009008106610049f8805a0812509001fec80da9632f0006608018070014cc807e081d4ad0009c8801e08001eb0800287030e2d01b4080005904c83c80060811bc7000168800c08025310494a0801e076b5400501024cc00de3c34e8005ad45aa401d20802047018c90803205529400220822ced000408817008001a531d9a880461dd3cc006608015d700e550800607722c0008207e6c001008001e700ac7480860800d3d4d3368804c0804f3f0108f080ba611a0c00ea0517c801a0020af800163c993c006c080359903825c802608004c134e0888024080bfa10017b0810c0800a1f13bfd8803e05676400182f2a3c00700800175011544801403c85c000c0bb4c6b0000048028080501b031494805c0317e400762aa128001e068514006c,
  0x46a480088080037307d1a8805c08de0000180829f2f00007080360807dbf014c8c80224c7e200042080033d2ed4b4801a0a50e80022045624004208003350056a0801239780c004e082f7df0001e080a81bf2d0006e080010f00e6248040bf3424004208003d10dcbf080ce04439c003c6026bc03de0867361000160804602ecec0012076350003e6b0914002812bab4000e090c38001e1ef1fc0028080d8bf00096c80243c4b2400a868bca40008080006107a51c80220824bc9000b10804e05b53c008a256f20000e081ac5d0002d4803005bf3c00248f5ec400ca0806d39011f58812c0803b0300f4b080d20800eef00684c80da5550b800820801f67017eec80f0081ca7d00008482580800067023e8c802a08026c90013b08044445388002404fbe000cc1e6d7800664ad40400180d844c0006,
  0x4f6cc00463967b000680800aa9080c8080520800af300d3a4806e9f3d0000220805fe7000f9c804208008dd747f4880e008000ad01ba88828e080015196c604804859725c00120c2468002e080c42d000dec8030080e3c50026c4805639b7400022082413100051c800608005151728f0805a2f7dec034a08002bd696dd880220800841007e9c8014b3d9dc001e19d900002e0803c850040ec800208809ef00002080d29e85dc002e080022d0071a0803203eb04001601f1d0000c08017bf05a40880aa065b54000a0800071026790801a01f30c0004088a3c500009c80ba080038b008760805a0801b4700390c80240800065391914810837911c0194080003d4dde54847e0800923751a1080a201edec00060826f210005a0800202686400060801021005b10801008000d36b4570802c01ecc8008ec3c6fc00143213c4001208000e505ff30800a0801c8b0acac4804a,
  0x6b5030000c0801951044198802822b6a80020170978003612281c002a0802d1d067b38810c7fa8b000fc0698e8025a3daf44000c0838b4004608002ab2c34608090080179b12c840800e0800e9b0025fc80101d5aac001403c69400280c243c001e5f0850001e080002f08002f90fed9d002008146c50001cc80a80272fc004c07833c00080800bdd003a24809408080ab013efc8008ccf124005e083f7a900004880f015e7780044074680000a080155f227acc81da113388037a33f48400b20da5e0007eb5ab740048080491f00f4ec8018080351d011ed480063cecb80008080db6b005878802a0bb51c001e36a85800287ad16800023154c400c408009c700d2fc80380800de700812c801801d0e4003c080472900032c809a0281d000060802f1100090c803e08001150544e8802a0800e270271ac800c,
  0x80006d0800397084aa900be080d8e90004748048081489f002b8c806268477800a2080349100a2dc810c019974004a348778020e08013f918036c832c08024dd06dea480a8080217d000c94803c08001f709167c803a080c7a500028880420800f5b001254801a08006fd0d6c90800408002bd02ea588030080326301a2388038080177700e69880f008016eb002398800c0801f0f02be80804808000ef01ae7080100817131000bd080d808009770c6ea080120801a9309d164802408043a90003cc800c086fea100003c8008154454001608001bb11a120802c020498004e0800f070e9894833a080160904d65880a4214ff00024026648000a0803aa5000444801e7bb328005008014b100882880ca0800a615c711480d40227740052081296100118880d801a2980054080dcb50014408054baeec8003e080062b288a84803408002873b2614806608025b1018438801ac96904002a0801693000b60801c0802a8300313880f826a1280084,
  0x1b3e0001610a7b4000e1bb6f80004221f70006008034570410d0803801e760001e26585c0012029080004c01e4c80056084159700028480360630d000160889ab900012c800c3f9444004e0802875024db080480801b91001260801a78655c002e05dbd00008705340004c06ddb80054a5b580001e2d6d2c0078466e6c04b208003a1019030800402b998000208028db0187f4803c63469c000c0222bc001e0813e3100378880820803b2300276c8008080082108ccbc821008066410007c480a60829f2300040880680803599000568802208035ef0024fc8008dad464000a080184d00c4e080120750b4000c09200d300003c80500caef400540807e2900e92c802808018c100180c803012e694002608061c901fae08004080e39f000318803608298b70000fc802c08022b70bc5c4800c2ed78c002e0802519007da08014,
  0x16ea3800740803d21001400807808007ed0d6ab08028080006708001b7122dc1001e08001e7008dcc802a0f3e70008c6ef00801aa590ecc03ba0801d3f0971f0804c046608002403dad0001208004451b5ebc802a080335f0007c880420827f4d00012c803008012cd124a64805c421b5c001c088fa1700011480d8d5aa64004e0800449021df880200bf7f8002296aaf400021527500046034a94002a43377000260800dd3008c8c803cbb1e1c00160802669015780800c0800709006e58800e080af13000b6c8018080069d2751bc802e0809053009b408020080050b012980802a08001cd0e326c806c080b1b9000eec805e08003cb00d9c880060cf51c003c0804db3009024800c4ef384005a38f6e80026080065b0063ec810c2353a4005c0800dc900bbe4806408003b902da148140024eb40472080091d7a6d00803c08041110168a8804299798c010a97f2700048,
  0x11013c001404c1cc005e08a68f50000d880a408c58d9000040801608007450653ac813208016f9029e50802c404e88013e58e00402389bdc3c003e78ffb00082067074001a0aa3f8000c080047f554560801c0404280002390cc4001e080413f001108802801cf98006e9af36c000483706c00140807e9100025c802201a688006004fed8007e0801e3d00c15c8020080646700133c8066075d40013c080fb4d00151881bc392670033229be9400460bf0a0001a08000f101717c807008433db00003c80260803f0d004d00802808001eb00c450805a0806fb5005004800208021950012e880400822e850000a8801208007e1002b4480782612ac0006080269b03625880981d0fd8000a0805347000b0480140800fb300869c803608001390800511026f8100901932e000060870a2f00002c809c0737e4007001d97c002008339f1000164800a,
  0x800f07008840800c5502b800780801aad01850880dc0800d8509a80080300800eb74bbd60805408085b700da28801a0801d9f03d00480cc0b5cb4001c1bdf74004e0801e010a8048800c08005030330c080d8080004f0800053043651000c0502f8000c3331e0009e038b1c001e02ff08001c04c7d0002c08048010025b8801607eec40030080bd4f00087c8012428808006608126410019ec8060755ff400b60800805446330803a0801c8d155a3c80200801e89008264802808001c108001f70adfad00082a83ec002e202d400068093e85300001081180804357000e4080cc0800eb1004638818808001fd00db6882ca11fdac004c09f896500000c80500c42463000004805e0814def0014d0805c0821de7000a28800a081ef290010a4800c08002cf2528ac8006d9dca00006a60e84001208008dd040710802629f55400ae0800b8d0060f880b4080ce4d0002e0804208e1d6f0000148040080048b00393c8078,
  0x83333700009480240803cbf00238c800c08002b300fea48064535314003e08013810022188076080228700edb4810208000c1080010f3baee9003205521c001608055c9001bd8805a0807e01005bd480600837a6f000324801408022e1000824800c080032b0bbae4802a0804d590213208066080092f001bdc8024c2241400480a894c02a00800e5955237c834e56bee0001c080122b0419e8800c357c30005008004632c19b080221c15bc00120825b31000af8800202b57c001208076c30008e080420801f39024974807ccdee4c004e20dac8001816f60800c85f77a8004e01eb0c002a029c68002e080004f17127c806c08e70400321eefc0006a080006134767c80ec08236ed0002e4807c080bd67002604801815c114003208002b39d44b88004080096b008d008006020f340048080146f05be3c80540800dd348d95c808c082d6b9000a54827008005a743d6148276076148000c,
  0x2eea8000422199cc000c10578c001a08d7f000420800e170fc31c807608001b101854080de6e61fc00422814000078080002508003370854d1006e01b63402e8080283f04dd748006080006523f078803408007f70131108020464ef0001c039bb8001a0801693001574800c5f862400660800883005ba080120800593002c7480ee222a200068c8e2b000280800709075cc0800c0800d3d002778801212f27c008a08003a9685bf0800e0a3744024010000b501507c804079709400420802bf306a590801203eba400027a0f080094d9bf000036c3b1fc001a0808587000c20802a08008db4856848028080001f080021d1169950012080ecf30015488024c65310009e99532403820829a070002d08008080052701e100807803e63000a6c3f32400780a22f4001207cb30001e0801393001254806c0efd6c0012063cd80056,
  0x8003df009aa8804608360e3000054808c0ebe3400520822e790001e080620803d1f00c5fc801008009d96c6c6c8006080003d07c830802645d6e4002802f84400145c634400a20cbc780030080163300384880d808005170dc31880460b02a400720801df900f8b8802a08000131b65ac8324080a459002c7c80e492a804006608001610c3468802c0801a21006fa080900937c0008a0812ae7003e6c807c0800a9907050c804409ae7c900001c80060803701010fa0800c086173b000028809a29d954000e0808923000358802821217800380ddb88006c0800bf5060e6081b432581800840ef3d00026c3ec8c01c8080006d080010d068195001208006d9002ed08066080092b0a783480368b7bd800663c457400180ffb24003a1856b80024080202d0054c0804a08030cb0006d480120801597000de8802237275c00ba080013320dff0821075ba3000060803cb50027fc80d2,
  0x80ad53000690801e4b738c0048086ce5900018c803e08015c103d448804e05cc3c05da25f0f8002626f08c00060801e71016700800a7051740036080079f52128080ae0b2554002a0803659000ab0801204e054000608060d90052e080860802209009b5c8010175224000602dee80032a6f2bc0022080031d00edc0800c024e2800b608041bd00b65c80100800e8700fb34801401d1340006087489d000088801c080026b0956d080da08b4665000064802a02cb580070080f58300364880064bbc34001208007c969f948803e080e42b000b2c803a080022335bba8810e35ea7c03f808001cf01351c80280805beb01f53c806c12549c00420802353068d908060081d945000150800e1bd8f4005e0895db5000018802a0804b250158f480ce7686f800360800b2d06c0f4804204ca180048100013902b2b880241ee9e0001008004c1151c80801401f2080018,
  0x8115e7000720812008000b3050be0816808000ef1bd050804402885801b4cacaa002520a4fdc001a2d23a80006024dc400480460f4002808028d5001764800214b2880012869bb4004e054a880030080016101db488010080052f3659588038025f58000c08028f7001070802e18c7ec000e7443b8000a2f10e4004e08004631b6c7880f818d5b8019e0800a990beebc800a0801b5900f288800808002e71ab7d8801862f0d805fa0818d4004608008dd015e588006080931100585c80800800a8506b8f4802e078fc00072082987500008480140a8f44003c1029c40018310d9c002e20703000065a0b3400424dc2e0001e047a54001e080017f0161e8802008059e9001528808e55c9d4004a0800e2116c0188040080151100262880320801aab0175c480300802e6f006a0480220800989132ab0804a0ba5b40016,
  0x801b370026208078080587b00d43080960248ec020808d57c002a4300200038b8af900006080aced0091e4801c08091bb000eac800c86b9bc0026147ea801c2044b1c0082080085d02c7c080a80800097080036d0c34b1001e05e34400e4080b647000b34800605346000f0080069d304e00807225ff8c0038cf8fec00240809fc10002bc80284b470400440802429000964801808036e9001034805a3243b80012080067f137194857a08000e9080042d025f51000608078a100060c80e60800e71007088800406b3100006bb9d940014085b93f00002c8052080157f002b98802602d3dc00f60f1520000406d1b8002a08004091ba5e4801e0803f7d000708805a082a27700021c800208001cd21ec308012307ec4001204c778001808001bb008198800628a95c000c080ce7d00143c80280800101080019905489501520803b9b016dc080ae7e6884001c291ef40066,
  0x8bba801b805c1f8005839ebf8001410001611d72c0804e5a80cc01300800971347a3c807a0803d0d024c1080d8080009701d7e08016030dd40032d54cd0000c082577d00077880121458dc00c408025190048b4807e0809c67007d708026078d040084774e1400b8080269f00291c81821363a800b20807e6700033c8024b0c3dc012608004fd00b430802a086ab770000cc8038080ff0d0002448048040fcc00ca7830780090b5d8c801d60322cc005408054f700313480061c97180018a04ed8003c0801a3f055900801002502000540804d9b00505880240d2cf000240dbfa800620802947009994802a08066d100abb0800608003df8d9fdc809a080051b020cd0800643c61400260fad680042629d440054088bf5d000094808406a1e400cc1cecf401961000017168000803007f4a000180800e57010e908008,
  0xd6db8006808054e9016bf8800c2683000022022c8c002409504b100000c801462576c00c60455c0021c08d9685000068802a01f8f400040a6e0c00720815b0b0006488048080116f0da418800801e1e8001c1918b0002a37c11c003c0800e2f04041c803008595bd00003c800e08003fb0782688004081ac950002a08006080f4210043a480300800d87003f3c8030080016100a2e480140907125000014809608000b3025d00802806d290000804e3a000701370400140080038f009c40805e2543ac001808011590067ec802a08005ab24cc0080020e1e8c011e080177b014c40836c3f9438002c08003ad0f7f90811813b120006005412000061a7b4c00087a66a40010080486d000c3c80900800a2100393c803208003b305dfe0802808a0fab0000908038080018534b0a0801238711c006a658188003e01d2cc001808dfca900005c803a,
  0x80250100f5c882d0236b58001803a64800220225cc000c080223900300c801808007379fdeb4800e08000b5244e40804208018f5003bb480a85d34fc001663e940035c02996800a801c828001c08000895ea100803c0dad18005408058030002a0805408000f10fed48804201f5fc000608002ab023988802a08c544003860bf54000a81a77000020800f4d00c8b4800a1145b800a81560d800a2496e0c016a084561f00017080164f0c4400080e4c7c00240fdcf40082080051537b168808c082a9000044d50680008080021d01b698805e0808041004f8c80f008008e1392bd480ba0801669000d98809808020e3016228800a3bd3240002081997f001fc0802203d584001e15ffc000781cb210003e0b3a4c03540803637000854804c0e6f9400326926900028080e4c7001020800209dd8c003a,
  0xcc06900006086685900006c80240810585002a0c80060800dd50011d0802c040e08003a48a61400a208000899206a080120872ceb00006c804408016d30012ac800a3f0de0003008003e52d144082de0801fd3001aec80a2427940003a080db91001c4480300803c5300ed6c8062080038f027ea880b4080634f000d4081680a7ef00004081dabb0001c8800205101400940800685004eb480660817b39000b7080304b5790004201ac4c002432e41c00420800bdd00b0408002080003b080017b03e45d00100800eef0454ec8014080116f207dfc80460800f590e16d880240800cbb004aa08068080157f00dd30803609296c00d20813b6b00044081ae080844f000aec8182a22c2000044fc57800321ed79c000c0807895000fbc801e02eee0002e08000c5194f4c8036080b07b00af388026080a7950006648094050dfc003608005e700a96880b4024d50006eb5ae7c001008001cf5b4ab4806e,
  0x3b62800860d2f94015c0817671001894808e080028318a39880561b8bf4007608004a301efc081be080b3ed004c2481863b88580018023f68002208012970023048006080010f00d428801e080007f06e1e480060ed750001e1a625c001820cc1c005601cd38000608002830800359008aad001c0b295c0018087a8510000cc80240806c35002d9c805a08002b30142c8805408004cd2388c0800608040df033024804808018c100155480ae05e578009e0819517000ecc80100aa634001a28c2080010080028701ed98800c132a8000620803d97006c5c80645d582c00020801393008ff080a00800233027930803001d9700020079f1000280800239885b4080600802947011a0080c20804f630005fc81d40638bc020a08058c700074080de1ae094001e0801655003e18806c0802b4b0008f0803c080b3870058a880c40801915000b1080240801cb70155e88068080f79d0007e88004,
  0x11e40c001c07b69c00147517b4003c129c4c000c0803871058ab48096129c5000063159dc0016080041900895880140806fe90037f0800408056890003d8805008007b500f968801e08001af01495c81d4117d34003008b0ef90000148070138aa4001201b8a0007a08005c900b69c801c01a9640066080015d068478800802055800840800125013610802443c8c80036080083308008db001c7d024c08ea16300001481ba4e85b0001a0800fa7003ca4801008024fb0053648042157ae800fcb67b4000080803491021f70803408004c1003498802a18777c00780c279c00060801387032d488066080047f4875fc814c19385c00180800935007acc80469a17780114636ed0006808004cf004c60802a03677c000c0859ac003408009e30025ec80bc9853ac000a08008a5026100803808002bd2837b0803c08005f377d1d8801871cf180058,
  0xab84c0066080090502f4308078147c000006026ba4001e031908004808017231de728801e18f3e4001e0801c7302f0d080300805b1901fc50802a08050ef0051cc807208007d3018a08806008005ad0d0ae88032084364f00042481860804c150025a8801c08006c5120e70807801b24000060800e7d001e9c85cc5a0f04000c03ff34000a0800a8b1077f080180802a4f0020408050098feab0000208012081c7d100007c80340800bcf0d170c8018080836f000534800c02b7dc003c11664c00120801b2311871080566dec5c00220213c0000c311e380002080035505d02c80120806a8d000280801609bcf400080adffc000c0293d40016080002908000590dec01002403121800180800be90098e880ba090bdc01bc080295d002ba480e41351a40128082f0f50002d4807e1b0ab800040800ab521d380825e0839923000054801208003a1096de0801ad3e0340090,
  0x112b7800680f1318009ada8044002a08001f70398a0801208001c12aa794807e05b800009cb2cc080018020c5800422ff10c001e080167529812880680d7b2800b2c7e36c006004c6a4001a050930002487be78001610716c005c0805c4b000c4c8012024fa0000627cddc007206d310009ccb3a380016032c1c00c20268e800be1000013c558548146080024b2fc380837808009ad160f9080cc08026dd000e7880ba1edeac00221a904000120800c11007a9480f00816ae300030c801e08000d3048300800e080015d5f7164800409b332300000c801e0800e9b01506080cc0f1b48004203b2d40020035f84001252bfe0002a12037c004608005b318bdc080440800cc70997188048080959f002698800a080071f046dac806808268d3000cc4804e0804627000ea88010043428000c8a0b10005a,
  0x279500004c02bba8003008fca4b00004880149145a0005a0819a1b00010c801c080035f00614480a8080021d75065480320862c0004608007c92b164c80060807415000d38804aa80ed4010614e308000203cf74005a0800e2f000fb08066086b64b0002148064120e34003c14d27c00e0151294029e0800cb903ae78807e2d273c01220805f27000b98800617582c005808016d3002a24800608001f30426c080240800dfd0327a8800208025f9006a84801008003fb00900c800e1d10580076082af0100065480cc437784001a0800283034d0082700803bb9003c2080360c70a2f000004802a0588e0001e0b4d0c0004080468b00b28c803208006d9002138801c0800c91003a80800647bfd400380800f430023d4804655f728048e3a0c3c00e408ef04000a080035f014580803608634c002014383400121221100016080220f00f5c48006,
  0x2e4f400203917b400a8c38dd400be928500002c085db930001a880c413c9e0000e07e22c002a558eb000120bee64003a33538800bc08d8e000cc0800c89092b48819c0218100090080085d025a70800e1e5f2400ee6f2a48000e08014a1001b74812608162df000d90801008015910d503080184200000066081193300021c811608400c100003880840804fa500640081fe0800bdd00e114803008379190000a4802808a9bcb000024800c08003974a838c801270f518001ac0311c00724000002080009d99d2ef401686b6a4000c765c24001e758b80032c08e062900005880120801f510036348046080040f08c92880087cfcb800a2080ac15000a0c801608cd1f300001880781d8c080006080017fa55dfc800e4458a00028080207d0032d080263f2bfc004c4530fc0092362968001c080037303baf0806008002870501f080c8,
  0x81c3af000a28813e0c2b34001802c0bc003408006b92dd59c805a0801b370010508060089a9f90000f080086a4600002208220690002c4803808004e101060481b408001670b199c80f625a8c80032077aec000a08057610043808044081dad70002688006026cd40024040f9c001e0800a9305ccd880180804771000da8805808b3953000048805602f62c002a0ed0f8003a06b5a400200801567001dec8040233f94002c0803dab0088348042081ec0b000388805e0793a400a2080fbb7002058803e0800bc006a3ac3f8000c057030004408000e5013fa8800c080310900253080460801b3102259c800e08006470045588010da5bd800723b0cdc00560fea8804ba02907c00784d3dfc00083fb5e40018083270b00020c804282b8900028080006104a820801808001d303957080a80801ec70268e0802a035424001e080108700d0508042,
  0x80d709000c4880920bba2400540808e2500068c800a0805035000588812e096a49700002c8040080011b3ae5ac80746caec4003a080026bd8ed0080320800dbd1b0c34800c05fc0c003c01d65400e408017e100250480c0100096b00cfa48042068ec0002808010fd035070804a080cbdd001864803a2287680024056b20000605b9d4013e02a8e8004e5973240068c91664001038465400500800edb0bfa2c80460805c4d00bd60827808001df39203081f0044cd00024094a880008174dd8000a04f884005cb812040024082182300044c807608009eb8c6868801e23754c0006175b300006080a0bd000d5c8062080a3fd001ba0808208000470cfaec80b40804ac303624c802401d25c000e08006830ec3f0800c090db810000288030080043f786058802a2b5c14008208006530106808068040df000a00800151183090805a08009c700258c8092,
  0x80d9b5002a54813a08000950adf388016083945d00005480442e44640030b38864002a0809311000b2080600de6e0000a0899ac005608000e916252080120803d33000ed48084254b9c00189c5da40004871974002608b37190000508030043d9000a008017770125d0803608007cf00785480202b6bc40046080089f0041588006080080f2dfd5c803633d3e000563a53a400ac2b908c006202c8580016097584007a0800b5d102c38807608022750031a483d2d04c8801800801da7001b18800e79c14400dc08009ad06729c801a2a9aa00058080335b0242d0801a08bc4c0004094b08d00000c8042129f90000203d7d4000a08002cf00bdd880080806be1003478802808037a302a168802c129f2000460564cc0014028cac000609716a1000020801e0800329023a94805ece0b68009e08726c008a080d5970005488040,
  0xa53c7000ba60296c007008002c500b55c800c083617f000054800608006493b5038807808000b501add880020b3f8c005827153c0062090950007008001af00cd50803608031db07d1848008502064002e08017a5001758802408001a30119d0808c0406b8003a08019a91bd31480601ae164000e1de198044e1898ac004e4d1d5000120807d9f005fdc80362b5960001e62ae7c00320820d01000e80804e08010fd002104804e08004ff0098088058080033b00586881b203865400a6080009508004cd022a59001a080022d05bc94800408006fb29f76c807a08009710021e88034080acf10016b08008056a400016c70c74003e080b0fb000368801804b278000408001f300c06080300800fd10375008048029fd000080357a000120809b9f003a3c80221a8ea8007a3c6b54001008002f901ea8c80720809caf00360081e809c37000340801993073a588306,
  0x1b094003638ad180100d14318026637a71400720804be5000ef88016d9551c0002080011508c378804c0cc8a00038080ba5f00017080060814107000104801e0802f050006b88012080280701e0c4805e081f2fb0002e88024080005308000610838810032080289f00104c807e0809f370023e08030101fc0000604da5c000409e738100000c801ac962c8005a0801c1300190481180807a2300c4148108049d6400a20800e2f0060c081aa080023b01889480cc5cdc84001e08166a50000a8800e08049ab000bb480066a0f1000300800469a87c10807611637c00440804a5d00073c802808000a72b082480a4080f7b1005c0c800618d888001e019a5c0036b26730001e03905c00ee08020c51065a8806e0804ce100b89c82aa080760f0023b8801a04609400544c57c4000a0e8368003e17392c003a4c5d08005008341270007b8814a056d1c00a2,
  0x80d355002bec802a080035f066ba0809e08009ad00ce6c807e0801ad5002ca880820803bad005484803e0800dff0774e8808208639a100003c80180387cc00240f14dc004e1a4450002c02dc38006a0802cb300063c802002a0bc005e081a9a70000a8817c0800ec305129081d2955a4c00c208004090043788094100006152416080ec080a4630004a88054caf5e0001c086628004a0800653011af4801c4bebd400aa085c01500012881c2083559100073c8034036b1c00ae08008db00c5408038321010000a04917c001a0800a7f0461188004080093500240080928862740040085e5a7000084807208046e503049880200c3e38001c080aba7009f00805c080d1bd0010188094064fe0024008006d900ca2080180800059059310808c081ab8d000b0880060804159002804802408013870011e4800a112dd0005c0802ea3013198801c034800001203f4d400ea4802b80062,
  0x800a3100329481fa080122305ec308094080026908f6b8806e8359e4004e369070002a080021d11a20c802a080124700e8b880461c503c004403d4cc00520802db5024ff0800eb11a740004099a50700000c801e080063d03423081a4076f68019a080a27d0006c480ca08d5919000060803c080406103af688042083f8dd00003c8044d150ac0006a4767000040805e210006d88068236a58008854e47800022180a4000c080142f13a91480d208028ed000ae88060080b5d5000c988232082434d0000b480020800097085000803c080013d0c03b88010c27828000604b1d400140802dc700092c80240343dc00041396d4003808180170002e480c00bbce25000004800ca11cf4005e0bf8e000680c13f0017425b03802b60713940006080062f008af0803602b56c005c0aea4c002208000fb09496880062b9134002031f97c0064,
  0x8045c7004940807201c6ac00fc2b38ec007208010c1097480803a03d674000c08004b10775d480f608068e10108d880480199f8001e0802a6d0023c4815001df64002a0800301706bd8803602544c0036407c10000e428aac0058410ab4018e0820fdb00063880de0800493030ee4801601a8e00066080009704916480180e010c000e203698004c0803f3d0413d0800c08298e5000078801e0802653001b6c801e0800b470b36a080300b1f00008657e864003c7b94fc003a0879e7900007880360801085001c74807804ed8c001a08006534bbb58800a47d36c003008026cb0e59bc8302081124f000100801608001cda7c6dc8036080b4f70015d880060ba3240012060df8000e01cdbc002e0ac14000480806c5f000a50800209e114000606d1200078080dfa30007708006caf22c001c06f69c004e080008b080021d0d197100c6,
  0x8043ed000630803e02ebbc001c0809df10020c4802a21748800080801bc50018e880f4080f8f90006f0816e1299e4026608636b50000588084080060705a520803608039eb007fdc80221a5230002008029ab05adf0803a0800d8b01fe548032dbbc980012080b6b30071d48046038bf800200801ab1000ab8803010637800340f432000021ca9fc004039735c00200196f401ce0814f21000200806a0804787000d1480060e106001440325f8010a042274020e08476e1000078800c080eaad0045308092083436300030480702d2f9401528de1c800401b1788001409070000420802a8303c5748006a82b3000280879c6700012080440b29c8f000008800a589d4c008402db4c0086068c30002228ce9c003208000d3080050b014f0901b00210f801d20487ec003c0802c8700378c803e6ed730004619ef840002,
  0x80011b0204008006080044fb9cd6c8018080051b006e9480180828dad0001ec8012100590005408017330022c8807208007e109b754801820d0cc0062080025f009a10803a0802ba30315cc800c08025730007448002080062b08007ed0023e1000604efec003676e33800780d66e8001c01fa400054026f58004408004eb0f13f081721233e40044080010d06025c80300800869008aec807008002a57b84b481025905200014080305b0384e8801808c0a8000601ed1c007e1af38004780800e6b146f1080660893dc012e04c9a8006c0800d2b00faf0800408000e3144f788068080b9f9005548800a08198fd0000e4800e10e4b800480801a51015e98801808825d1000038804c0972900030081d7fd0002108006081a57f0002048018081d5e50010bc803e08005cf06b6a880125b9e9400420800355cac19080c40fcf78010813168801561070ac004a08009eb00b7f88004,
  0x1c598000463279cc006c0804513001674800c080012535d39c81a4080018d0128f4801208053f5000978801a0802429068dd48018c23aec0006080179b0105e880460934a8f00000c806c04a184008010b5e4000c0805f7b006c648070028a04024e08041ab034ed080540801a870013588004080da5d000180803ea6dc24003603d648013608084e300d7048146088bcb7000020827408000590477d8801208012b934e1448018839ae4000e0803c4300ce48807217b8f4004208134090012e08028084c3f700003080060804813003f3c800e57f598002408001c13e73e0804c080468d001e78804a0e113c002457c22c005219bd08008a0800653080091d00281500a4085b517000034803ca27d0c01aa0800083080033b0406a1004e1f829c001003f23400f608075a70017e88018080013d011da88042653de400140a9ed4031e188ce0010802327000420806ccb001d148046,
  0x826585000310812c0814cdd000d88800a08022f7007ac48024135dbc003c6c2c1c0018080044308005f300894d000604f8a800660809025000f84802a081b3b3001a288030b19c7800480806b1101bc4880120828c610005f480086d2c340190080049301683c8012181fe0003c08039250007388020080018500bab8802208058b50049bc8380048cc400e80800175024ccc80561ecf880004080739f00b760804208038c5004f44800e080d5f5000580802e08065110078cc802a080045510f590801e0804be3000a8c804a3cf800001c0801e2f028ab880260800655118dfc80160802f4d087f308042514404006608011f501fe00800808009c70332908034080042d080059f00499900aa08010b10684ac801c0b1c3c000e08071e10002208060080085f6713e080ae08006b906ebdc806c5454340078501dc4000a08014e700787882e40800665006d60826408285710008c880460822bef00011480140837b7f00046c800a0801ad505d1508008,
  0x7085c006c01a374018408b8aef0000248006269e080074081fba7000dc0800a080013908004cd01d845002cc14174002408007790229348016095fa0029c080ceb7001e2881e4049c20000e189a3c0022bf7300001e0ba5dc00140a3a14001c080014b06cf0c803c5b7214003008006b92fd57c80500803d7b00d51c807008003ad33f3248002277898000a01a30400842f6e5c0050080774b00178c801e08001bb012a1080cc3603b800cc4592e00012080748900148c80162b383000784fc260004406a5680040211fc803aa0809a1b0001848294080156b003f4c804c11ec14001e0893c7d0000a880202f13b800180800c411012e880120800c5b00168480100806bef000e94803208008bf093af0800a03de54004208033a308aa088036080531500051c801e080368f01ff50802031ef70001e01ddbc003a08000f108003590222010038,
  0x80263b083f1880124392dc000a0730800014045c5800340800a81995bb08012080bcf300084c807a0803335002698805a085cecd000064800c1c30dc0016080063d0f94e0808014f72001f223f974034c080374900432c801e0800ae50108a88068080033531e028803408008e91abcb0804a083f6f500025c80369048b0002a0804a45000b2c801c093b64004a0802a6b027430800608003c7015d5480100800f4d05bbb4804408492b300020c800c0d667c0022041940000c08092f300a7588090101d18015211be6400280800e6b019eb4802a08021f50008408008080469d02cf90808e87773402160800a7f5cfda881d059d9f801860807d1b001444800a0800119080020903df3900142ad300000a08001df028ca4802a085acef0000a8801222683c005c0ca424001e0daf800018080535d00c6d080041a695800ba08004630073bc800c0af104000c08040b1002afc80c8,
  0x803e05000c08805e080bc6f0061ec8024080078d90a3bc808095f46400240891d0500001c806005fbf400c62a42100046251e2c010a082cf5d0004d0800a0800d3f001a3480e026012c0004109d7c00ba0803f3b009660802c08096a100b848825608088fd00ee5c8008134b6c001e443110007c080016f08003fd00f73900a801c9f801f81f2d38001208000493ada848014042afc004e0800469ce44108004080a8c70004c880140800c950025c0800a120c6c00180b07e4001839f7a40044098d949000014801e0802fdb071a98815c083d921000590801e02be74006a4634400086031fdc007e9c01d800d023146801f207ca4c000e08402dd0000e8801208b958b0000a4809438adec00080805a9d002dc48024b8fb3400b4241aa4000614b40000ae03a27c00420654a0002808004fd4c545080540803dc90012a88038,
  0x9543c00ae08003fb010e30803602b434000c8990ac006c276aec0006055548002c7b55d000487d9c00014e0868ec00ce0801df5055df880421558c4000a4fc7700020081d81f0001f0809630554c000a0ae9f00080080b1dd007f308052080696b001794802408001fd022a04803e410938003664933402260607b0002408004e147d1c8802c08006bb00395080360bf864004008002930144e4803008009771a32a480364de1b800080c1c880084080042502096080100c2100000208008ad372bb4807e37d6000160a35fc0003c0c46f801ac08011a717b03080a603f774009c76c8fc0048ac0c5c001e080010f03de60802608006ad0d6f4c80340818c7f00015c80020ec758004e2d667401021040c8001e0802fb300071c809a0b39b80014139a50001c08007550b61788008,
  0xad62ec00540d5864006608000e30800463028ec1009e03c1b40042635200007008002dd0857a0803231219400540242ec002808011fb071c7c8006041c5800f80804a390008188114080075701a6608358cc86700012a27314000c08009590ff03c80720850b0001e0a5ffc0008083b3ab00010c801c17eb8400024f7788003401ba200006080027701abbc80d201ae5000540404b8001a0804783000c94802a080022d2c1400800c080f1ed0001288064a259a00090080006d07920080a2080074b02c22c81160918e8b000010800408028bb0355c880020815f670019cc802408003fb14a4c4805a08025190010b8800408051cb01c080801a78df0c001e9e9990002a0820a4d000e0c80340803c4300e514800e080283100143880a60c99cc0006080003d05b4a0800802aa10009656cd4402be0201e801ec087a9c900007080280800257162000802a,
  0x7c97c00160816fff000510801e77b85400300cb0f404ee081fc33000788806c2845a0000a081481300180c80300800a63177b7c8036080010f0800233074c410012081772b00255c8012062ef800140800329008b10800c063068002a07f71400360800f292a4e988028b2f248001852e8b800502616f8003a08312eb0007bc801808055a900ebec80502d4dfc002e08004bd065ec8805a08016eb23dffc80080824cc0096080202d025b58808839cd3800ba0800c7703c3fc808407233c006064500c006e065920004006f1e000de0800119013c748038029f54028c05895c01b608000e90266108036080016700fbac80368005080002080076102590480220460b00008080371b005240800c080abbb0010788006080366d06f824804e0816a0900218080a20d627c00180800e210010e4812016d4f400120800be1011fa880220237840018,
  0x80217d000724800c08f3ac3000014803038d854002e080013700db30800e080233510531c80040800b3f0298a48030080121f11ac24803208064750025a8804e4e4034007e0519b0007e08082330005b4802803c4ec000e04e1a800120196c400100801bd91031ac80980462bc0136080078b01ed98822a0b51240234080089f016d6c801e3c7f7000280800bfb37008080380800cbb00cef08028075840000820da90002808000d3080028d093ba1008c0803fbf000518800ab978ac001e087afdb0000d8804408003d104d3f0803a0803d4301473c800208001c9094fe88016080004308004ff04659d00624f56c8002a47bbdc01480802e3f00b5a480aa16549000f40802ac500664880142e49c00010080022d080035501f0e100181de770006c426768001a066c7c01ae0800b2900622880cc0800565018090801a05b5ac002e0800a85afa6a0801eb49d5c0026080ea43000818801e,
  0x80069d00b4948256080002908001bb48d6e101801054e000783cf33000ae080684d00aac4838408001a51505c4803253f698009608044c9001c9c802e24d7a000140801ef70054b880180f54f8001801f9e800160e3d0c0024080009504950c802c024fc4003c9b921c005808012df0028a48008081770d0009c480ea08001a303aa0080181714f00042b21e040006080093500e240800c65d0f80034343d400014080151f044ee8811e0567fc00860a3c100006042b6c000c08063710008e48046080630d01c1a0809803d7f000220802581000a4480320800859040e68805e60465c0014cc29cc00160dcc68005602ac4c027008407c90000bc821a08003d7061518801e09f7d4001a080032b8a6dd88010080052f028e488018080006b2a11588020080582b0007a880900801343139bc881de0801c9900291c80420800115056f588186080135d2eaa0c8014,
  0x80016708001c90119a5002a08022910040c080a60395dc001a0819e23000d408094080157d05326880142bd0b0001613b06c003208010c9035ba0802e79b06c003608009fd002808803008002ab043068805c0801bd7004280819805ff900048029240000608ef1c005808004eb00636c805a0800125010230800e082e8cb00014c8012080013903b2908016b3181c006c0fbf04002a89c0e800480803b53062298829c0800fa141c83081ba8b0cd4002408003a1c5eeb4806e080195b002c38802808019a3000bb880120800d3d003abc801813b27c005a01ec0000380800a3d0065b080cc080c2e3001bb8802409b17cb000010807008001df2d2df0808a091554f00002480e02278cc005233c798008c057d400042080025f0800713007ae5000408ff49f000054802685b02800420802327013474804c1857b400241639ec00120220e0001408006fb003418800c08004272f63e0802a,
  0x810049000f808034080004f080011b27dc0900d8978d080012d4f7540014080074b0f46ac804608004a3239c70802408018d9001fc880cc0c01500086080881b000d6c81180218dc002008033fd00068c80100412bc00da0b9060005a0c8e395000004819e0800293005590845608008db00608c800a0b32b0003e08001df00a22c800a080f8e7003c6080120801ab1000954801a083150d000098803405da20001e08002930077c4804808118cf0000cc80080804771000b54801c08064150116c4805a30c37800200cf5f8007c08010fd0cab60801462b43800420801c270332d4807608005d10987a880ae21747c001e08004692e3f5080620802e7f000a3c802a0802737000f08801608012b9018a14809608001af037d40804e44a5f40014080bdeb000cc480be0800071080010123bc81001e0804cfd00758480d21234200032080643900047c80ee0800ab5cc9de080360800065080007f0bada5010a08008dd019d20832e08008510187748038,
  0x80003dd93100800632b774002e075af8001e08089f50005dc802c0da12c002e04c248000e08523b70000ac80102ac63c000e1ffdf0009408001b78688a880140801e070022008030081832500032081200b01200028c6c8100042080036d02283c814608000d3017c00813608082f90029f480ae0c52c801200801b7f11779880380ea2a800160800335026a84803c0c7efc000c080015b029a3c80260800607476a8080900800a996fd4e080820808293000684804a02e6e80022080c4a5009ef4801e0803f79011808812e6116e400ae080a76b0005908018080004f080018d17a9a1020a0800f170055cc80fa080082192941880080800e5902d158800a0800cfb09d9d4814c061b9402700800935015ee480ba021a58001e02746c001008005dba5b2d48030c38f940014081f5fd0002a4804008023ad00324c8006083f92f00022880020800cbb01b2ec800a0800907001a4080120802da900ebbc800e,
  0x704e580004915d500084080188f021af88006080b5d50006cc80900804205002f348018080037700933c8074023a1c06300801fb5046f9480ae790dc8002e0801327047f64803e02df50002a040c6c001c0804d2903e5bc8036080010d1f9098800e08065b9000b3c8042025f78002e082dd730000b4800c19d514001a0803067070d908010069b70001e086f78b000084803208157e5001370803a1800007c6a284800c55b99c0030080223100d86c802408001b706aac4800c6386ac00122a5e80000e0805713007b7c803a080e6ab001770801e03bf4c00c00800a67a68654807eb4db18003608008f9018f84800608000b30216c080240809f2f000198805a0233f4001a080021d0d769080160800287006f84802a217290012c080b4c70081a880180802a8b003ee8817c080001d0f5e70827ac75b4c000208101bd0002c880061d4214000c3d851400a00800c2f4c7a9c801a,
  0x2b98c0032024e08001e08035b7001114802a0802ab909cba8801e08a8cc700008c807c42d914001a619c7000120b6a64004602610000aa18926c001608033ad0070808002080033d00653c801e080009520f84080480a4c779000010801e02e44401f2bd6650001e038ec400120804d95010a9080220911ac003208002d701cbf880220800709004c8c8042080041b085740808a0803dab000abc8320a5c0f4012c0801d3f0037f4807e080017b0266c880220abd25d00000c808408017a500c1148038080033b0200e4803c3605ec00300802089001c4c800403f54c00427038d800180801b3100097880a2080008b08000ef01dab5001e4d5188003c09057db000030809008000e3018d5080840207d800120802f6f000cb4801a080128f063c7080040802fd100c8b8807a080642101a7d4800408004c70142d4807808016ed004a1c801a080c803000898801c08030910358b08054080e7470001c88038,
  0x803e1d00d5a4800a4939e0000c01abf800509d6b380096080575f000c1c810e080139f37a96081068e04c400488f826c004e2bec4800ba080c4cf009e648114043a64000e264ef000420800f0b02f64480100801021242124802c12f8bc001208000bf0408b0817e58dde400ce0800b65006d8880e4082fb3d00007080a60803bcb0226a4815e01ba280028080394d04b378804a080262700258480702f8f14001e080064d006f18800207eb8c001c2def4c000e1c8970005e0800a3d1f8d74803c48c03c014c08002cf00a7e48012080033b2345e0802ac8fd34000a096528003c08000f153214080ae08001df0076ec800e0801da70f8a58802403968000101b0c60003c080115f02bcc8800801a96800220a6cf1500000c80240c3a5c005a0800599002e3880146d5fd0008e080adf9000c6c819208027b901e45082820309b40090,
  0x51fe7001ec080092f0223f8803c080048b923a60803211218c00160804d1b01b090800c08071870003d8804208035bd011f1c80620800e3b007d9080ae0802b6f00d9dc800c0280ac001808008db185264800608106310034c08028080083f1a42708008031c6000242cad18004008001fd03157880840803e11028fb0806e0802581000cf4804602782800260801a890aa69c800608005e70273b080a009fb1000ba0a1cc401220803bd100074881a408000c1017ad0806a08010fd17541c81ee2934e001e001eca0018c64a668001802d8a80006080031d025ef48016080006b0dbae080260809b510002448004080224b00078c803c64e62400549a98fc000208004450408f8800a8dd434003c6a20840066054ed000e408019a9031d5880301d7e8800664818cc00140cd92400821f0d100030080094f7f76d0804a0800b472751f4801e0801931001a008006,
  0xd50fc002c099d940028080891100096c801418c97c004e080010708003df00d8f9008e080139f211e9c800e06b5c0002202d1d4002401f5e40014c400e400541cc40c002e080151f00181880b4060a20003601a484000808005fb017764801c089ca6700008480843ed4ec003208016f9185b008004bbc87800380654c80162080c575000754816208002590095008150081cde9001120807803ded0001c01b5e8001a01ada40034149ed400262fced0000c0803e65054f8880d0123e58001402eeb0007801dc80000677a5d4006a02292000ae557b2c002c0802f45001e04801608000ef0b61c080661503fc003e0800c830492e8802e08000ad02259c805405e464005608757800582f40d8004a5da1cc001008d294009c183f2400121e175802be08000ef080011905298d00ae,
  0x3c3608002e9f98dc00903402fc001801af4c004e72fc90012c03a9f8002008006ad0217b8802a03c8bc001c3943a4001407f354000a0812fe900027080500800a6300233080f008012df00bd70800a225b7c010408016090024948024969c74009a080079d11161883d40811aef0001f08028080ddf5001140802a232104005401aa240014a2b7c400521a7e58002a080443b025824803e0807663000c988130136788000201ebcc002a080021d14de908016c816b40078080189b0256148038080514900913c8052083ae6b0000c0801aa5914c00100295ec008636b5600006080afd50004fc8030433d6c003c08001c903139c808a0857e9b0000c880643073200044bf24380036080013908002590106b5005a0ae2d7b000008802a09b6d4016e03879803288b60f801dc0801b4712a7c080100800097044520801e,
  0x801aa70009f881fc0800abd2c6e2080126950dc0018080094d04782c801e08013c3362430800e080033b006c74803408003f100729c80140829b930000648052080004916a7c083120800b5700195c8276080e5750029d0802c080004947d008805a080089b001ce4803c0805dad0171a480120800fa1003f98802808034ff001e7880144986d000640cdc08003e08011a1011614801008009fd044c94800e096157b0000108042080062b08006f7002c5d007c08fcfd9000054808a0803a79034f808068a4c570006c08f5280052081561f00027c802c080023b011cb4800c080357100268480160800f29020538802093b518007e08000c70191cc80ac1795d4009e08002cf0efe48800a08008291d586c82b208008ef00d2f082f608003ad36e35c800a2e2030001a501214006003d61c0084956a340042080110514969080040805bf300b988800808016b50826b8807c08022e1016140802663fb24003c0b9cf8b000004801c0800f95074acc8026,
  0x8000e50456d8808015d26800b401aea000b2061bcc005c55d084002808000b302934c800e0b5808012a080402b01ad0c806208008230afa00827008012bf00526080120bc83c00280801a6905181c8024214d940024080024b3f4884808a21f2e8009c08076c3014430807e08493c100005480180800107080026b069715004a0817abf000cb08030080097107355080700807efb001710803838afa00022080015bb7f9b480b40b6ff401f208007e13088b0800e0db43c007c346dc4001a0800151027868800a3b92d4002625dba8000a37221c001a1887e001fe4e61fc019e0800815003d78803c080297500935080420802f75009c4c806489829c0042080006105e6e08008080229d00f7708006080038f007a8c80360819b17001c28800a02208c00440801af300233c8016028170004419da9800040802467000a8080720fa854000c0807381007e548176,
  0x4a6dd4002a08009eb01a3f8801c5ff28000b608004fd008d5c802a0d76c0003a08019330226ec801201a388002a08013df1bc80480060cacc8005c06199000162c1e1c032c0c2db49000004802e0800acf51e19080c00808207004b90812008002ab006bd0806603756c0080080011b01659480361253c8004c0801583009420800c0f0e28000c0801471008d3080300801247008eb08044416d38001c08033b9005bb0800e79846c006a080013708001850368a10050086f8ff0000408036070d24003a24c660003008051df000d80804a4e41ec00ba080080f019a48821c080003b109e40811e08151450006b4810e024a98009c080010f4aa6f0800c3ef71800140a51f00058080c8d50030c0807a2145ec00fa0800dfd1261f8800c1acc40006808005adb7b1b0800a9bffc40020b6d8fc0016080e07b003ab080066bf22c00a4080055700f944800a,
  0x8030290088b8801c080019106bf40801a0806bef00586c80ae01c3d000640caae8009608009d900707480ba0800f0b02fb08801ab84d7c001c099cb41000024803e08004c744f660803cd595a8001e08019c707e98c80180ca26a500000480e40ac87400420804229016cd08004080474b01b888804e27ac2c0002d9b0b8009c080819b001ab0811e11445c00b005a334019802d77c0042080d23b00020080280800c0b164b5080a80826b63000a20808c5a3d48001e08007db07e58480601a591c0016080013901d2e0800c0895329000108806c366e10008408010b105deb8814c38c0f0014e8e81140020080259f01115c803613e1a801000816d59000168800e080ee0f00046c8024a5fd8400ae08004a900d198827008063b3016718802208001a5080042d00a0bd006e081c1ad000088801c01f3b00096080024b2dc8648002080008b01c460803a080006108000f16dcdc5003c1bcf9c0014,
  0x80a09900322882580804d41000ac88014a04bf000e408064c10010d88042c0e74c001804a31400243f09f400c60800067089c0080de3ddc840042080146f020e40807608000ad1a4cfc802a080a3a5002580802c08b8e800224cc4dc00240f8a9c00b008d1be5000014819c1d3e5c001427ed64006408019cf0025d480200819457000d6c801812c99400060814603000638804208000bf08000d32080b500220319b00060863670006c0802d890704288060125088028a080015b080018500f38d00400cd86c00980801a7b0066bc80a008009491219d480268e4bd80040081d82d000198803cd80ff0000608000bf34d7b480180801741001efc8074080277f019d2c809090a60c00b40819bfb000cd4801c0802e6f006c0c80023505b8000608040a300128c807e03e5c001000801c19000b4080de08137a1000d7480e61a7fb8007609f81c008a080031d38ea888020,
  0x7f4b74003238ffa8003a259d94001414c4bc001c080020901ec6c803e03fc58009c15e3b000042d4c38000805f348001e024374001e080002f3f3b8080540801d99134c0880580835d8f000108806008000b5aecbe880aa7bed0400e2080037100d8f0813a149ce4006a235428000605dda400300780cc0006080eae50005d0800ea9fce40114080044502a1e4830c0800a315cae5c816e0801475001748801e6fa9dc00304e9af4013256d95800580800e6b001308803e0aa47c00360800c83007b40804029ba40001208119a70005dc8008080230b0124c4800a080222b02f6b88018afab380012080019102ac9c80c8080460301525c802219ad900012042924007e1fb150007a08013f3396f34800a071fe80048080009702605880660801bd7000c9c8044d4d78400be09697800fc080049d460bf08114,
  0x2b04400140800b3f07328c809aaa0dd80254093010022c080004908000b3845059026aaf511400e0080094f00787c802a0802cff000e308018087a06b00016080280816237000390801e0800bfb001f8c801a08043570081a0809c037258000408006f1015a208008080142f004db08012080e13100071c801208227b9000088800a0805a2f01a9948006109458003c08c8d1700003080060805df1000474801e0801c4504bca8801e08072c700021c8012080467f000c18801e08005db670524800c086b77300003c80da0803f9100094080ea0825fb1000b4480100ba0fc00b00802e1f006c7c80ae0802e9301f6908016080bac10007bc802c080018d809a7c802804c97400ce081d5eb0000a080401a6220016e08000a3045bdc81ac12efcc0130085f50d00008481340800aab018394804008035b700078c801e093b5800180800409065fe880d21bdc1400380efffc00102e782c0014080005302b55c802a0805cd10005d88106,
  0x802a89045e50808408014cb0662a8802e08ea1c002cbbff24002e080052f07e018803c8cdde0005a08243f50000b480440800c1100cd4c8108195c140166080008b08590881b20800cbb0032e48012b94a40003a05a5dc008a033eb80018080049d08005d50030d9000608087c7006abc80144734bc00280802ce901c62c800c0801c4b005d84800203b6480028039df8007e049cec0020080ddcf0009ec8274034cbc001a080d73f0001c08004378378000c080033502efe0800809e9f8b00001080180653e000e8c1c890036e0806719000ac4805a08017e107bb0080240801a3f000fb8802a0812b350015a4806c0800f5b1487fc805a0820d6700044880a208078a100125c803408003478be5f4802604d120000408000950701588018080024109cfa8801a0ae6f400584e237c005031d1c4000a038b5000380383e000280803491020010804808000a708001510d5fc10036,
  0x94fec0012041b38007e0aaae4d00000c82cc0802c5900083c8006080279d006c98804608004690093e480a208000c506eaa880301e61f8002a02f75400300dc1f4000808025f7003a24800c082b6930003ac80040810643000a74801208001b7080042501b7810002abb7dc00640804f850002f4808a08003f1003f60801e0808bd50113f48074495f6401b03b3c9c0034080d7b10001ec80060358f800b60c1214000a081f271000348804408037030156a0800408053ef001de88060080de4d0005e8802c08000c7268480c02404d108005e41c0c4008c080153707fff48046346f68043e0804d5900b4cc80021c9198001e055924001cd308540042080111503d32080180801a21001290802008001330217f0806c080010103a2b8803c080f155002060810008002870beb6081b225a974001e0800e6b0562008018043b500012080dee30044d4803408000ef24c7ec8060083356b00024c804a,
  0x803ffd00b4288084080139d0c3590803a08007f7006e6480bc20564c00642a396c00022a98380004050490006210eecc0058b27d84002a07f09800667210d400aa01dc08001e0802d6100234480109230c400080444c4002e0809feb0095408006080020b013e84804e0b086800c008000f10530e88050088f64d000028801c1a8d4002be082df97000654800e0bcb1800221c262400420801b7f0128a0800e08007bb00739c80040816381001bcc80500800d8d249034808a08003596b366880ae080cedd002ce482da60c858000e0803dcf0017cc80040807faf001254809208004c704a530800c103b28000a083d6a9000384800e084aac50001d8809c1031f0000c155f78001612c2040054028f2c0086080179b0abe68801610c4c4003202556801320800b7b0019648082d7c1c0008002af40001608005ad65ec4480cc,
  0x33ea8006408030c70009f0808408678cb000168804e08021c1006e7c800c11ff9400440800cf10807c480242d207400b20801ab900de00801208016b50520448002080232f082aa880162db424001208010f1003b58812008004630bc8688050c7ebd80244080e43b0014a080204b10a000100812db70000c0800c026688001e08006df0330cc801e080b59900555080540a5018001e08007c900221480d2080bdeb000fa8809621cfcc0006080002f056a90806e0815e5900080c801e0800443d5234880160ac89c0038021adc002223fb38001403e39000ba120b3c002207723800505967c8000c0800cb300a8e08046b8998c0054080010f0868d4800cb83ddc012e0802773000e788024151f100010138330002c31d4f8014a4188ac008e242ef80026080d6d90016b481e60d0c1000ea080332b0098b4816c0734340026,
  0x80343700bbbc8002821698037808000650800133028d99002a0800593043324804eb1609800842fa560000a028aac008a0335b8000c08002ef0a07a080020b669c00460802abb01701080540793c80054c825c0003e02b7fc00060801a7d027e4881060800b1b00d0448030081278b0021848044080bfd5000c4c806408046df04bc54800c080ea43000564802c0d265c004608053e9002880805a080023b0943ec8050080130d00ae0480d6033a80001a08036110246d4805808207af0009cc80120704b8005c0443c0009408001010325c881100803d1f019978809608b404900001c80e40802cb3056c0c8354080166f0f76cc801c08007c3001cd4800208d4c350000208016152f1c0056080060795166880460284c4000c33621c001208003fd1fef00802c040ec80040c11fb80038194188000401cb9000240800a97bbca5880f8a26358002a032c9c0036,
  0xca4d000d808000e502eaa080f8081656b00275080280803457006960801e080037100fe64804e0800025080020b110f59001ed80dec000c0800313027c3c806c0885aa500003c80080809c97000ae4854c5a6f34012013d144001008167930000e480020c35f0000a089c0c10000b4802001fc7c001208005cb01d3a8805e1f04f40006080224f0086108032080035f080036d00b5050036080006d08001a5064581004c08011a1002c888036657a4400543b33040066143a48002a080132d00393c803006ff540054d96e3c000608099bf0001e0800e082a815000434800a080021d4c94d0802c0568a80028081aa2900049880c001e348001e0800e710b4654802008008a5009004806c03265400522f1690002a08020470373ec80121ecb8800442d3250021a3d149c0006080006b05e59080741b3848000408002399bcd60804e082765300054c800c1a2c44004a080055144d2c88106,
  0x800b03148c2c8026967a30001c080139d23d588803c05eaa0000c0801edd0163c8806e080016f02ec84801e65e91001022f9f6c00cc0800305068b7c801c082ede9000924803c080035b22d97c801e46165800180803c0d037e788054b57a90002008005090dc550801808037c901dea081a20ab5e8d00000c814678fdf0002e48801c004e1ef2e800062b0ddc002a0800119625548801444a610001c083ac0100010880e00800b2d03ccb8804659591401b808016c3002c5c81560800119080018d03f131010e0800185d163ec805e08018431f47188024067e90001e4f127400500808819012454807e465028000a08004270f05dc80440805d6d00583c8084aec28400280628a4001808008e900f3b480240800a990031ec8096080076100f960806608003770044c48026080060d00c5f8801e07bf3400360800025437ea08144080cc4d005918800c08000d3026d40800a1beb44004e,
  0x4a78000100800191446ee0801808004a9015330801a08028bb01850c803c06afb400420800059030200801c08006410383b8802c024350001e0cd7e030000048042806b100004080058108006a3003019003204f4bc001c08002e3047a5480bc0800f470266d480100edb940032081f84900007080760863337000024816808006df00315c80d40805ffb0203e4801e0800d1356443080dc01a53803c808005ab3aed48804608008bf1794248080801d6c00a20230a8000a0819be9001974801204c4a000360800bf502b4dc809c0800305031524805a08b7707000078800c08000c102e8f08026082d79f00008c8012083618d0002c0801808021130ae890800634bfa4004008004cf012d8c8012c813600008188650002408001a3080023901d249008a0801619005eac806408065c5002ab481aa0804205030be8824e08010f31d50fc8186080013d9a5310805a082346100028c8040ba85a4000c5bd45400b00cd30c0034,
  0x502284002a45ce2800360800cf147b2fc800608025b1000a50802608006d3022e0480400800fbb001f8c83bc25e9d401bc08002334d767c80300802d1d01291c802a080d1d50073c0800c080679101efe88030a7f2e800160819b3d00063c805a0801669003ca88018080016f00d068800c08006a100df2080182a06f0009008000e901f410801a081495d000e3c802e025440000c03ac6800b408063d900c0c0803208005cf00b564804c080003509c5c4800c0733d4006608000b317f6a080481c85d0001e1a4f9c00e0081344700056c809ac7cce0004e08001b7014b2c8002080002508002e7123d0100063ca48c00060806e170037d88024a1c020002a0816009000734806a0ba2b800b4080a97f0001b0809c9f3c480030080006b0ff0d8847c0806dc1003e8081ba089c84500005480304559ac00544c701c001a0d1ab0000c080756b00159880280800b2916cff8806e140d640006,
  0x793d0015c08006112d9448808e194f64000891d1ec009408564b300008481b05480940186027498007a0801af30049cc80100da2ec00360851b8003008415c9000078807233e9dc021c080009508001395ee6b5001e78a4400008080062b004cf080480c7fa00004084ca29000048805c08519fd0000a08018082bc570001f080063df07c003c119a2c000c06ada4000a08000350cdf8080560801613000afc801e085aedb000038822c192b40000ea3a20c004808001610848b48052081897d00051080c8080040900c1608228241bb00006091c645000014802805213400c6080afd50021a8803608a5a850000cc803c0800aed08480480440800119080038b02b80500cc080d5ef00790c80d80836857000424802a08003d7021b20801c08004bd040e4880201017e8002e080030108003e50067a500060800445028740809c2d0708004496818000107ef960002c08003ad0c74088046,
  0x8000c7020d68805e080abf1000edc800c0418d400260809f95001e8883fc08003e50314f080f40800f531625e880420243e4009001c37400320a18400048096dd000060802c090038cc800c043d84003a0570a8003c1f78e000025e099c010c04149c000cd39f2c006e081807d0000b0807808006c50c5720801608001f300ae0c800e13c8c80052080003505715c802c0843e5f000044801e08001f705f1208040081e4250002a0800cc39588010279e4a40038080580f00511c809c08682430000dc80cc08070c700d09482520967600040080008906bca0803008003970549c080cc08101330001f8804408001910890e0819008020890a0080805c1427a800a608004631c90bc8116080468b00661080666696940004084270300009c801408c5f3900002c81125844300024080319107bcd8800802c828006a08003595b81d4800201cc00003a0801d53037d94800e,
  0x8013d900a6a0802e04218c0036081b5ef0001988020081ac33000a28801609f2c4006294f228011a07d8cc03a20800cbb1748b080c0080560b0133908010330db0006c08042dd00b8c88006080010708002570172ed001e321cf0001208062ff00072c802635ed0000821530240008080085f17878c802a0801369056ba880640803ae103ea308036023c04006848e9bc008808006fb05b4ac80c20807e61001700800a0297cc00b6080033b87b180805208011e749b7bc80120bd67803ea080424300d20c804808002bd085a4c802c08073930016dc805408080ff016e14812401d15400740804a8700efec800c08002f90087bc8060254e6c00368a2ba0000a022a7c000608001cd0093c080241562b8009e0802a73005ef4805a0804c670003888184080e1fd005280801408009250060b88034570f900002080240500d48c801e8fc3b000100465f0006c0c3c780038,
  0x933458001c0806f83001fe0803c0206e8005a228f6c002a0a3ce00038080010f08001b702825100100800ef90c2f708032091324001002225404b850dd24003427b3ac00120809c35000cf08002099dc6f000014800a6971e800020802b33001174801e08039fb002c98801208003f103cdac801613d8f80078089808001a0802beb0010e48004a58664002a0f45480042200b5c009e0803b1b003058800a08004cf00f81c80b61353f8001c08000c76d059080420802b310cf744806008053b9001fa4800e6610900006096d075000014809a9bf1f0004e645114009808085b7000f1c80121025e003cc28a408012ab5e234005cacd37400180832e7300034c8036080689f022220801c080538100043882640c8520006cd7cf58006cd304d00014083712f00006880060801c2b00d864800a0d3848006c080015b01da308038,
  0x25b724048cd5b8cc001608193a500031880300960d8000ccde5d0003244b634006a080091d004a88801231e6cc0002080068500ff508018080074515ee0080468f7c9c00120801445004b9080080bfcc0000c0814e0d002888807008016e1003e88801208f38d500005480120800ed11a7c0080080e7650008208fab4001808055b700179482a6049890013e9683640068080249b002254807808000f10148e4803a032640005409bad8001e0ea60c000e08002510663408064080052900550881a005a928000a0805c4700057c8024bcc51400080800a8500628c80100800b23048f3c803605c340002008003f530f980804e24766c0024080752500162480300801d210939748052223e78005a0330fc0026051698004808002090080d8800620b37c001608000710e3790800205ba3c004e12f770024432545800c8,
  0xe5c54003011e06c00227d7228002008030230064d880300800139016a98801608000b5029db4802c0293b400360819e77000d58807e02665c00887d2c8c010e0800097017f4080420818679002814805408000e50a78a4801408001e705395c82b005f55c018608400000260809f3700026c807208a3e250000708018796ca0002401c16800240801a050023f0806408000c105f5c8800208055a901c874806c080026b009de4802a15cfc8003a08013430a91648026080085101c4688090c526a8005207a19c000808003d70572cc807e08001850091d880ca39042c00b4082ee1d0000b480aea52d30004e05bb24001208017b30013b080840800b7b002b3880080f9da8001e03bd44000a08000c512a36880446d6d800034080038f00403880f80801945090ff880602d9ed8001008008272ddae8802c097505b00001080b2080009576ebc480e6135f4000ba,
  0x80229f0020dc80060803d1f01b8708042512bec000c03a6a4004828e2ac000e78b398006a080017508001cf02d96d006808001190970fc80960855b9d00005880dc08028670723608246080035500495c815e4778680018a68d280024080040f00d8e080540800f0d0c2e18803c08013ed003640804c0800d8b006e2880bc080493d01403080b8080098f0039c0800206937c0040085f44300018c803c0803e5700488481562affa8005a07ae2c00080c5a2c000c037a3c00169290d0003008022e50593d0801408056e70004d88018045928008814971800c0212088005685dbf400d208006470432b8804c080033500606083f6080e46d0014f48014356af40042142f18003a08024dd000c848020080174100527c803c01d44c004e03a40000304114a0001e084454003a080541301ccb0803808002ab031a8080ae080c56b0034cc800408014cb002a0c8080,
  0xb4552c005008046e5003d84802a0803d2100071080881717e000fe6f9f2c01f05c9f04001420bebc0034081858100015c800c0cc0b4003208030e5000698801008005bf0063d880bc074420007ea7945c00100815d930008348002080673f014080801e4138940024080243d0014ec801e08005110576408004100d5800080800bcb00e8a8805a08006d36b6ad4800a0800cbb84bca08018391050003203304c022e07f63000f6081ac0b0003ec811a080135700131080162438040042080024b006c608098037a50010c053bc800c008000951d8a58802c08023d5012d00800408017272abfb880c0080a111000348800e08005ad00827c80040800cfb009b4c8006ad3f28005a08010391ea11c801a146c2000220801e8f005db4803c08027af0c3a4480aa06cb300012080092300296c82bc08022a3007fd48060044e2c00180801a8900f594800208897d10000408022,
  0x1d95000060822aed000304809a08023dd038790802a08002a549fcec80a807d99400020803c8901746880646eb3e00038385bd0003401a508000208214b50003dc80640b705400680801147108b74801e080094902b030804608001c103243c800201fae0003a069c3c00686005fc00660800e6b1408d0804204f4d4044a080013d00cb6880b4037c1000dc028428002a17064c002c0b7ad97000004804e081dc1b000250802a0804f0900b704808a085626300005880340802e930005408060c4860000e008000df055cc0807208000b308000f103e795001e0800fd3031160800404c4b8004203e85c000e4fd908001018aa5800600400c800240800ce303e850808608003292e03ac80420800ac11a02c0807008004d50caf2082760802573001b3c802aa7dde0003c08076b5001db88038b82b08001c765180000c286ba8005c469b100046,
  0x80019188d10c801a08000c74aa808800c045d000058bd6a5000e02c48f0000a77565c001e08008bd0302408038a07f3007a20d32e40008259e94001c080a3970001a4806856134c001235acd0001008157000020800295008a5c800a080120d01d808801e080025108003a9024fcd002a13b40800060828dab000dec800e08005a702cfe0801608009ef00ddc4800e082753f0000b88054084ff27000350800c7f08980004080004706ea90800c0d00980068032138003a3f9ccc0062b2b0b000a808059b3004b20805eac9b0c001e080067f0bdd6880500868b8011a08084f100301480364998b800520f0ce4002a080020900e910808a0482c401680800a7b001af482a6080002f5d2e8080d48261f800223baa2c00a40804417000ee4801e074a10002808032ad0050408054080025900655880b008003710344d88034083e4010002d08020,
  0x801a7d005530800a1b5a3c002008558fb000104804e08021b5105a008004083922d00019880060b76b400426d7aa800120808b1300027c803808080150009a48004080033d778b3c809c08003f508004ff003ef5006e03f578029e01f0d4002c03e254000c080f941000194802e0800c9d013650800227cafc004224ba88005402f780000601eb0c003c080145901891c80660801a4d00ee70809a080011b01a0648410566b6c00303864c4001c08001df080045500adad00480ab5c400020806e7701753080100b8650001201c53c00cc081ae03000444803c0810a750028bc809c04ae14005a08106af000f908036b47fa4000601d86800b008112910002c8801049c8480030080035b016578805cb95460001623ac3c00140802ddf00096480100e72f4000250f758001c59fc10006e0809a2500086c803c302fe40040080ed590004148048,
  0x6bdb4001208468410002708050bdd390007c05f9b800e4879150015e05d91c004e08006fd1447d8801e08051a300119c8034124fbc001e5e16b800320801a2d026b2480400212940026081098b001f8882b80807f5b0055b88024080001f09f1d08030d932b0004c6bf3880068407548006409e22000e63ecfcc01320800515046f70802e0800427107ea480540800773003e04803c17274c00389ed574000a08008ad01bcf0801812564000840c77b80018081746b000d38807202c9040056041198005e2100cc000c0a7bd4001460728c00161244d00080080138b0ce9f0809084aaf000d6080206309b0ac823c0be8340016080002b0f7c20802a080ff2f003f3c800807f5040016054bd000ba0801b370a5a8c80ea0803bb9000f1881a008058df027e9880184d8588001c08008bf1dfd608038,
  0x499e4c005e080ace10048608002080aa390071d4804e025040018c0804c4b00119880a80e834800460e553c0024094ea9b00000c80a4082192f000674803a080856f000258802a08005bf00359480260800971041348803a72fd14000c1030ec0062081673f001e58802e0313ec006c08006f1004c1481b804c8d4015a31e000006608034550113dc8072112c50001a13469c00940804c7f0049a48002080020992fb30801202824c001e72f230007cafebb80062080006d08001b102146d005e0800061080051503bc29019a08024bb000fd48096402c58013207ebe400701008fc001a0802be70011c08016080109300201c800874364400e808025f9002ae480206b720c00300910cb700001480960812667000208802209059400300801997001d7c8030080079d00d23c81342c2f0c0010158fac018e08030cb0010c08034080197907ff38802408000c508003f5017611001e,
  0x78c4ec0042287508004e10bf24005405013c001a10000178ee62080de0410b4005e0805c8700082880180bfda800540bdcf0004e06bc4c0014c8e9ac00a2069b98002ac7add401b4080008908001d32952850302168f28000a22ecb40054080010125782c809e030fb000780881d8700002080240800581020f488016448cd4008404d5a4002446425c00600801ddb006dbc801e08533b1000120801a0d04e400340b0fdc0012cff120000e3b831c007e150e7800120804ad50009f4804c0f9d2c005a022578003008008cb10c038824c0800649009f608008080658d0188908006438cc4000a0800dd50107d080060813d0b00218481100805c770114ec83348b7cc4015c080076d0cda64800e080a53b0008c8801c0800fd10294908014080090504bf68800a080157f005a54803208058d3008b90801c08003470516a8800e,
  0x1f2c540012384000002c0800833041d58804628de8c021808025f7002c2481ba12b1a8000c08001cd02c9a080240800dcd2ba688802c07334000240d2ed800463defb4000808003f5004814800c0630ec004e08000fb0fd44880186b73380016080191505d3b480122e4b3800380800af3018608800c08011e734ec20805a080137b20150c801826bc0c00280c104400863afae0026448a7d8001623988c0042084f480024082d0f70002a0801e0903d33000024801208315eb00024080245b4ef800140d069000400801b23164eb0807a080d3eb0002b480065d4b70003c0806811002e1883d20802395031064808808005ab003234801e0808b2100e6b8800e0803e8101b344801e08385490000d08070a67610000c033fa800124a8b8400260804c0f015788800a050cf4002a08001a5112ec0803e080265300091c80282b5a14000c,
  0x2e5a400760286b0000c0bdc180072080669500e8ec8018080010f03acbc8056081541f0007d880600804eb500d31880c6080b72900025c80a2080010f07f558801605e98c00240800c77003c9c801e081dba30000a8801a027b6c0252080c4c900512080100800511169b0080180273f0000e2b94fc006608005ad0107c8804002bc38003c08003559366f080363a2d14001a23e8500052080783d000b04801e08006d9db4e308090080024b12b73081200800c890c63308024103ba8000c080368b00195080e008002a5812cb0802808077ef0004e0803602ceec01e20868f8100005080700810f57000570801a080357102bfe4807296a4a80012c90acc000a080089b157d40800e1014ec00240838a0b00008c8036a359b00058080b309003e4080560d0a5400100461940032077690002e0b0bbc03ba0804d3300114080122600c4003008041650008ac800c,
  0x812e27000ccc800208026590011308018080207d02782080a690144c00120801b83105ed080140aaec09000008807801e1e8000602a494000409f05400e608008ef0036c8802a0254cc00340805ed90004a4800808017b300538480160809b6f00054080260800c9d8b0aec801208008e90209f080100802fc30705f08044052048008a085cb4003a0800755013860809c08fa2bf00004880c610cd94013e080391d000d208014080d34b001a6882bc08000c508001d3212641003008097a50043e080c899fe50009008554b90000d081a208004192bf0d480080cd694001008002570e8be48012030b58004238277c001a0638600030ca78000088cea1b0001a1ef4f4009c080a3550002bc811808011ef0084e4811a080071f0046208098a675d00006080007f08002bd126165403c1a1b84004608026650079e080ae1c9a6402f60807853004c7880060838d31000094803408004a329cafc8014,
  0xe182c002e08001251628108032141e740006083c4c30000a0805a6d7644000432fbd400800800f5b0029fc802e08002e305aa3881e23de2bc041873eb34001812d2cc00420801bd1001aa080500800e7d021f80805a09ff34000c48830c000408016a91f821c800602a4e0002a22b18c0002d968c8015408009590055e0801e2bd4840014273cf400220800a67006648801401c6f0006408010a3347a78802a0800b8d06e51480021854b0005801b300005403b92800320800755004544809408009052ec53c8074080f5290060c48016549318001e08030d102367c805008003fb938f8c80de08004bd1164e080640805a0d016f3880a2081d23f0000848578080425300338c8018c4e91c000a08077f30004e0801808001cf176490800201bd0c000608518870000a080300803d0d000440808401a6f8006c021320000c08000fb080014b077f39003a,
  0x1fd52000141659f800280804d81002c28803c0801b3702a57081380801e2f022b0081ee0814e730000c4809c2595f4005208015f706eb38807408db85700002080180823ea30005b0800c6057b800545b663000040895b7f000108805c08d5f0004c08006a1d0db088012080529300057c800c0bd54c00180a7e5c007e080044901275080140301d8002a080028100c82c81c806cfc4008e08005516c1b7880440e69000004133d5800320800a670119848012080023b01081080461617b4006623a37801bed99b8c0160080215f01fa7c82460d48b0007a08774c0010080047f86748c802a0852f630002b8805644a83c004c080491f002d54801a7d7350000a0802d710025bc801208001af0ebe488036080a8e5000a5c802602558000400f2400004e09714c002068854c006a77a510004808018f501ddc08098080af8b0001d08072,
  0x80346902127c800e08005cb0753708022196224005a5a4cc800323a765c0006080e1c1000248801e0800779317a44800609f220000a753c84002408000c5956154803c080883d0015cc8048043c5c002408001a3016d348054390a8c04a408007e12ce23c80a8143d0c00920802c69006fb0801808006071f066080180800305023b70803008000e30432b0801e0807e2b000794800c1f2a9c001c080058100a71c80261700c8002409d15000221c3d04002c88c84c003c0812ca30016f48064161514003e0800e2700a7d880102242c8005a080008b089f1c800812fa1c0048046bf4000c098df1f00001c802a08005b30046a8806c01cba0006a087de37000114800208286030001b8808a0bef2eb00000480340803f4102673c8002080574d013b08804e09e50c00d6080008b370b0080a413e48800881e84d8029008024d90061a88030080c96b0042388064,
  0x3855bc006a069228006007e3780096080085300c45c800e95d5900028080031300eb8080980c1b10000c08e2fc9000038803a4d9964006213cd000040080091d1a088080d210bb64000602bb30001acb5684009c24020c0096080636701691881260801c33030274819802aefc001c060e6400360800269405d98818e0801091000ddc80c6a0d890017e0805b79000d8c803007b87c002ad00ec0004208080e1000d14811c0809ebf001a448070045b94000e25e9880028080ca4b002568802a081a08d0001a4801807374c000e08007cf0037188006149ee4001e0803df300b4d0802808b980002c0808acb0053788034080002b080017b1ac34100540800b0318e62880ea02a5c40272080161b008e608022036a2c000208002930061588052704d3c002a3130e0000e1b834400100805507006d44802c0800f6b341fec8010,
  0x80951700254480541bbc1c001a100004f09b93880401378c80014c625600010bb4f40001e08001f372fd4480b60829fe90001d8804208011c300228480ea0805707008b4080d2080bf7b00322c80ba069e0800104207680018138168000c08002655ba040801e08001cf103bb480180801d3903405c84f2080009d08001b106bfd1000e2d310c003c0801d2303781c80366128f0003601e87400640801fb5009dec8042080035f10bf488014080157d001d308028029c40010a274d5c007274ec7801aa081c9f90000ac80460450a8001a052e04001c020b2c0002053048000c08ff907000020800a08031c709114c80921be6c8003c080ddcb001910803408009c700a2a88072083283d0000548072080055d003a808096080260b001aac81a431bcb4011a01add8018808001f703f038802a080193300889c801808013370b0ce4802a08002953ed37080460808663004164805c,
  0x1527e8001608006fb002004809022dcf4001e086ee670001b0801808006f112f5a0801e5e8dec0008574414001208002e7a6f3d080ca0800b6f15749480660804423000db0801e68af540044801bb4003a080006708000e302b159003e0837607000104801611811000380800e352fb5808082080025f016f74801a08001bb00a7c88060080044f24c868804006cc48004402f98000a008000c701d640809c08b3e7900001882d06c58f801800801163049c688050038be800062be2d40052556ab8001e080007f0800125041b2d006e186500001e08015492521b4802254a680000e158dd400063770d800a808488150000f8801c080003d08003b31bc151001e0807efb0058d4802c1138cc004c12960c000c0800fb300597c800c0f4cec005648a41800f40807bef00eca080260813427000e3c807e60b9a80340080313900d458800ea3b8fc003a080021d1b9dc88012,
  0x7c27c003a08004e100a950830835ef000162080188f0030ec81140806ebf00023c8132081b34f0014f080180800065cae080808814e29000202088b0001c08095ad00106880481674d8000c08004b1010fb0805a2ea84400ba08000e301fab8802a08003d10227c480120803ff104cb3080140800685171538803408045f5005760800209f014004208093dd005668802a93923c004c0800443004824823a2a88c800de080017fbbe57c80020802cb7002318800c1367600012080b4c1000bfc80c0430c1c00b82eb12c0296080098501fea080ae0800b654641d480220800de7056580800c660fa8000c6a85d00020c5543000240800943004678801608005a703e9dc803e0801ae3052e20807208002397a28d480700800167cafecc80140800bdd003ebc800403d4f4002c04ca44006a025200005008005812fb76084d80800dff00549080560802e2505adac812601deb80030,
  0x138a2c0050080020b008954807e08029a7035da08070100000d4d32808086080035501858c80821893f0000623bfa400440802f6f00127c803c08381b500022c806a04e5100006080222105a6548002080b8f70062808028080050951ae90803008000e91e7cb080088c7ec0002a080058103f28c80787d32dc0054044ddc00640800259041904801203be08002608007f7036ca480220803e57020bc880381ff798001608044090010bc84625c54e8000808037030004b8800619343c002a0a787800e808014590a9fc880d20802e9d00126c80ce96f86800460764dc0018c613ec0012080152501e618804e081686d0008dc800ebbb6200030080373f000c8080120804c67003cc48006080436901de9080120826e9d0005bc801203dfb8001895d33800300840d59000088804e0a571c0022029538005408022e101d2b08072080ecd70012b480060800139080019100c001003e,
  0x9cc62000600809b51000860804c0801241076368808606f7640022080cb3b003e8880505c1c38004c092880001e0806db700a70480360d04e8016214a54c00b063037402221958b000180801021053a4080a2804634005a055f7800460786cc0084080085316e174802a038a60001e08016eb00732c80620837b230000e0800c07d9080040682e4800960803a4b0003cc801e580860005018af4002d00bbae0000a0263ac000208056f30050788040129f480024080002f08000efc9c841006c08001fd07c728802404bae00012080115f06bafc800601e2700068213560001e08007d32c8c34800a0801393001350800623d7ec0054082d6f100008480c80800f4740b9048088080830b00075c83f8081ba3d001b5c80465d4b00003c0800a1313d568801e022bfc0044080264b0012ec80485c958400100800c5f020544800c,
  0x8752640154080143b04d6648006080490d00249081c40800fb500fe0880126f35ec0046080003b8aeaa8803008006f102aca880e608007511210dc801e087e98f0000b08034abb5f800780e82d8004e88b6540050c3799400100a33ec003c08112ed000b4c800e0ee018002a08000d30e770c8012080031358e7908082083eeff0000fc803618660000028a899c005a08019ab017578812a0816e730002dc8026020968005e080010702a8c480362158800074021d7800249fce50001208038530009648168bddd8403a20800acf002618800a07dc6400360800cb30e59c88020080b0e10025b880c6080303b0254bc8016080039708005db005e21005a4e69540042080135700520880b60a744c011e080144d01c740800e080094d01af74800c0a949c000a0801ebb0ca158804a01e7dc0028080062b007b248024023094001e081857b000f9081200800833054db08038,
  0x80015d01620c807e0801d630126008014088b74b0001288016080080506f0cc8030d2f1ec000e35b850005808101bd0007808188080258d000f1082b2080017f0207dc80a00dec3c0024085c76d00024c803c08024dd001aac80480800047daada4800e2cb4e00024080173305dfe8804608000d3186c6c8036080006b03d7a0803c08024f50038e880120cfeac004408030010006f4803408005cf013b5480920c9bb00090661e50015408000bf03a1e8801e080df73000c84801208000b3013c688026080233300686c80c4080ab73000414803869869c003c4117ac002853ad2c000c6811bc0050081a1e300214480120800815515c208012085e4bd00002c806612cf50001208075fb00e914802a02b8b8001e080f8400180364f40006081ac99000280807c08035dd02f838800809c458007608004a908005cb00378d00200573ec002e08000250800115199cb1001e080029321426c80020202100216,
  0x86275900003c800e02e850007e08030fd03a62480041344cc001805874c001a0352b800e2b2410c00320800dc7035480803408007bb018018807e0800ae50a0bb4803808077f30003ec806a08002810fd4588020108c5800300808eb1004358805408002b308002e3008f31003c0868c69000188801201b58c001cc666b400144c54b400a20406900024080021d0218d880101e78d801280801d4b000d48800c08000a732a08080760800e954549bc80662f2008010416d740036c43e87800100808189003bb88006080016f06eb2c802a28c488000c082324b000090801a1ba45400520800af10bc62880140920847000010800c0816d7b000458810c080021d04d1608084080006512553880620200d4003a072060000208001191c886c804801a78c00cc08019a924265c80220800aa900fb7080080800c6100c620804e10bdcc00c428b534009603d110008a,
  0x80006b07c230807408016ed0212788082a5470403cc0267fc000807088c0046165030005a080062b048fe4802c077e4c00760806539004ba8805002a428003410125000505e4c30007e080116f0041b480160800133167aa880604f89d8003208024cd00664c800c20aae4000a08002a100c19881160806989001264804c08009f70018e480680bcc85300000480180811a130007dc8046749ef8005c08003770088f0818c0861ba30000c881c603600c0008236444007004416c006c0801915018abc800248de4000040800257021ca880062241fc001a327008003c08008330bc200800c15b7b800c605210c005a21e648000a08002d7037a648054080059301f29c80c6080024108007d300a921001e08aa1bb00002480205d476c007692a408000c023ee0009c371298004a0800aa9173c7484420802f27005f7080ae0802b4b000b1c8084,
  0xb5764005a0f4da0005c081219f0003088094ce0ac0023008001a5066fa080880800d55144f90801408010c1004b688036080029500705480069c1250004c1ab5180102b2a8d40246081b5150000d88044081e76f000100801204441c000c08007370c65cc804e0802f4d0004d8801208028db0022fc801808181a90000a480060ecfc8001e080cc8b00104c801808000c508002bd02b1a5000640ceb0000a08000d3416a2480240801139003684802602e418001c080115f037b9080440806f9d014bd8803c02d110007c019ae8000c2000a0001e09492c038c08aee7d00001c805a08003b300ed88800a08001cf080029300a675003208908d7000020804e080b5ed00049c802a64921000108dfff00014080d1ff001f88800cb751b00040080006d08001374c7671003008c47dd00003080142cf368002e020a3c00a2330018001e080635f000bf4806e04b9b0005a2dd03400d6,
  0x8fee3c002043792c001c08000df080017b0101c500981a041c009a0413280002080019108002ab047e65009008047b10028f480400800c830039b48014080033b0800407005c5500220800af3427a58804e0825eb500021c801811e674006e0815bdb0006b0808a02caac003a255558020c08053f300059080cc065618016814c138002a056fcc001c080206500078c803c080065500ae8480865612c801380800ceb0920a880e405d500001c083887f000168803220330c001c0e5f4400420803f8b0003a8805001eec8003635cb6c008e08778000967202f4006607f038008a026034002c1f4204000409549c004808227e30003fc802a21b9d000780800c2f001ec0804e080440b007134803008001cd08002bd01b3fd000e44c128001c0800773002a30804a0fd594002402c09c00160800551064788800c0802a7303e790805a069abc00e4,
  0x7a6fc001601ef48003008001c1096ac881a468ff1000802bcbd00018034660008808016450a5e70801808004fd006de080260800989468b9c815408001bb5def1c8152080c6dd000868806003fa88003a03a88400b0160414003c28012401ec080015b02e9b4801c081b4690009cc802405e5fc007803cb64003853f9e40012080a0df007660800402f4a8003c080007f17f46080380802a6d00d670804621480c000e08086b300896880640800185012e40800c0803565003258801e0808bff008b2c80360807d3900ae00800c8a13f80098082b2650002d8802a080006b08002570aa04500ba0ac2b0005e080138b00c09c836623bd5801a4048d20006c054978010405fe40002ea195ec00200871fd100008c8030033efc005a225d10000c08f6d8003c280f00001208056e70002ec8006085ee5b0002b0804035fc700036,
  0x1ed4bc003c2cdfbc000a0800a9f01ae5080841291c8005c08007cf009cd083240a8f9df000008809003330800100365e8000603414c01280803be30008848036060700007e567dcc00040804aef0014ac805a0885505000048804a780b2400040801d89011fc4801e4f6830001208019cf02a0e4808a08ff529000018800c08009e3001fe080982fcd500088080103f0fd4a080420abda4001a01dee8006c0800025080002b10e67100c40801ecb002e98858808003b3408a0880020802a550011fc800c080275f000b5c8040080e2ff002e1480424b1968003808016a9002c38802815fc48004414b2d000420845733000034804605c7c0005601ce1c000a080046377448080080802b6d006bb08006bc1ee4000408001d309a7c4804a424eb80070374c58002601a5340006080b62f00665080549f0ef8007e01a23c00180bc735b000004806c,
  0x8af520009008000490800185048401001c060dc80008080088300219880480eb558000a0a27e0d00000c800818be4c0018080c23f0056bc805a0203e000180892d000340229980054080007104ed20809008014b10de540803c0822471000648803e0e0ca4002a080ed5b001088800c7b6b20005a0d256c001202ed78004642a88400200802ec10010dc803a080098f004db880d4d60b20022232a4c4003008005b300f01c805a08028bb013cd880220edec4005a08024b50006f0802a02b92c007803bfac002c080223900097c802a080f60d005960807003f18000b6080166f00e8f480e4080080500f85481e60800167080017500f681000ccaa918009608001df054de4803a385848009c0800a8502e5f0804e08002e304260c8038080070904076c801608052e50178688066080061f051a748042096108003e3fd3c4001c08003e5ae9c9c80060897a4d0001088056,
  0x6426000920804159000464802e08005d55383e08012080801500048c8096039ed0008008005bf0151308052080114724558c801a0828a030006588048080170f0011f881fc08008712d4e3081a0080071f005290824034c6f0000a080092b2f67b4807a54cff8004608009f701fdf4803c9c75e4008c48bcfc00960d08a000eea391340002068c00003008004cd00fe60800a080006d080017b0abc0d002a026ad8001e04f9bc004e03c5a00020186da000349c13f800300803469003fd88008080db17001ec880541fe7a0001c080c09100064880320805afb004d8480060800e17005068800a1f4f4c00320807705002680802e3a4c3400300806fd30053c48084082d30b0005f4803c08000430b66f480060879c3300007881b60800653132e0480a4080c1db0003ec801006b66403546c701401b6084595f000210803208044a1022454802a083a5650002a8801c0c14a00020,
  0x1861c8009c085890005420a528001a0800f2500556480a20804b0b00be9080100800e3b00ab308084080fd9f000f7880260809185003bd4800c08040db0008d4802258fce0003602b11c0020080071300d78c800a08001b720fb2080200802683000920801208016190132048004889be4004208000655a6090807a02af2c028208001af08002b302529900be52fa340060081cdad0000b48048080026529307c803c0804fa900975c802436437403ae080022d0c2d30803e0814363000194801208012b5040b50809608000bf08002a503785d000c0c5ffc000c0c244c001808a5b4b00005c80160801a4d007c3880120800443018a5c80200220240034019b9c005a03f7080024a99530046a0800d2d00289c800c0829f1b00062c800a080060702ffd0802c5b3258001008035bf000e8880020801025004f3c8006058358001ead623c0028080606b00213c80e60802519004190809a0807b370016ec801e,
  0x82060f00016c802e0800469010ef0808008035dd000bf0804c07ad180006080100f325f1480020db578001603036c001a080141b0310d8802202fc94007e10e4380294023a00019e0800cb304074c805a08000d3018cf0815c08008f549b16880420806079013374802c080137b0868b4800c031c9400362e1df800060a9e440006080010f01612080480806c05009e3080100800611003090804201d42400141d1cdc0018080f2690027dc8016081444f0026e88020080015106b948801208003b961079c800a0764d000140804bdf02ea1880360291ac0030664f4c0012025828001208026cb002974835208026050065d0800e080d4e700142480700318fc00a4087fea1000034819208022870228f88192d5002c00640800a6180e8848042080006d08000e50db1390024038eb00042080127d0411cc800e269e30000430b1a8000c115cb000321aedfc0022,
  0x8044bf0012b48012030258005a08009552e095c801e132b28001a0855ea90000ec81440802719002efc8012027308000404ee1000540800829015a3880b408003d70e1480812808100fd00061080a03af830011608019cf0a17648016215838002408000c1175890803c080994900ebc88018da3e68000e0800071111b14802e080233504377082d620000074921a480483038f400568dc8a8002a0804b0d000b2c807c08489230002c4807e080002f07800080482981d00026080004903a7b480180f866c0042096b900034080e9830006488042149eec00f2d436e0001208cbb3f00007c800408008415a05f4802005d27400549e1f94014e038190003e19ddc400c4080004f100af480860802f11000920823436c05801540800503003e10801804686000240800f59007938802c08210dd000100805a080cf550002ec808e08031190349b0801a080268f044e6c8018,
  0x2771cc0072100003b3952408004080045d0041b88008026ea8003a725304000c08001c91efce4805a2547480008081d77300015880d2092855500002c80420800e4b0383f0803608008710d81b48112080156b002460842604299c00ae5f71c80066cd959c008408000b5019b6c8032ada0400042080019902cfa4801e4c9400006613c694000a080179526eda080081da8b0000426f538003c08020c300093080447730a8006689e72400240801d89010294804608009e37de1e88002080007f02a74c8076080fd990033a8800e081507f000cec806c01f8c40036082a6ad00087881c801ca98002a0f5c3c017208087b300057080380265a0002a1152ec001c0f83c40048080033700468c80bc0801e0700102480600a5274007c08004b108358c800c0800a1f042c0c8050080115f1d2a2c803004374400cc080c9d900920c80100802903014964809c,
  0x9126c012e08021f50e2e58815024b1b800180808891006998800a080594b005e4481460806631000308800404e0000030080326b0014a0800208011ef0bc6b480b40805855001a8c8070080035b049a7c80ae0807aa50005b880c008023e3115788801e08001cd00bf7c808a0801877056178806001fc68006208617890000ec801022ed14001a41b21000100c4770002a08004cd002eec806608003df00d71080060221dc002a080c0bb0030f080068922b40054035e74007808058a30005f480082d3d54001c0814d370005ac808c53fa040144080059500c3a4858c085d1c003c194e4400080c9bbc003c0804be300166c803c024004000a0800443151f80801209f8ac0014080472302c0e480160800c1104dd78806c08000c70c5f108018071a0000bc080038f2fa508800a0800a7b00bd2480020800301006190800c08021b300b3188028080008b035aa8800608000bf04d88c802c,
  0x800f0d61ca38809096ee28005a3b131c000a23e5900038080062314e4c080fcadaaa801003943c800b0064ef8018c08c230001e080044f027ca4805447569c003a0d0c0800440f145000400807087000510804e0478bc0006082e82b0009788024080010102dc00801e080083f005a84800608013371d251880780800a7f025698803028d388007208418db000444832c0805e390050d480180274dc0034032ba4003c0810cd500102c801211d5880014080052f0741108018081059d001c60801608012c1000f8480a41937ec01ce080f977001a9081d43191c8004008017a5011628801408003b300854080fa58d8440002085a08000408005ad0a0a40803608000ef04b33c807407c9c40028020d8400248beabc00245dc6cc00367f3c20000eaa6dac008206a98000b604874c001c0ca14c0084,
  0x823f3f00007884b8cc22580016086eca70001a4800c04689c002408000ef11109c8014725924000c30454400460800f674c6bc0801808024af002310800808004271d5000807e3628b4001008001f7308244800808019fd04d5dc803c11c8f400301cdbe400ea0801319142c188004025ce0006008007370872a0800808368470001f0801208009ef0042a480580814ad300072c80140c981f7000004801008014cb01149c8026319d08008e67f524001208018fd00418880b401c8c0026408013c3343ff88012080023301f50c80b65dfdd8002e08027950010a4805c033ecc003a080415901ffe08012088b24019208001010172c8809009f938b000018801a0802e3300148c80283bb26c00140801b9d00a99c808a189e38008408949ff000050807808041ab03bec080180586700028082337d0000c080bc3d98f8000a0807b9b0064bc801e08002a11d4dc880b008736a500006880c0,
  0x1895fc02200800e6b001584803c67da0c00540864ea900002480540801271011a0c8056086828008e080029300657c811004e134003c05893c003c08058bd00037c8042080184d016d38800a0800de70896dc80060800923003ca8802c697b400042081019f000644809008010bb0032ec800c0628f400300801273150454805e028b780150089a78d0000d8802408093c7001f80806211ea6c00660807d9f004c108274080008908000956a30c902d8080045d003e088016080023900e54480242a85d400140801a89005444801e0804cf3000580802aabd54c002823814c004e2feec0001a2c76a40004080071f009bac8024080722f0016a48056023c3000280800049d52dc080300803c6b0052e0802a41715c00864b2b000054080728f001f488054082bd3f000310801208019a90038cc80540605fc006a55aaf0002a45e87400d4093c9400d008002e704311c81b6,
  0x80309100aee8803a08001f701f59c8002057790003a3e34fc0008080039700f974800a0800ddb003b888030084fba300004880860825f8100050c80700801afb0131c4805a08081a7000408824e0218ec000402103c00320273700040080325d0049b08030828570002a02cb5c004412eabc00340800c917b6264801a01c618000a080a855000594800e0801529022b68807608273af0000b481f40f46dc013e08160a9000d78801e08008f97fa6148054081f2dd000e54802808011274def74806eae4c180030080026b061198800a03701400146107ec007c050ea400ce0d6cb800843d4d10000a243924006008045f504110c80ae04134000ec06bf6800360dd884001e01abc00016a4bd64007e06f978003e08028bd00065c80120800443006d8880165b6644006608013911c050081501de02000da0802e190251448048,
  0xd17a400400e09f402e2086040021c08003ad0c7a28803208002f9080033d00554d00302e0c340018080c10900040c8018080058f00884c80540f1e3400120800617006a18800408038d7012630800e082db4001008005930a2a2c803203a8b000760800b51002dfc8008080022322cc0c80c60837def00014880c401fce0000801ca30001e080062b0097248006212d38002406a4c0001e0d92f4001208009ef0020e0802a0b1334004601ff800024039468000e080142102dd04802e0c5940000e208364004201e8200112080d687000114827e080383300070080849280b8001c0800515003cc0803c02c1480008559b28016c2a5520002cb3a668000a06ddf4007208002d700a2f0808c0803cdf000dd880524f5e64008a13aac0006608188ab00018c8080b9bc4c00121dd3500018080016fb490e0803c,
  0x803ba70018b8800a01a8bc003202fc20016808102830011f0803408000df07762880d20399cc001e9582d8038c056150006a0ed504001e024d20006008003050832208008080012508001b11256310006080bc330002d4805401c3ac002a91d31800402160480008084a4cb000068804e08000292baf0c804808014cb02863c80120802d1f001bf88058080748901b8b880aa1f6dec0028080007f180ec4803816d684003a0800f5305067080b0080819d001990808206f8f40018080071306f5348060d00fec006e08016a9198500810809091002f80800641036f00805004b86000d80800c7700f01080ca0833c4002c25205c002216bd800032350a94003629a530006008008db0088d0804c3c9348001208003a94ae8e4815c080121d2cdb3480ae0800c07014e2080180800371008910804a093574002a08005bf003bf88012080576d0006748030,
  0x367b44003c09628b3000014801c080254f000b4c8006080011b080022d02a13900320d5efc005a02653000280a1460002c080032b01580880460801ad70097bc80180887b330000cc800205fcc8000a0924fc000e08034e102e468809a08001913b8ee480060809da90003d88050288c38004c08007db0028e0801e19bd8c0086024e680010a2dea800c208053150063348066080d70b0004d8808a0bcea8b000004810e12e6c801b008003550058e882fa0804d950003dc801037c5fc00480809e5f00d6ec806863fd04002e1a4078000e6d7fe4005a027008006a08045410006cc80124618800014282308000408001e711ddb08002081180d00010c8046080025704d340805456c26800660821a91000564801203d72800ae0853bc001208012b90d1f88804e1f4d5400325048d8008408ec60006408038990263b8800c0df8c00074,
  0x3e8a4c000e16e4d000a2a8c76c002ac95168005a0874e670001b48100084eb0f00005480c0080467b01307482b20d7be0001408006f1301b2880226f225c003c0802c570116f480120963a8008c080024b064940804c0999b3500001880920800af138e9fc80600803037001e6480487b1a8400482f4b9c00280b86ec001a39e360006602a85c00120800977b71f10805e0e9db400680808a8500389c80e8080f9a9002ea4802602a15800ba0808a490027bc80069dfaf800228c09ac001806423c00fe0818f3b0000b880c408005f3588a50801808012370fa0e080080838c4b000050802a081dd5b00014c805204f4b8001a0803023000b2c802aaf903003660801f9101c4fc82740807ca30007bc80124169e800a28a5ebc000c080116310d814800617e77000981ae820004804ea100088080097108acc080180875700026,
  0x8c0ee100001c801c199704000e080f30500360880580211c800920511c4001008711d70000848006615dc8000c0814cc90000c08042023fc4002a0d342800bc2581f000540223e8001c080a18d000c3080440801f75001348801098a6d8002608083e700021480a60802113004710801a080083f00ef5480ba0801163034d78809003c5d8000a08000650f516c8080080b1b300181c808258a73000981652c0007c095969100001880de080127900468c80540800869003b64803c03597c000e9c8c3000240853d0700009882b604d5ec01dc398e0c01d20800cfb0828c0805c0812fd70008c8801616ab14002401e564005408003011c6e6c80080800a6708c284804854bb0c002801c5cc00300a1561700000c8008bf52ac0022100006515118880240802a6d03b10080128e3c2c0038612c640024080003d080047f066a95001c0e3c340060,
  0xd48b6c000c54318c005029428c001e0837e130000b8800465ed1000b008051230017b08022080143b00444c801874d33c003c05ccdc001a08000a301e0d08028083bb570000c0807e080069d05220c836c080614b000474800e79d570002408039b3000c088066080004908000a715ca95004c0804bd9020e5c80920800301080044f015101001008351410005a080266e43d40036080085d002768803c2cf2f0006697c69400b2080085917f58080de085533f000054802c4855b4002a080132d0399b880401d3fe80018080097701e768800e0908d9d000044800608001f3014cc08016063bdc00202fcce400120801231066670808e85cb9c009e4a7ce800ae067cc40006080723b002030800cdbea38042a02838c01fa0800029080022d6c34710060097450003408000fb08001990140e9006e0cad6c00060ac7800006049bac0024080066534ac748046047d60007a,
  0x8002230266ec800a080183705c41880a20800923010a1c807a08002a106395081800f7690001004ee70005a08001150b2a1c800608005b3002a3080180800167051a80801e14859c00900801b25000da480de01f248002662daac002a080055d11c21880280805abb01d4488014057ad000700800fd326fc10804808005bf00fde080ae08000490bc3c4805022d4bc003c08001f70079fc8010117cfc004402fd9401b408004c7007614805a114648001a02a31c002e080094f0073c8800c080010d013500806e0800c83099c7c8028cb1b040038080055707e08c807006c96c00140812eef0028b480160801a11006cf0835a56ca0c014aacef1800140800e57004240800c0215a8001ec7924c00b4080582b000a84800c17053c00d2060c88003c12a01000303e6b700012d613fc000c23a25c013608000b508000e303da5900140803e41038de0800a,
  0x2593800441947e0003c2731e800a0080203300d638809030a5d80090080022d04b108807e4c9be400620802ccf000f08803c019f1000ca061f2c011408035b702b7dc80860800dc90030b880900800f0743b298804c08c053b000030804a0805efd00149c83700ae51c0056970d300058167ee0000220dcac0004246b7c001e02e908000e5f79dc0048082ba41000164805804efe4002a01fcc8004e080018500b67c802608128cb002300809010a120004e0851ded00002c8048026af4007c022dc40006080352d059c1081080800067080060d02d8a1009c080017b05632880600342d8000211f4ac00483c07dc003c0c6444900000480cc0886fc007c0800617009a14806e08019991004b0803a08013eb00d5848080080dbcb0004cc802a08096a90001b8810c0807d8d002eb0817614b76c02040239840004080194921185480bc,
  0x2a8640000c08064db005fe8801e08082f900d53c8060080052f008574802001dd94000a01d628015c08000fb080016f0b1061003c08000c5018348807a080007f0e063c800a0800115012660802608000d302ad94802a0f370000581bc930001408003371b3008800a08002a522674c80d44764040004080006708000df048bc500a421bdac000a081c6690003a883cc080006b05cfd0800ca84f6800440800257008b10803c0802897004178800c081c2670013408042046b7400160357f00068080452b0004c0807601a6ac000c08005f3016be4806e0918e0001e0800059039acc805e0800209012b58801405af4001b4a58508005a08010af000e94800803349c004c0d269c00027c5218004802499800760802da1030ffc82d00800959006324808608001e7010d30800608b0f0f0000148016080429d0091f880140805c3900b29081900f759000922bbb44001e60c4900004,
  0x4b35a40022080033506b1f0816a4725a4006a080387104a17882de04687c000608005511afae080402259600008033550004208234d10009bc803c0804df90029fc8018032e84001c08025b10335f480c8194bb40040126654007e0800a6f027f6080fc08047c30023e880600800b8d00739880c808008830b7a788054987e90001c080036d018d08804808ab77900001880b0154388006608000f106a0f4800a080ce0b000618809695a27c001208000bf1076b8803c0fa860000608006cd009a2c80603f9abc006e4fa85800a202fffc00060800e750bc5a880b4080692900070081bc08028df00c72880fc08022750007f0815008003a900659080461bd10400260802c810b7ab881c890a7f800ea1aec24006a0e202000066f147c001e08000c10d8018800808006df0af8088046080608500c6b4800e0800ceb0053e080a0497760000c042af80024,
  0x816e05000938823e08033a101b5f480540855f07000174800e029ff80028081230d0014e880020802033083ce48030a8eb4c00122fb9300030080092b1133508040082449900015081a6091c98f00002c80d0080015d0269dc809601b7c800aa080239500070c81180809df1004104802428ead40006a0eea00006080002b080007f1909750086080072708007730026d90010062a480018080109d0368b88054557190000e080684d00030480d20802a13003370804208005fb0057a4802a0585e8012a01fa34006808006d3a8a51c80120628900022b97f0c00320c6628004c0802777015810806835de60025809252f700001080280805d95004c208068081844900209080660801d2100c724801886fc740024796abc0058084b8d1000084805608236f30001108190080d12d0001508030080026b9deed0801a0831b1d00064c8034080a7d700954c806608075eb000d3881860800f470146dc80240802ea50157748050,
  0x54c1c001c080009d0667d4801a08059f502d4c0800450a6a800140228700048189880003cc3ef48000603c2e400a0547eb400e001ba9c005e08003f101b240803817245002d615a52c010696e83800660800f43000ef48008082594900037480840805ebb00028c802eb625d80068080049328d768800664acbc021c080202d169874800a080025f008250802a019ddc00ce080276d009a4080040709c8001201c8cc003633622800560f1e8c004e08016d915e7e0808e080023b01494c8096bc00e800300278b801b0080013708002ab046b1900b42ce2f0003604a45400bc08102130009ac801e08000c50665508042080f9fd000b5c800a080153d0f2e98801a080762d01863480220800ad9025740800c0809b51006c4880200798b8028c0801b3b07e510809c7592e80068022f180018080016101b178803426ccd00014,
  0x1a0cd800241000013bae740805408043c700303881f00817d2f00076882300800c91062d28817e0803ee700891c804404795c01b098c434001c0488f40018131e440044080d9a50002e4802208141290000c0801e1a9bbc007e0c2538000e6cca4c00242af90400360326380022080026900912c80380802ba3021074805808003d7003d8c80120800b650298b0805c081fe85000a5880420805f630048f480600802c870060748040084d7950003b4803c080bf8d002fc482be08030b9043bc083c80800503028630800a749d6c000e0ee58000240807c370005f8804208007f70ecfec800408006f168aa14800e04dbf0001008074b7000210803c8aa6c80018c61b4800140847a000480ea4f0010008034190004b080f80800a7b6f0be080040800cb90013c8803888f9b800060804ad500c01480040808fc900285c800c080065300576c8036233d30002c0b85280006,
  0x80399500098480b45b7ff4031808d618100003c80261a1e000064087cd7700004880320dc5c400100293dc0006080017b009c1880989d3eb800fa0667bc00fc66d554000e0802eb10649d0801608003fd0106bc804e08009efd49808803e01dbb400480ba9b55000004801008002958fffdc80480810dc5000924802c080e7cd00387480420806c5b0115d08012080051b0062bc807e0800b150159d08010080004703f75080200812dc10002908048359200003c8c7778016e92bf1c002a20de68008a08002871b68cc8454080127d4276a4801808010c101c08c806c1de50c000208008e901c7b080240800dff005f68803c08096cb000350802208006cd2deff4805608146650007a08016052314003009db06f00000c800610bd08000e081c19b00014c805a0947f800243ee1f000542e8bd8004c080541902ff108018460d4000d2080163d27318c802a082ed80020,
  0x809b1d00775480b4284c8401869d76f802140800859004cb0804a5eb2a4000c0800301080040f00cddd004e2d6b180004087ea00042081d42900054c80240801795017a5480742a4a2c004020331c001e0664b0001a02849c001e08004ff015e008022080b5a30041c4806e080080500e9e0800a08005e729f09480140801541000e2c805e5f2458000c080028703c4b0801e0802329004614801202415000f2080655700114482080a088400300800cb300147c82cc6274cc0078030f74001208072ef001a50800a01d82c001a7bed380028080295d011268802a08008ad00cd8c806c493fbc00140b963dd000004800607c888001c06e040002a093577b000024818e96a9d000588b3260002681983c00ae13ec68001c0830400018080d28b007a708030080316700315081400c00500012080010d01061c803008168ef001e348064,
  0x800503278a30806608164a1001fd4801e08000fb080044900f289009e08020e70008d480e408003a10fe53c806a080fa7b000210805a02a8040042084090f000078803e6597c4000c0b5a1400300381c400340811a1d0029c480060804031006090807245f51c001a3269c8004e031e44002a080f499002fa8805a0802f27005cbc80ae0835a290007b8805801d3e8002a08002e301487480361e2e98019e4a2b840188433624033a0ab10800080800d215e1dc8807e08062e90042d480640f45e4000812d45400120800bc34306c0803434d17800060803d1f00045c8060418d4c001a080098f31ebd8800c672340004c0970e8d000018802c0800ad9006610800a0d6dc400f008057af001104801a08000fb08004450132e900420809991002d4c806c0813d1d000194801c0f0fb4000c080025908002b302fdcd001408072f5015e6c8016091651900001880a80838edf0000d8824c080b53f005640807a,
  0x82cd8300054c804e76c0980084080013d025f5080263d9b1400460768d800440800c0b02f030804008001eb080031d04c291007e08005db0035ac80f0080e257000ec480805f7c5c000a0806dcd00dbc0801a08113e300196c803c01d66c003a08040b10010208008080011b080013334b431001e08009ad003b24801c68db64006808013ff00235c808e08005f30113108206061c6c01ba0800d55037350809290de7c008a08034370014088040120978002a0800a9f003fb480120800dd54b06008020080079d00d6c0802233bff400c208010e700159880700d61b80062080044f120c7c818c0806b5f003074805e084c41d00018080240808f99002478801808236470000a88002080f58300181480420801fb5004880802a081edbd0001fc800c080271905b744804c08034ff000744800208015f7038368801c8712c0000c08019b1044928802a021c84010408001370800617021605007808029a7006e44806a08010030375788338080568d00495880c4,
  0x804c7900e898809c1159e00014041938000c0804d8d000560802a0647240004080004708001672760fd001850199c00b608156a70025288090080fb3f0003b88028080285b019218802c0802f09003fe080a80a8070009007d21000300816727000a9080a8080a58b005500804e080c3710005ec80dc08002ef14cc7c80ea08006bb0032e88416051b5400cccf1c4c002a4495c0001c039ca800800806fcb008d6880340800a9726dba08030080018ddb81c08018019ad0001808003f5008460800e39133c002e058f6800560801b410024d48040a8ae0c000e080017b08001cf060a6100a0138d20001a49534400600800ce51ee38480824476a80042080062300558c801e08050a10016f8806e0625ac00220800e9b1648f8801e0636540042ae0ee8002608016690017cc807e08003d70ff880847a160f1c00460d7a000026a9406c002490a50400dc,
  0x8024850b62588178080042d49ae08813e080188504bd14801e08001cf08003fb01ebd1000c01cea8003e08002cf0800757005205002861b234002a,
]

theorem S0 : RSFrame.seg 52065089000000 52065089996960 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400445050110015150011410411510104441451101541014414510410015500411104510500450404405141451041451444451555551411411551455455455551555555450455555451551455555551451455551541555555555454551555555555555555555555455555555555555555555555555555555555555555554555555555555555555555551515555555555555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555515555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065088991808 0x0 D0 9269 = true := by decide +kernel

theorem F : RSFrame.finOK 52065089000000 52065090000000 52065089996960 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400445050110015150011410411510104441451101541014414510410015500411104510500450404405141451041451444451555551411411551455455455551555555450455555451551455555551451455551541555555555454551555555555555555555555455555555555555555555555555555555555555555554555555555555555555555551515555555555555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555515555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065089 * 1000000 ≤ n → n < 52065090 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065089000000 52065088991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065089 <= b) (hhi : b < 52065090) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065089 52065090 RSData.cov b hb hlo hhi
