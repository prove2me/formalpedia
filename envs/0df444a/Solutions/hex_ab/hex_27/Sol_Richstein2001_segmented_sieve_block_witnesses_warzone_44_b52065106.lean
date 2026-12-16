-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065106
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:11.21505+00:00
-- url     : https://prove2.me/submissions/543ba363-938d-4edd-ac0d-4459c3ec2018

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065106. Every even n in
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
  0x4135c004e08089f5003010802205591400060fe4000098080080f006b30800a080010f3fc1a4802c0803e330022b4802e05c058002c084b8450001f080180804445034480800405533800f87769380058026358000c1962c000124fd07c007e08011ab458ca0800e02fc8c020208023b1006a8086ec0950a800c6147784000c42fecc0010081396f000564800e075838001e08009eb012ff4803a09aae80026080039708beac808e386970007e081c5df000e1c802a081e6b9000d20801432e2680058084b580002080af13009c04806408229c70001a4800e0800b470312a0807608007270401c48060035d9c000e08001b7034748801e094525900002c803408005930c7e5480366be4e8001e08011a700683480c0a2d884003632322000380801ab9000910802a3925fc006608002d70110908022095a0c00420801517000d689628,
  0x6b7d80098907a38000a0803853000bac802a081008d00027080540801733001bd8804a1c21340096074f4800ba99ea64000408001671e6d5c8030080098f00218482420832923000718821c0800b3f8de9508034d21d88006c0800f2500b190801ebad8b4004a08095b9010de0808e096627700000c804208004631d880080d2080044f00819c8048423d14013408004c129de5c819008006171456a4800e18795800040800d814af760801e0a4994000e0a89e8b0000088060080023b0c86a880040b5b00001e0890f4002a08b9c270000908042080057714d9e4800c0803ee70015fc80121030b00026080085f0049648066089918001e0802803007c9c800408008276b181c800e08126670006f8801608016db01e474805a082ab0300043880720808fe1002bec80aa08022e1024ce081780800ceb0258f0804808285710002a08240895fe000a2080002f1338b483c2080166f01aaf880d808001c100f8c880de,
  0xb6b9400010080144d0530a0802a080562f00198c8014128a040016083608f0005b8805a2e3794005a080023303d2f080125e95fc00120800269080029500f889002c0801f5100e7b08034805a280044080019900e000803401f30800320808fb30001fc81200210c400e80d797c01dc0800f670290548054080d9a500046c80d2086e6750001a082ec08088f3003108805c3f7130002808093e5000240804e0a8bbb900000c80080c54a400d009af52d00000c802a080328d06d920801811f31000120800f7f009a4480080a6874021c310484003408007ed016b54804e08008f5001e00802008224b90001c0806689707c017a080becf00160080063c98a4002a929960000a08004450059c480120802f050291188066073f8c0030711b0400141b179c006a080074b00ef408024084af8003c08017bf001680801408001d3229a9880fc4a29600082123e34008a,
  0x80988100675080480800269008460832408001df080021d04bfd9002a30ec4c004801b174009608004812b8cd88008081c5290000c8801e0803a31013934812692c3b0016c081123900058882d609c7a3d00000c8038080110500795480361309f00012219cbc004c0ea1d4002c08038e101ef5c801c968f34006e080658f000a288016080a829003cfc80261f4c3000700839fc500021080020801ee3004294807204307800fc08120f50012708078080098902878080580a8630003e2f0ddc0016080082707cd88802a0e6bec00149479d40006080177b000fa080900de980003604d58400ae08034a50007e8800608035bd000994801008001cd018d8c805a080003d895488807405da70012c08000bf02a6e8816608030fd022644808c074bcc0060095ae5300002c810e080015b080035b019b29042a08008bf098a6c815e02a0f8001c080d60300027080180801b73001ce0800608000d309543c804a,
  0x8015490119f080460804a1d00888c80320802897008680800660b7d400160804c0d00dae880260801565000fd480fc08088910007e481ce080cbdd002458814219371c00f65ae8f805129df09c000635b778001008000f1a93a58801208004c100f2dc8084080007f0a57bc802601b41000400203d000260d816c00120800e090c6bc08028cbd750008608024d700478c801c092156700003c800c080e243000534800c08001b7027c2480540800e2f0023f4800274d1f000340e1378011608011d700409c809008fb3c01500489f400fc080032b0072ac810ebc58e800b4a4770004e4080082114f178800e08740400069178d00010c79c50001e08020c300981c80080800347345574800a01cb30007a08041cb028b2c803c070b5c0016085d0010000d8801a022a5c002e065718001808003a94b6df8800cda412000c60800047080005904b5050072,
  0xa971c008c07dcb4001008007ed039da48062777f50000a08147bf001b0c802601ed7000220801a35012d44808008001af04831c80ca243138009e0a619c028c4a49b4015c082f5a50004d4804e698250020008ad1000f008001bb02e7308060117a9000341a49d8006e080034709a90c802208003c701c848804208003ad0b915481400855a830003348016080ce8000c08091f9001440800601b0e400189438e400060806b89000f78803e080013d56e28c802408003e50221a4803c08014710050fc8070080085d002ae480540803923035094810a084f8e50000a083a00800e3b086ee0802408002e700c2e8808008006df193b2880480bc66804900812e870016388002080006702316480280842f3d00009c802403026400300800097240ccc800208013490065688028080684d0007f8801801f4880032080193324cfa48004080052f00a8b4801e08000f104fd40801a0805a0d0183c4804e,
  0x14fe4c000408143fb0007a48006080001f080004908c2810014081181b0002a880220bc36400320800ed111e0d0813c080337f00f078820610740404c8c6b8c4000603ca30007e0806f9b00055480c40800d21001a04806c2e1574003e1254f800280803feb0008e8800e0518e400880f012c000c0800b110082d4804824ea9c0032081d6e7001490803a080001322d9dc808a080fda9000348800c08001e708003fb009751009c081f6eb001458800c0800067037140804a569f6c014e05955000207f6750012408020e7032ad8804e0802cff0017ac800e0802c8700067080181b6320000a1c87a400386fe1c400c4108984015e080009702519880be08023f308b16481ee04be80035808000e31f79d0800e67237c007e080003d080004fa8ff9900400801e71009be880085b2ff8003a7e813c0018141ffc0032080042d005ea0806c738698001c08001c91fa3108102,
  0x84658002209a2e400241fcd940008080078b0173bc80344d06f4001a8dee60000a08069290003fc80080c7c905000004802808052ff000324800c3de3840002031e10001204a36c009a2d0a38008c0826407000220800408003a18edf88824008712610001388072080315d014fac818608001511166e88020a676d8047886a0180044140bd000420800f1700353c8024080289f004dfc801e20669800120359cc007e08009ef0112e8802408009350173008006080059301354c804e080052704dea88028626b38003e0f7594000a08008c3033108804408045f700815080060807e2b000274805a08221a10013908012080275f00104c803a0d0548004e0800acf2c72dc8014080008301b08c800c080606b001784801e080094d020080801c080073733a218806e31dd7c002e080078ba1c0d08060080129700fe1080f81de1e0002e08130910033e480260639580012,
  0x829d350001148008080007f15e08c8018080029300d894801808199130006c4805201af40000208006791654648058080844f00bc34802a08010c1066bb8807eb376cc007409872c0006081736b00020880220800223c7a0348024083365f00012c800e080a987008ae0803008020e301d3c0802801aaf000a8077a6006062c66dc018c0804879002b74801a080aa95001538805a08006fd0810bc801c08001cd021a2c8114080636d000b4c80020b6710000c42b97800ba080b17300059c807e0800685024b3880040c7860003e080307903938c800a080094322b870801e080028d006414802613b308002208dd140044080cc1d0002bc801808032990005bc8006080007f08002d70d0701001c0a38a8001e12f90c0018757854001208001153ec358807a1bc1540100db563401b8080453100a3048046080166f0928688368080042700bd38822606921c01da0802abb001b48804a0455b40006,
  0x80038b39e00480444ddc64002ac5102000b404f8f80430080033d00fa9881220804e9102cf6c80520b2410001408012c1073888806a0611ac016206e97000422fb32c017608536b70000408006080c119004754802a08337db0002e0800a03eacc0024025cd400c80800493004e648022116c10001a0804c07000524802a08016090142a8803006057800400800139080049d035c59008001ec08000a0806949001af4800208574cf000070803a4e4d64001e080062f023a008084252438002a0847aa70000cc88d808089390058dc800a080063d009660801e080227500978c802a1a35b000181398600038765250003c0819eb3000ed8802845f588002602654c001625f530003c02b908003e0864a2100003480100c0dd400381ac1a4004c08071d1000bf480180e2c740030374f64001a080055121d390802a6fd8440034,
  0x31f374016408002f501a57c80960806dcd00138880b44b5e1004c81e8aa00198b6d17000283f5b200030080013d056b8080500815001001d60800404db08000e07d2ac00647ae61400aa2328e0003c08060bf0004e880340ca4400078080001d080015d434a9101020800409005544801407e844002805d9b40006044388004208ec62f00003c805c08031a9002e6c800a08005950fe1d88032428654004c0515940002080108509413880a20800d0100495481000800a930026dc81d60c9218002e0e81640546529920000608000f164d6c4803e08b13801481000233051978801e0d1a9c004e0821cfd000270803c25a808001e096d08d00000c805c0825769001144802a01cdf0000c080084106df18801e08085cd0023d4801c080326b0005ac80740807f8701047480d80801f0f00f1e4809c0800d13022934802a0800fa701c2408048c90850015a,
  0x808cf30004b0800825dec004aa083413b0001e480461b59a0005014fd4000120803b5900049c800a08003015db358808a0800595010d9480061c7d7800120803ea1000e0480080812a870002bc818414f4e4003e1cd3b000640800821003a988098063e0801e6080202d068d34802e0800a21009f908042080e8ed001194800208003b300f7d880460482ac003e08150f7000580804008009fd95a000803c0936a80060042738003c10001250bfeb08026089684100009485b2081ac5f001360801c01b01800480e698800540800cb5024e70806e080b7d1005d6480281dd03c008a087142f00015080bc0801e2500147880b4080194501dc908070057c9000a201da54001208003a10118f880500809ce90001d880e22ee08400380831aa70001dc801e08001cd080051500fd59002e212dfc002a02df48001ad8281c00180800b6f00daa4802e08000830800095118e19003208098f500b1a4804c,
  0x8004199213f083b66c5bc4002a5e613000ca0800b6f27f0fc80080c977c00fa272e6802060810b2f000f8c805e0a9a700038080015d08001af07a6210036082ea5f00034c80123e7fd000340374e80012080454100270c8060026a3c002c0225d4000a09b398b000018802005a54800420810d3f000104806408d5ae700003c809e1cd1b0001e080fabd0004fc8010bf2c7400261e495800480801d7d007a7881180bfd7801040a8a6001fc0800cc71ff5a882940803a6300bac0835c080024102e958800a041f4c005c080c137000d04803048d6b4003c17245c000608061c7009e08800a5a11f4002a0800373060bd080324da9040012029f98008e08ff34006e08001192d03708040b2bed00008080103f02bd20805808001a30a25d0806e080205f01165c800408019a916d10c80380804c57001144800a08012bf034b48802c09bb61b0000108010,
  0xc0392001380f90b002e84c08e00154081f5470001388012080b70d00039c8092099a48f000010800a9b3334002a0804bbf00052880080811cf90001288118080021d03175880022be544000c0440a4001608001af02f0408018080035f02ed7080504059100004081c2670000a8808a0800455017dcc80860805707003d8881d2080013363e8a480120800137521d0080560672440012083a03f0000d080160800da3001fd480c609d815f000018807836b5f800ba033b34003896ae7c0234836be40358d1b07400242761a40050105f2c000a08004c702b4d080500800a6f00f910803c080d21f0005c880360809b5900989c806a08036b90090d8802c080018d00d120801e08019a30c77ec81300812b11000264811c08025cf005024813e1ad830004608c649f00003c805a08026690c16b0801423bec80004080094d9dcc2080180800bdd038490803c0226980056080690b01756c802e,
  0x8040b7010cd480c2067ba0068e022974007a0409100024080023908002d700723900040894c0001208001b10596f48060081b36b0016ec802c30195400640803c650553ec801e08612d70001808026080571f00fc1c801ed6b938005809246c7000018802408001bb1ae800801e080083f0355bc8050368d4c004c46c7c4000c0805aef02bb84806208008a5107890809608003294cc55c80d0cc84e400a4080173300a53480ca08001f308001fd00eb69073a0545cc00465e1a4800060800359080035b008a85000e080004f0c59208004c4dfb800320218840036054a18006cafa7d0000403bbf800269b204c006499201c00120801b910393f080a80800161034f2081101a6080004608406db0000b4803e14117800340918655000030802c0800101017f08802a71834c0028080d88f00030c80bc130f9400e808000490e6a3c80d40819bbf0001dc81362b807800ec,
  0x87c5ac003e0382c00018080103d004a30804e0800e1d000fc48016081f1590000a880065f9b140030080175d00108c80660800883250530806c080020b026268802c0818e8300062080881bea3000240296b80032325d8c001008000975e4dcc800c022a0400800804c7f000fdc8022082ed1d0002e881800801b7302e48881ec0800043078ff0803e0844c4001608005a7007c088026080b33f000c8c800a8ff208003e0a99cc006a08000df016698826c0281e0015408006fd353478804a0bf3fd70000048042080009d080029304876100ac09317d7000018809c08000492eb450801a0806efb0002b4801804f5bc0036080025f006500804c9180a8007e08083ff00507c801829a27c00e0098b30f00001c8070035cac00120800137080035f022f09002608133f7003ee48004085a4c002c08006a10041d480242294ec003a0c4830003c0800125034a8880207d8bb80024080ac450009b08136,
  0x8011a72ac78c804e08004433ff0c0801e080110500819c800e080c49d009db880180800a8b0014f881540800151798b70827c0802db302bf6880320890ae100001c8012095fbfb000010801c07d2f800bc0801bc50285e0801e080139f00381480f4065ae4021c3bada4001208038d50010e0800e08006df143b648010c6fa5c000837dc0c001e1664c8002e0800e27003b94802c0215b4005408c36d90000348016080ba5500261080507b92f00088081ef770001e08062080467900536c843ebc49200300080031d034a6080122c0fec00047c500c006008006fb7f2f2480de0803a03002ef8800c1373a0004a07aaa40016041be00048080112d05bcb08020054b9000600800e87002f30811808003a90488a0801e080005308000d33f942d001809fb1c003808002a500b3ec801c0801aab002514801805279400320205d800640800d2100129080306fc570008408005d500dd588006,
  0x80099b001de880320965cc01320805eb7002930823a0847cc010c04989c0008080be8b00049c804608178c9000258800208003fd00a98480160b4be800420801a6b021804801e021228002c2c5e8000fa06fbdc002408001cd016ecc80a20fa80001ac083799f0007a881a808000fb34ea0882300825b37000178800a0801ce111cdfc806008014cb0c554480620800aab0026e08028080341b00939080381539e0001c2da3680026037c6c00820238980080083387700008880a6089e1400623284c80142080085d024d14818208001670147808040080006708000b5024001003808002090082f0801e01ecbc00480807bf1000c4c80280800aed6d4ed48012080103f063510800854d540001ebe6f640006080014b0800269062df9013c080086979338080f809a1900004080004708004270b014900aa080131913a23480280800595004884801e7af0e8002a5b0e9c02ea9779800052,
  0x5a4ac802640800c9500c0b080c608729830000d4801e78731802c40802443025300800a7c54d400140800f290256ac8052caef6000060800f0d59fafc806608003350082c88206080074b60ad3c8006021410000a0814503001b0c809004e30c002002182c00340899625000084806c081e8bd00164480de0802b8d000840824203005c00283582fc003e01feb000460802e390014c48116085ff630000c8802a204e0c02e009759e7000024801805538c003801d41c0016080067f0afc08803608008cb20c964800608214a90005a0800e076364006a197670005c08002ef05ebe880ee07cd9401344bdd2401504b2dac000a5907c00032080565d00322c801e080e717004160803a080130717fd8480d808001af08001b1012ded000c08895f100003c8030ccf3cc007a080082100f41081b008013ff00bb70804e0801ee3005b7c805a08248ff0000a08016441474007e,
  0x1ba1b80042080a075003174801e089a5110000788008080095f9466e88024080147104cba0803c08037d500dfb880ae03793400be08e976d00003080180801f75001ce0801a08002e3269b6c808e08001cd0575d0802c101348004e0858b8b0001fc80dc080345701ba8c8182a47f20027c04f058000a08001e7010164801e0800de50052688026080028300bbcc805808031f7001fa480440800eb906571c80a2167510016008003a90229508236080041b0ae1fc80240801c3d0058dc8054080349d00064480901c5b6c001c714b34000c08134bf00174c800c081e4d90003b4800e0800a6107b6d0808e08000290800377087a8d000cd413fc008c08008e10339bc807e0cde5802f858c7b8001e05edf4000c080094311826c80900800b2d0181bc80060de3780030081c0c90008b8803e08010a504225c800a080abf500c64880a4082346100092080368ab4ec001e08003a101cac8800c2085a0002808003d7034ad0805c,
  0x1fa04009e0800c830249d0805a08007bb0071bc80540800bcb001dbc804c15f78c002004a3bc004008006bb5641bc800808020ed000ee480160cb4c00012a0586401860800dfd02919083540254e8013208031c30085d4801208044d7005160800e080ee49000214801e08006850040588024080c455000d408016080077301fdc4804e080048b11f9e8802a01ad2400080800355006bb48090ce487400426ee1b000361ba73c009601aac8038a09e9a4003c080184d003c448034d9173c000e2d590800220805a29000714809656a768002c08079f3000380800c08002d703e94880e40804243000da08052080099b0872ac80ba0800611042c4880ae01e6fc035c0c4ac8f00000480183df51c0004080026b09e8d48060087267700005480661de2f0001e08001d3418c1480bc08000650a1da4801001f26c002608149ef000c1080485fa40000581df850000c,
  0x8055b100889c8034080044f006c8480140800f25011ddc801808783c001208198af001bb0828608284b900036c803e092428001e4fe4e40064023c9400c60897867000018809608011fb0f12b4807408a56d300005c800a080571f009030800808035b70081a0802406da9800a0080035f01483882c62743b40078080a6f70009ac8034080afd50033548012080618b00183080ce05269400763f15180030961d88002a283824003e0804c4b01d318800628065400362f1fa00046cd515c009208003ad00677081c6080305b000804819801d43c000c080157d2044d4801e0e5da0004208001af08005090139d500f2080037701955880424035c400ac08005171f7c64804408003d70b600c80282a918c003e0d9fa8001808a74d700005881500812e410022d8823808c05bf00001881f8c5098800b01ff7a80042085348300002c807808c370900003480460800599005c288006,
  0x21b2b006ec08001070800251047e79005a01b4cc003a01b510000e081f1ff000a9c800a08051f5000cc0802002c680001c4684c8003084e388001208019db00093c801808622a9000084803e0804aef037a38802e52c70400260801e8f136970800c08004cd007aa8800441c610001838286000660387fc0030080028d02f94c807e01fc680042080247d02cf4c800e9d2f58005e080041b41237480ba028f680074080bc4500154081ce0a6c4c012a045c900018135d20000808016eb01beb080580212a0001e08000e9028c448032080002b366140802a08000ad24635c82e6080169302886082ac080187d01c2a8805c08036f700b3b0800c314828001008ff58003e063c2c002a080128f06bcf880e2090ed67000054805602a088000a0801ba70dab2c801a0800233006a908016110694008a023190005401f72801da0800e3b02523c8230,
  0x10d1b400140800125080013702d44d000a024b5800020837a35000274801e08a49b30000688048099508001213d7ac00669e3be80058080635f000648804e08004690061bc8098083aa1700007c8048080ecf5002f3c81800800af10255ec801e0800a490f5ad080240800641041e28801c0ce79000fc079728003804a4e80048080042d0061d8808809ebd6700001880783c4968002008082f1000f2880160805afb01529480921d826802680b36e8051cd9b180012808010211016f08028080022d08002ef00a7a1000e4eba8c007e0800e3509f11880787578e800420bd1063000004800a0801bbf0213c0803608000e96c7b8480740806c55002f74804e080bef3001430804eb6713c0028c5fb5c0008083846b00007480282e761c0020081aebd0003d4801c12f204000ca783d40066268ae80066080021d01dbbc8050080069d00f5748040146d6c035602d9d00010,
  0x8007c90263dc80180800751021c0c804e405b28000c080636700273080200e63b0001008002811131908036d3034400188f9bec000605125800080b6d880010023508000208009fd37ace480460801eef001ab8804a13b6ec002e082bc5700025882be0cfcfc0008105a7c0004156294001e0855c390000488024080f2ef0005a0805a0800d010095c4804a0c7898012a041dcc02d20801835004fa0805a0806053003b4480302794dc006008002ef008ecc8010080199700d26c803ca1a8ac009e08001510800167049e99005208502a50001ec813208001a5012b1080500275b000303b16d00040080006108000d3b947b100020815203001394801c0823d9100101480120801655178d10809608018430098948050080894d003df48012080075147f56080280802f810016b081aa0800d130e5a94826608001f313da10800408047bf00d75880b00e11480034020ee002dc080015d949a28808a,
  0x3e8a4001a08010fd0091408070257a600248080f3d7000710811225ef6c000e1606900246406b3400f05ebaf4007604048801ca03a55c00700800bcf007614801e0801fa5001548803e0807e350008cc804e791950001c0803fdd00ddb880360800059260934800829aefc0012149b28001c03d3200038119ff0000a08007bb88914c80380810a0f00080c817e089bb000120251340186083f40005401ac5801c20819457000b6481b201c5d000e868c9a0000208040b7001bac8060080ba25003adc800608ec70006008023dd002cb0835a0db634000402de7c006608016c306e7488038080038f32e3a880180804fb700a32880400800d8d2f54e8800218ca54004001c08c00060800209038748801241949c00aa08196750005e082580a4ed001ecba58d8008a023f2400d60800d8500a4b88042,
  0x1bcf4005408019fd002da4800c08000d3010d9c806c05cd740018086b4c008408002930090d48154080022d00d6a481820801b4f05a6e08016087b9d70001448042108390008c0801ecb02b378800c08002bd0eb640801608004cd014d548020085a9c7000194808814b02c01225000002ac45d6c00a267a8c0008080580f011974800a099f76f00001880560800a1301a71c809401b7140044080042d71479c832208001cf142578801a080033500a054803c17da64007c38b14c0042264900007e45c3cc049abac5b000e805b500003622575c003608003370058f8801a41d2a40006080062b07cf188006789a4c0012561cc8005208008f964e114802c0810d9b0052ac801813852c001608000a71096e0806e080017b02173c807208006a100716080423704ec008e0800119049b008048168cf000360800655d34b8c80e608003f10273888004080103d007a10801e,
  0x8219970000c080200800e5d005b008006081bcad000bcc800c7347940052080015d0554e8807e0803347000a8c80180800e576ae59480240800355010f2c8018b56374003810d77c0052233b80001e019d4c000c080254b00063c80360801163004d4080147ef95800360800ffb12bf548142080d973005628816e0b43840062080028d04aac880400800d790018788006080295d03d59c80020806a2b0029688094080023300d5f084700800aab00b6b08238080159717010080260c5fe4000c02f554004645471000069a06a400420800b030079808024080001f08002230c4429003cd61dc00044144cf8001e1d65cc000c084661b00006480a80802fab00b02480180800a814a9ddc80240800b5d00160c8084080a2bb0003ac808202f0d0002605a11c005a08009fd81c110801e0269840004080285b0041c480200e64bc00a02829b40060080032900aa648324080082922fcec8014,
  0xcfc3000560801c4f000bec8054080305b0099748010089764f00002480620803e41012d58802808022030b275880f2049ba40054088e60d00002c804001be1c002a080019106b1d880144b2b400006369494001606a4880044c78d00004008028bd001080801801ef90003863e1e00036124afc001e085b61b000218813c08006170270c08216081bd3f0001448320097334015a0805045018c60801a0802f7d00f514801ea61f30003c01d21800e80755e8008a50c4540018b3ea7c0086601948003c2683a000160811a79001cd4802c08031c3002584806c080206500391480460947185000018812c0328e0002a080e80f000fcc806e080036d885050800a093e3ad00002480141b16f4000a08002a5006960806e0899b6b00004480100800083058c14801408034c902f60c830c08000b545fb148102080015d0211a08348080015b08002ef059411019e3a577c000a,
  0x801a03187d8883540801e3d10254080080801e13002030801802ae00001c82c5480006091c2c007819ad54003e08000ef23749080124a44ac00162b98000002084215700037480300802383000adc80581ae43400540800305024594801a0800b6f032030801804dea0002a0f0fec00960800199080023b05cf6100ba31496c037868521c0010080ea43004c8c806008041ab007314800c0801709000c24800cacdc0400680803daf01798c82f4023a34009c082f3bd00058c818475dee4001a5b604000180224b0002a027b3c0022cce8c8001aa768f4005e080035b13fab880560800125080038f02e2ad0052031de80014080015d04d090808a08004fd43b30480040803841000894804e14a5e8001a081808b0000a480a003144c0048936a5c00ea080245f001500857c0803833000408811a076944005c076b14003c0801c19001814806a,
  0x800de7005438807208025b10029248054080025703f484802a4a76080028258ac8000e03cea4001855b9ec002a0801675002e18808e0801feb0030cc80200249a400be08011d7116df0809607ae8c01f208005ad66c9008026080135d0029cc8162080078b008ff08226ce7c0c02a208006114ab7e0802a08531e500017c8046092b80003614ce14001807b30c001e1f11a8001a0810e7700086c80284cb78c001a635330006604e7f400300800eef00404c80160806e1500d698807a8e311401aa0818d6d000eb0800a20a774003e01afc000280801367002e50808008016a9002710806408004098781d88032080010d05e81c80760800b47003dc88014080055d0bad30802a080785300079480280800a3d0c3d5c804807b2f4003c080d94f000114804208048130060008078080022301c5f0801402927800e208023c900a314858208001eb08005c900b0a100780801e950012308024,
  0x7c44e8000402c4f000200801e490091f0805acfd064003607b910009a08007ed02321480c206971801b40801ca313cb9081a004dbf000b8bc4b40001417a6680048080be5d0009888004074a0000260c5f0d70000048028080116300687c805c0ebe1c002e0801df90087f0808c046bb8004e0549740040b0bee4001404a0cc028849c0dc013e99daa800043d73a00098080aa3900035080300800679005450803408034af0026b880365cc43c003c08006cd00267c802008218b1000ba480cc1674dc039408038470567848008080443b04047480040800d215093c4804808010bb09839480140800137042764807e01a018003a1f290c009c103d34011c0801d890012c480f4080730d000204802a0800a9900673880b00800d8b06b0f8812a1bdd4c00a43613f4000a080035f10c03880440803901002300814e04e6e40056,
  0x974900000c0800cb3100f8880180828cc30007e8801e081d5eb0000c4800a080033b0b0b388018080089b00bd18802008007b52e1438803a033da4003c08013eb0c11ac801a08005f32483d88070080015d018d08800e037b4c003ca9b9bc00181000049aa161481300c954c002616c0d8008a081328f0005fc80340bf3c400441594040126aef39801c004f4e8019a0803c1f0005b4801208059e90003e0801604f434001e080725500133880200800223054ae8804e4d15fc00040c156c0122080028708003770261710022082c94700054c8108668de4006222715800f41db1d002841d84a8006a0803419008f04801a03d04000123caed400180d205c001001aa9c00960800119080018501d0a1001e081618300206480f608125c9001ff8827c080345503c00081260800265426dec80860812689001dc8802e0800c61004fbc8062080017b4a3e88802a08019a900104c801e,
  0x86c700038080008b0818e080a6086887300006c80061aad380036080044f16e45c804e0a52400048080059908349080720ec10c00a41ec934003a2a9630002a0806c9100b904801e080014b07ab80801e0304740074080132700145c813c080001f08003b332a145016808086d70005348012080033701fbf08384086a693000048803e3b32b40040080326b013cd4820cc16ea4000608019150022e8803408004490800577009f6100080804fdb01d71080cc056258000c0800cf7025de080600239600030080035901b280805e0affbc00081abae400520801073067ad0800211ab8c0012567f2800c4080017f06d7a08014bebc38001608001f30bc8a48002149878000c93a5b00022b59ddc00361df640008c0d893800c00800727006a48828008003558cef08821842c278008e08024fb00093c802a08979b50000d8801216db8c038a0813241000ed08068,
  0x8009f700b5748062080051706c250800a0801f850016bc801814205c003208008bf38b1d8802e1c893c00fc080019108002a500d4dd011603f728022623076c015808ad9dd00001c80040749340042080125300a2c081b817099001a20adb2c000c116d6c000e417278009c080115f0c736080b208055070014ac8132a865280032080e0950003048042cd1f30000a080011b7c61dc80120813843002f8880020d6cfc004202e9f00030080aa710002f08054081a3710003c88034080064d0c0cc0802410000491689d88018080022d02566880c20802a55067b4480340b66ac006e13cb80005408005b30027088054080062f74f890828610611c036e0814b5b00033881922422040036080010f3f6638801808142630002688028464ce800120806ff101101c800808100970003f4805a08022e1030a1080100ec430005095bc700054137e5800d8080207d022e688094,
  0x1ab9c00010080145901e4e0800c08027d105cc88802008077f900668880580800167603d088014022b50001e05439400360ebb3800460801763024a8c8008bfe1ec002a080094325c1a880100802b690043f880140781900030081db3d0006d0800602e6b400100800af17d957480140801849005adc804e44e0c0005a080040900697c802edaed1001620801843006a5c821c08002e303c3cc81c838ed7c00c801a9e4004e080092f51fd5880fc0801a93017900801808033fd03ac30800a03fbac002a081d633000078805c0515b00046082f117000234801a0898900018080076d00afc080d0023be0002c187c280030077798001c080ffa9001590805c0804e2b0021c8804803ad480036080127905559480a607d3d00018704100011c1f4498005a4ddc04018c08008330bdae480ae0802f57000b2080fc08045bb003068800631be740034,
  0x806c35000e9c8096080035f00703080b408004490cf00880120800649002cbc800c080470500062c8016080a2d1000ba0806e0802851052e34800a080019100e85080840d222800380820cdb0015b883540800bb900727080162dbae4001e08002aba0abc88056080b893007abc800c37cfc40136c192a8001a22e25c002208003a9003e4080de08038dd0087fc813a0822cff000a9083f627e894002a080863f00455080100800fd90e7270801851e8800018942b70002008010f303aed0801c0800e9b06d24880142169b0001602ea7c00540802a250674c4803813b71c005e645db0003c035b08001a080493d002e548048080075100e05480344453140294080144d00d7ac800608024d70017e8805a08426610003848014044084008a0b9a6801cc0800407009d5082ac03af38012008001a5077bc8806c08083330031e080e60806409000c74802408004cf00e284808a36a1f8003c,
  0xb23671000008800c080003d08002c51a9a51001639351c000c08036cd001b54801a24ca48003a08005951c25ac80021a7b6000c023356001c02025600020086337d00022080600840c390004a0839008249b300028080d0079620006008000e507ae20826c08022bd003ce880400800d850b011880360805e490006248020d53c140018580234002e08001f3080020901983100500802d3b0010d0800608030290213a4807827b0b40016d07d1800a808e13fb000078800c081066d00012080124210440050080374f0136b480e8580ecc015e0f2e10006408046f9000468802008001b7025bc88004080004f080010704f801007a024004003c24101c000425ab2c00389dd99c000a0800223135c18812009f04800c2080048170987c80c408025bd000e3482360555d0023e080094d00e88c813206b3d0004e0806863005b5c804864d25c002408002e302709c800809953e500001c8048,
  0x80017b080030101f46902f808002dd080040f009e5901021b55bc0018080a4690071f4802c08009fd916c4c80960244d0000a157344007e21ca20019408000c7016c7882800859dd30001f880a40800e9b0f6850802e080244310419c803e023bb8002808541b1000258808a08002a109ffcc801a0801073007c4080280804e53000b10809e025aec000c4d396c0046080031d0279f0802c0802c7700a568800a080016101e0cc807e0804c99005fe880800800cb9002798802a080016f08001bb15331500420804fbb0027b0800401c968001e089e29f000024801e6b3b50000e082ba8100094480420801f99067fd0808208317170001148396903d8003a88c31f000b60801387002abc80160807b770008588042080008904ca3480e633986800161e729c00c01ef45c003816a5f4008414c47c004e01eea8000408000431ab380801a0817a8b00290c80243df5d4006c0805f5d0019348028080041b007674801a,
  0x805deb0007c4801e0809d5500eed880646b9460007a706c6403e80701ac00cc0315cc00c801f64c005a0801ee30cdb8080820808821013f44809008020ff00248480f0080c119006bdc80240801ad508bb84801a080029300dc008012768d6c0016080259f06315080121d7a8c00200982baf00001480720800c77003a78802808356570000d88018356e38000c737a300032086d6c10000dc80180800b11008d94806c0800b234dd9148006080128f00218885ac0e1500000a2451e4000e084656d0003b0801804a26001da080e6cb0003f481c23e5d180034080010d08001c100f3010074080f85900200880221d63c400121612b0001e3474240030023eec000808001cf03317c80220800de5002ac080060842a850002dc800c080410b00e754808a0804c07002a488014080058f007ba0805e08000a308000c1157bb50006378018002a080014b0ef4fc80322c1be0000a0801a7d001194807a,
  0x3040e0001a0800dc90090ec81540a314c002c128d3400120f062800101e3fd800727386e4001a08539450001d080e22555f4002c0800de70130fc81380800a85143e1c81c048f654007e166de800ba0832e490005dc8158080083f014404805e08000e5be2168802c02519000640802c810008b880a208031ed024384804e08001910c5f88804e0802531006aa48014059114016204072000c4838f3801c4249ad0002e0802777015bc4802c08009238d7e34804e080082728f2808084080613900092880161ea9bc006e0332500060080e4cd001a90820ac6ece400d008015f7035dcc801e022740005a080529d00b34c800e0808cab00bcb0814808006173398a081980800097104730800208002dd3c6a848028080010108001330151a50006a05ed0005a01a2bc002a080285101759880127dd6e4003208ae42b00004080c00801ebb0fdac0803004aa20001e,
  0x803775061560800e021094008208007bb049a4080423f0a44002c0813c87000a0c80060780e80112404a54009606433804fa18dfb400340389c4000662e2600012039cb4007e01ff8000a408654b300008880280859a7d0000a88156080110b017ebc80200373c40010067cd4001a12fc3800240d98a0001eaf32640012080279b008f008024086aed9000178800a590d2400ce08015410c1d1880220800d55007f5c802cbbf1240048565dec0040081da6d00024c8054080008b25afdc8132080701f018b7081461d009c00900f46c4003c597c04038e01c7100012886aac002609466000940dc2480036081e3530000cc80240800f6b003ccc801401c4fc00c026f00c011a1e97e800c6080013701ea3c80ee1576800054283488004204b9e4005a08004eb6dd8e08060,
  0x37e30000e0682ac002e082ab8008c0800185017e00809a80376c003841dbbc00300823cb9000254807008012fd0153548038084ea2d0003348036080193101a5c080286312f00086188adc000a0800581019cb0800e08083410147dc803c1d0d8c008208003ad023718801e01ac4c002a08001d3012d08806808539b100006880540266f0030008005b3b191d08414ada53801e671ae6c004e0801cc90a6f60802e0aa0c4006002ecd40012080296f000c60803208005ab05e6cc80660800133458d50800a080004f0800061363c9d005423c6f4007e080003b08004ff0dc0c9002a0803dcf0008dc80200801d53013c3c804023214c000c552c9c00300804c01000324800c1c9d6400120e12700084080011908001610fb839005c08011d7277330817405c7b8006a0784ec00864953980010590bc80012280f74000c0800067080043f03e545000894e8bc002e,
  0x3b6ac004405dea4002808001070104ac803c0804919000ffc801a08ab300088d328a0001e08023c506e9f4801e919158001a080077300f49c80280803e8700b2d4801e08013d9001428801208000e304005c8036059fe8004e0800653002cc4800ea4992000400800d4f1e8e20827008025f70453c0813246d97c012c090594032c4c598c014e0d473000c639aaf4007a0800ce31f60f0803c03b7980006081c8fd0001f4805a080127d004df8800a0800c8302a6848008a1cf8c002412185c00a60831e9b0001e0801e951fb400ea08003cb4db4108056080035b4f75548076120348002c1dec60000601f714009c08074b100021480060800265006e50843c93e1d80120084665d0003788006081156300018c834a0836d430001188036080015b00aedc802215f2b8002a0806f0d01836c80268fdc88000a91ee64003e08003b3013ad88004,
  0x291cc002008091c900152c80460541c800180a504800240800a13044430802008001a300ba70805a0860f9b00004480e808031c704571481dc080d973006c5c8130080100f03fd8c80a418db140004024b7c001408006a301418c805a0982580016080bc3300504c80080442c4002a0a42d410000088040080384704b82881260801645269b74801e087a93f000030800812fd4002521b7624003c588e740012021a00026e087f70f0000848074080576d006be480760811cc50004508036815c94001e0801c45002b388078080079f030918801208003b301307480029e38f0006608079f7000bd48010080866300558c80020805dfd003e608058082e8eb0000f080fe0800ae7002344829a34ef400360080e17f003a00800a20c82c004a081af9b0000b880961052cc002808001a308002830201b500180802b4f0b4f6c804e08050fb0020d0804a143a640018080348104f3548046080003d208bc08006,
  0x11061c002a11bf200020733be00082081d0930018b48042283de8000232344400a272f19000640804801000888804808025e1006ca882180819b35000b68823ebe3b0c0006344f4000200800463003e0080248b0b8800900805bb1005048801e08000c10800347014bb5005808022ed0527c480200c21bc00dc14b7f401d60800191010178803aad343c00661d4a6800120815f9700092480120811ba9001f8080ec08011e7001a9880300802197020c68802a4f951c00240800a3101e4c4802208009a30535f880aa0800ad9874ba4824408003ad01f8cc8008078d64000a8a9108005c0801999007430801e0807d9f0033c4801e035788004c1bada0004e18de9c004805a12c00480800557050304800c08325030000e4814608773450001408030080650b00272080f408305fb00013881e60800b5d0197dc833e0803565003fd0804208001e70166dc800613d8a00076,
  0x2dfc24000e0800b890378c8802e080065501a97c80141c22ec002e080002908000b309f5890044080546d017cc0801e08768470000c4804c09d344001209bedcb00001880560802659000cec80a2081d6f90000c8803c08004fd1460e0809408009ad0194b88042049f8c00960804b850094c8820c08007372bff10801605042400080800595c0011c81ce08217ed0002088246082a6d30000f481c0029d9c00480818b650005948042080115900ded88020080268307fe68801c0800e71030900804a04c7e4006408010e70011f4813e080183707af58801e08148d3000a14802607c4e00054080015b08001cf02c9c900f008018d1039a2880240800fd94adeb08046082461d00048c803e0800f1701db28812a32892c00ba0800257011700803c0e03b8013e02bc7401fa08120d700063881cc07b18000e60e7fac001e023378009c080059f046e40804e08028bb012c048082251d60006c0800d81005f28802608119ad0012f48064,
  0x800e570032f4801e0dc3c800060802d9d017bbc801e080008b047700806008001c90792c08048081a5ed0003308014a0443800460800f2504d76c800c8a5454008c0bb9fc010020dce4049e08077e90156f08212061e64003a0aa2f800a80490680024a591200006081656500092480142a0184007608af3b70000c0802a050fdc0002080047f0a67c88006143a7c002a08b8517000028807c081302700021080a808000650d86c080620801d4100d4e48048029764005a106ee8002408081c700083080100801d890008d0800808004cdd71440800608076c30002b4805e03bd4800b052f3e8006663428c00820802221004a888014ace9a0089a091d33b00001c804225ac48000a373b840078080189d00935480060968853000018801a0e117c006408008db04338c805a080005908000e934843900140800acf156d0080280800fa1020df0800e0aba940028,
  0x59f1f0000214f89c00160478800042409d0400260d5730001608000c5197634800e08002090396888036083c69b00019c8078081d2ff00038c800c404b2400280806d2700bf04801208007b5d07880800638e58400863024580024037d60002e7f9644008c08002871b9a548028080001332913c80260eb330001e76748c0010058fa4004208016750735f0800808087cb00a6a08042170aa4000a2b744800140800a6104ba60803025ac00016801cb50058e0800e5900349c806c149d5c029a081c4410002988028219df80042088bc850000e4801a0800329057d008016aa8f74000608003c706a6c8800e041e1c00100f41340006080f23b0010808042029bbc009e080933b005ec080720b6f24007005b1640036c7cc50000208001071bb0fc80300edd5400d20800b47112be88022080020b0085748060,
  0x8015410033cc80804f81e400ae0296c0001ec2f654006408d72c003c0801271001224806608004e102ec38801e080004f080038b066ded0008081171d00325c8012424f2800402d50e800ce03df7c000c083111b00095c804c4e0ce4000e08cb71d000020801c2261b8008c080047f0084d080dc46408800c2112a2c07060809f43000588801e0735cc00120a93f80032080455300c38c804e08105730001e8805a080021d0244c48048080a3e50006a48022080045d11a7e0803608000a306ad1c804a08034130397a0803408002ab1d5cc8802c0802a8b05ce6080a008001fd1910a0801e0d97dc00380a435c000a0800269029b20801a080030513faec800a08000a70ea3a8800201a1ac009c4d4a0c011a08002f51b6c2880720815d370000bc807608035a10246d880060800d0100fa44804808004eb18810c813e080153701164082f008001b138e82081de0809bb70002c482b2080788b0002408048,
  0x1cb7401800800281007394806c02a75400060800cb3061840807008007f734026080260801307000d248048817144000a080468100069081680801c2700672080e40801de10142388036083a13b00009c80081be3ec001c59a1bc0024087bd9900005480183e3b140020080009d08000df03963500640801e4d001e3c808010424c004c05b04400542a735c02400293f400c24fb0200034080007f027588820054830800b44e7f7001fe01beec001e1d24d8009608065c500038c80280800b8da8641480020816cc7000b08800a0801093004dac803804301c00162f0dd8005011402800be71a1bc004e08008dd002490812008001cd46185080200800443cdbb30801c7c5bb8000208001f310390c801e02c3f8012a082189900008485700800175080021d03483d01f2081f4ed000720804a08003ad003e3c802a01b2a800060817e57000244801608017e9029ac08012,
  0x476b80026080010708004a901c24d007609eca000321ae7e4005a0800cfb0204b881f21a7f1c0018081705300106480820814563000150815e030e2405700800233011b04800a230d0000500811603000160801008009f702f940803054cd2000060800dab178164804e0395e80078038118000c081abe500099080ae0a575c00240819cc900009c803c081361300018c8024080063d48fabc802c0802047039e8c8012135af0001603f36c001e08001bb080024b00f5e9001e0800cc700303c80380ddedc0018080337f042524800a0b6b08001806d3c8000c02139000b4080023368e728801e080040f00641480360801ce100ab6080145e266800300800fd10014f8800a0800167125004806c287e2c002a08005db0460088012080079d00e394805a080012504a100801408099170003e88124080060d00c150807a08014bd154cc480b8080de3d00063c80ec01f24400be080116900ed4883da,
  0x2dd78c003c080019900c8b4800a034d28003208169e1000cbc803008575c00880800a61032f34800839b6b40006455e88008408011a1036650800405f598001a08002f502478480dc08002870a6c5c80500800151720c2c804e080003b0f3da0800604c5c40042080210d00073080280801d391188c0800e0800dd5007c948030176f3c002e080010d1cf60880f608007eb001d7c806008043e705319c80089507640022096c78000208ac86d00004c802408ab18b000064806608006a30030d08012080134500427c8112080142100964880440b8900000c0801f850070e8801801bb18028e080110b21e95c80940d99a401b28dab1003120800c11346da480529501180024080399500120080180800059080031305bf5100ba1cf65c00968fc3d0001e094254005cd6cedc00180800d55005d7c80280802d1d05e134803003ef4c00780804e3d001b8480262315e00004,
  0x8010a30851f8801c08003a1083be080200800f590832a08010407040021e08044530006348016066978000e0801877001744801615f270000c0800dd50a7c58801208034e10130ec80440c3acc0054080046910874c813c0ba384008608014d50261a080523c29c4009c02fdb40242034b400154081dce10005e8828a0806845003d9c800c08074a7000dfc801e08007610028f080360348f4004627994800420800851007134800c08009712964fc8002bdc278003007e3e8000a56db340080330d9c00340800d4f04d55c8084c9033c004e50230804fea193ac000c13301400d40caf0c0024080131901b6d4803c08005ab05b2d48036083afc10005b0801c08000a70cc228803e428534002e01c7a000140801855001658806602098c003401b7d40060080188500fb048020081a4c7001934813c080074f2ad95c8234080033708004490051850008,
  0x6059b800620800287065b1c802a0806ccb010be08016080156b15cb1c80262c64e8002a0833aeb00007c806a08006a3021c0080366f6a8c000808d579300002c8010a717d4005a08cabf1000030800261e3ec02560800cc700660081400801ad505d68080420802f270004cc80040800295009d2c802c78b34400160e2cb00012080062f14cc7c80d808003fb005e14802408018fd0200dc805a9127e00090080009d08000e90b8c8100320a83bc005e08002f50181e080420804b1f002e14800249b26800a808006ad00f728801e8b6a0c01000800071031fbc810a2fece8006c1e6aa0007008005d116c38081c40803275038cc8818642a8bc02bc475944002008540910000ac8022805d700098080092b02cec0802219e62400a40800283080062b00e175000608017f5007ec880220802eb10005348048104ba4000e1ec388006008032150909e8805879708800060833c3d0000cc8032,
  0x800907004e54806601c15806de28ae5c0048254fdc004e99549000020800a4933f22c801e08043690011f0801809a5a890000208016080683b00038480bc328fe4002a075e68001808039a104d6a880400801f0d001ed880182d538800020c606f100000480060802b13023b18800c08004a3105460800c2349b80004080396b01ea80802c081f205000b48803c0b4850001e0f6d84001206b030000c9b65a8003a44a1ec000e080569b004af8800a3d33d4001ac73b2000962000005a78ce4801208005111855d080185fa4a0000670447c009a08004090038a080604d05e00018081b09d00057080083797e0003c0810c3d000208805a08006cd0040c481622ed3f0011808012af00b28080260800989002be480100801021000f84802c4937ec0028080079d009f5480c81c7eac032a0c51b803a0080023b00f7f8802608070cf00cdf48022,
  0x991aa0054e080dd3500085c811a0806ca10015708010080122b031e9081f44dd96800d208019a9002c54800408185f500015c800c0864e4004202ea40006608017c900bf4c80020a4d500018027d400052093d89900003c800208002333602a8803cd62e60002a08043b50049b4801008030ef023d0c803e08036230038b080162a092400180800287010ac4805008491d700007c8016081f0a300061880140597e000ae080058f008fa4815a08012bf01d97086921dda24010e01b410004c0872280020080006108003f10246f9000409077350000308042b479a4002009a5dc004808aed6900002c80063fde50005a117d1c001c77f12400a2044520005408c9215000018802406a77000685a8f60001c4de368003e080015b00f3ec804c20b944002c02887400a819e454007e08002dd09aa90802230ec7c003e08176b90001f08076,
  0x57680018c092100f000028800c081e4d90000b080300800c7354f290801c02056800541b6030000201fde400060800e09014000801c08007730030a8804808001b70d76b8802008479db0000e8804295743400de08bf14f0000288034080564b013c508056094a8ff00002c8052080013d726f00805a0800fb300486c804e57bcd002be0800517c2741480960912a8002a08023f30048b4825808002652cf8a482280823f5d00006c80240800329005514801e08002bd3787508020c904900066224a44004e1dac880066d78c54006a0804b49000438800e1fe1dc0024036c7c005e0801f5117b2d8801a080026b00a154801201a57000340838a43000348801805cb680014080022d1535f08024080046900921880760800959091a7c80185d8fdc003208009851d0bb880240801f390c6e60800c069938005808008c30154088056080a3d50007cc8042080061f052198800c080044f0041908118,
  0x170814002008004a902c9548006080177b000a78803c0800a7f094570800a6394440002a97a580064d835700164080e1590054b8819215953c00644b0dd4006808015c500945480c408080650006cc811c080c34f0007fc8508421dac003846b814000a080017f021d388002081066d00229c800c080a7c90019f4804c89b9740038019fc400040800fad023274802a0801a870441d8802606bd5c001e23e6d0006408005cf00b41880b60801faf038aa4800a9c493800120884db1000024806807ff340384106654008803f90c005a08017f3004668803e4ba294005808002e70093fc8036080ea4d000db0804805dae0001a18a3e400a210cb6800464642ec01a09f4f3c0304361dac008a551580000209597b5000014800a080030500868880140801b910213408052201dec005608002770fb330806a1296cc024e,
  0x1311f0000626969400c80817591002264801808109930000ec8052aa904002940805e13000e5881e81d7728000c63fef00076870f6c003ec48b380018080009508000d301b069005475803000660800ed102455c803a352a1000981ace00009c776cf80082085ddb50000b4802a045870001a080378d01345481da0b618c700000880d00edcd8001e080159b0021fc80865290a0001c0698280102a65234002a078e70001e080025f03fd74800608029a1001128807a1458d4001c080289700e37c82640800119015fcc805c08014e7065174807e08005d5165820800408004cf0036a881b808000a317b43881b408024c502e14080140801b7300ca188016080044902b23c803208004eb4bc418805202469c0026032528003c0957e001380804b85010370816e08099c70002ec800a100002b88e6c0811a08002f902466c800c3cec4c00dec347880012,
  0x1e5b140036080a5d90003f0804808000c50e1b408018093db0003c080276d0378d880080807151000548806c080543b00037080ea082332d00013c801c55191c00440800b112c0344803a203928001e4dbe9c004257b988001a08005a7004ed480300827b110009dc8054087075d00019480ca080009d10c158806232e49c00480800a996336dc803a8a76b0013208007cd006654809209171800f608000c7396a0c821c0800c5f058ad4803609e850f000008807e7018cc01301321ec006c0808ad100143480a208038ff018fc08134081e8ff000bf8801e5f6e0c00300842df90002e48064648bc400660800283080036d014b090048073b780014b83750006a0800047486b4c8036dbb61000320816cc100014c81c608014330192c081b0ab5d60001eb1f954000e080006517cae8809c080024b9e5bb08040080135d072990816208074e7000aec802c0cc5d4000628ea58007c,
  0x23d0000146970480006081d951000884802a080404302e9d880a8081f23d0000c88064080026b01a5e08036080050900933c808c02f194006a081d3770019c880843b2b00002602d53c085e080df73006328801c01dc4000200809bb70006808082144e940024080787900024c8002080c5000120800511002d04801608000b521fde0804408010e7080ba88006080303b01447c8006080042d3a0340803c08044a1002cd8806608001e70077bc808e3f1aa000264b5d740064080042734f344803070b00c00020800df301005880300800c0727eea880220800175d69104801202c2200050080010107ba008058cee5f000146a02980034b799c0024208722830000dc801208c6f805d408013930204908002a984b4000a065e98007e1c641c00360804db300405080201635100036226cdc00240872d1b00007c802e5407e0005a0c8a3c0018,
  0x8005b302c86c80b821bfdc00a4080992900040481120800abd006e70818e0466cc05ee0800acf024d78800a0804357023e5c806605ea88004804240800de2f660400440803c65030b14802e080006d0800071024079001e01b1ec00140858bd900029c8024b936e40042512f98000a0f99fc001432f7bc000a08019b10037c880a808358510000a8803c0800665002e20800c078e88000812eb1800060e813c009c0208b4001c0c51240054080895100027c80260801c4512bc1880900802fa500e5a8804208007370586c4800c04789400280861db70001d4804e08002650230a080c0080001f19dee0872227fb8400700802b31027d44805408001a3010c448008084d69f00032c80a6080222b003be88056082c23f0000c48006038cc0002a080744100356c803405f54400120c1e60004e080228508639480960804c2d000ca88018038f2800080800151016f4880ac,
  0x8070cf009678804e0801169004494801858afdc00020809b9f00032880780cbf78002e0801a0500f56480080413b4000609e800002427e31800400411a801022b296c00600800083080008973209d00ba1c0b00000e08007790b11f480600801a1700da44804008005f3008a3c804804c98c000c0a8983100000c80bc482614004044aa140008082b3eb000c34806a08005291f48e080fe0803a6701244c80e4080018d06d40c805e08001cf04e1e081500810f79000f0081b6635a6c02fa08005ad12d860833813a1100030089b8c90000d0803a080010167ca64800e0734c0000608000ad08003350c9cad001601a3b800080866d3d000028802a0800bcf08051c801008000e501fcec8002baec8000165da02c00020d2c1000462e2e4c00120801bef000f60800c019f68002c060790008e0800b57022bb4800ecf0568008a0800a7519c604802808746570000fc8044,
  0x8046a90011988196083f3a100003c800206b8d8000c08035bf031db080280800577011f40803601f854002001b404009608008db009178800a776c94002008001fd013a3c80e208012b9005c10803249a51c002e08003b3005010801a11fd8c00660857900364080568901858880d46e4f200186080b27b00028c815a025b600036080e00500027c800208004a9518b30802208153d100036c803e08003fb06f770803a141bc400060b91300024053fe8000c2675d00080080062b168190809a0221c4002c0803fe9004c3c801008007cd0020dc801e40ccf8001a080652f01cd54801c1459bc001a1c3ad80018066d1800ba01b52c01a80f6ccc005008007b58543ec800c0804d4100049c80228efde8005616006c01f2751be80520080c09100016880660be7f400660800e1d0031508056af2cec00121242e00034,
  0x8094c30010e080a87db2300162080745d002c0480ec067924006609108610000288022081005100011480380816e9b00058c80b20a82d000900391b00104083e5ed000088813e37a12c000a964e4800e05e23b80130026a1802180b1aeb7000008804608005270099cc801eba7140000e2335cc001608001d3065b0880260800fd903c4648040049d340008029234002a534928008a1b3adc00162c7378004808055ed02fd18807408008f900d1b0801c0302b8003c080010d0124e081a00939559000020801e0801c9900590c806a085af7f0000f0802a080009d08accc80c81343ec01060808a35002d6080540800c07003258805cb372c0005208390890004bc82ba08003ad0132b8803401ca4000d40810349000ab8804608000b527942c80060800b65a46a008054212508001808087170060a8806e081ba4b0000c4805408006b90b1cf4801e09fd280048,
  0x80004308003cb089ef90002080005908001912b9ae5006408001610183e480020348f8007ec2f56c00040801b410026f48020080364f002fcc818c360ca4004e32d1d0002e0aabbc007e1009c8004e261f8402e808676030000848066080623b000ea0801801ec9000f604d6c404aa0809887000330800e03205c002403cc8c000c080023b01408c805208001af011cd08044116ae800821c52dc006e080009d016e6880180543c8004e07c3b400a6080038f1a27d080480803899000780800c02bc0800260841f5700017c802a08002f51f39b8800c080808f0001d0804e08003df0062bc806c080082102c54c800a0ab798003e08298030000bc80a21d9c0802400802e9d00093883ca01b59400020800859046ed080480fb9c00018166850001608001f3081aec801e08072950191b8802a0807e79009924801a0805a4d0046608070080130d22e0c080800c05c00070,
  0x801183008d18805a0804e9502e11c800c04463400420f1de80038081034f0017688126c66b2c005e0800ed1156780815623d7bc03fc0800e5d0092ac800e08002f5005cc0800c08022b709f178811a08005e78979ec801e2c9ff8000c08019ed001420800408041330017288002080226301a5f48018129ff4005408056150007f4816807dedc004c3c597c01e8317a940028080e37500492c800219b2900012d5b79400160e9760001808006fb18ac50802002acb00082080c28f00021c8014b4439400340fc894003209ee1800dc5037c001a6088d4b500005c833a02d780011009322001840800b516da088801249cf5c000c0800bfb04ff74826c0801541192e5480300803941012484801e0829c4700018880420800f4f00425c80047641cc001e180000b5c67608024089f3fb000048800e531d04002a0800427010a18803c0808d910043d0801c,
  0x72ecc001619fba8000808d86290000588058080000b1878d880660802851000984808c1524dc016e07f178016e0807ed3000afc800a08007db00b1d880060800d8b0263048020080099b001b6480f6080c9050024b080240c3958004c0812a510000f080860805da9008d8c81f0161ebc005008001851199b4801cd3bd44003e0b29300034080340f01bf78817a080038b941ed4813e08446d50002e881da303f3c000808004556d24dc8040044b44001e07b168034808005db02476880145a82600036067654001808023bf004edc80120800577005d208036080038f01621c80120800223078b3080700800e2f08829080120d70f400e601c3c00150a8db2001360385bc006e0813d47000da8807c041220008a08000e306a5cc801e080001108003712b24b100020f860c000c042f8c000604715800de1585cc00764a0c40002c09bac130000088010,
  0x804045005d88803008001990a19c8815c0800e6b07f0a0800605c18c007e161728000a87c68400aa0803fad011b708070080016706d110829a08080ff001bcc803610deb0005a08004c146bc9c800c0804031019c7480602e24bc006608001bb13c6c883620800ddb097a0c805e16fbd800081c62b8000c06a210004e18a90c005811610c00a4bda5f4001602d750001e080345500147c809e059c9800102b981800201d15c8005208049b50023c4801a08008e90d8e8080464789bc0024153054005a0d2fd800540801b6b000db0803208055f3005aec80ba08003d70427a8821a082569f0000e482b258f5600008080055107bbb080120bcff89000004800cbdee9400189cada4006a124350006e0571ac00b80ca2e40146080010d06ba08803a08032ad00c74482f40800de57cabd4801a080063d0079b8800408004cd01f560809e,
  0x8003ad008954801608013c3225240803008007c908f22080380af330004e01a69c003a0e60a00008094150007c0800f5930a8a880b016fe880420080684d002978819e086174009c080051b107654828808c06c004e2492f800400806a69000be880243abab0000ccf8cb800780802c690094c8802408000130800565248b81001e08010c9008754800c06f414001837d49c00120800b29007ea8801e41718c00120643980036080f87700642c80420803d7505bab88014080036d0051e080ea089811f00002c803a220e180008264328005a0413d4007215f53002260801a3f00519c80c60807aa5002868805a08045e300a5fc80321b5d80004e19b0f4001202234001ea081097500026481d60800dab0130408046032364001a0805a29007e8080e210e0b4005c080cfc006a038a300054611f8800980af0880030,
  0x42090003c83a1f8018808002e700f3c8800a0f4644006602725800540800709ce778080a2080a3af000294800e439f60009003010001c208011d7007c1c8400081cec70003e481922a80e800ec08018df012980801c0803865006ee8801a08008f90383a4809a62e4a0003608015f7004134802663f80800040801ad5031c208012430f2c0038080273700866c80480801b6b0125fc809402028c0002622eb00004178de80008080a8d70005d8803c08001cd3eaa40806c0800dfd0098a880dc080007105d3908102080002b2f92a4803208009551e30588088080004703c7c8806c0814e0002008d704500002085142e6d580038019c580022295164004e03d3c8005a1e8a6c00c808007510845ec801203ee40001208002cf01790c8064162f6c0038400184004059ccc400ae08001c929c8f880a2082406500039c801e608ec8000e,
  0x273ddc00ea6aa5c002f2080c979000aec800208000670c0d78806c080041b00b200804001b480006e080413f01f4448016080c4c90003d880bc06b90000ba06fdac0096080619d0003a0801608e166100003c8072082153f00009080300807b1d000390801e0bcb44003208003e5d5a8b0801209e6755000014800c02c104003a080147527f7e08084080031d008388801e0e9064006e946280001c019fc800020801da50019cc802e09ecf77000018809c0fa350002491e76800cc2caf30009608005d5002d54808608007f706422881c20b7d1af0000048522a196300010081f27100009080060815aab001524801408e1ddb00004c812a080041b03d278800c083cb6b0002108060080116f278fd0803c03a098001408005ad0ab3b080587be10000860800c5f03fc2c801c9edc84002a0bbab8000c08ad46d000030801a080049300ae74800a0808821000258802c2707100010,
  0x46c6a4000208003c700e990802201eda4003c101a8400a4950c840094115b0c03320802cff0005e080240800edb0d87888012b525a400660887fe3000038804c080a7fb001590800c527fe8002a0800aab002ab4801808038ff02fc34805a081d0f3001080807890a2f0028a08001b70800233077be500421430f80204080cdf1000230814208020e30054548060b2dd5400060800985005760800e12562c00162cdeb8000c081f5e300024080c84ff39000060726ac001641962800660b6eec001a0859b8004003e538003c0801e1709648080c06cba0000da03a12c0160cbf1b4000ec5c2d000ae081c3610004348058080ba7f000a14802015f38c002a08013930044f084720800ce300152480260800061060d60805804adf000740c9128001008020b115aba8802a0802c350066fc800c08521470002f480180817e5b000204805c,
  0x805d19000af8809e0853c9900006480520829c2700019881200800de70014288030080090700ebf8810a10462401c6623da8024008000ad8f020880683a6ce800180803277015d58801203988c001e084968007808026ef00b2488018cdb0280040080016f00d6c8801a02c11c014a09d7bd700001082bc022ed80042084582300003c80500c28e40012080158f166630805e094fbf300000c802a0800cf7305a00803c4979b800240800a9f1a25c080480800c9500129080440db80800343e58c0001208001e72f7b64801204bdf8000c080042d5c7f6081d02264c0015a021534028a080004908000c7aaa209006c08088ed000560806008010f11bd52080a808293ef0000708028080060700cb40804e089454018e33af58002e09c507300000c80ea01f398005a0802ee7000d8c802a0800029076110801402bb8800660808eab00055c801e04e4a000b408003a10046a88082,
  0x4f55c4003e08017b9007718817808009eb0024a88128179258020e081f5b50000b4808c043684000408327bb00033c804e1b18f0005008001a32f0870807008373db0003f0801408014bd03456880180834b8001001b6a8005408005bf0500d080500801a2d002290811808046a90007e0832403484801640801acf13ce70800c0800821061cd8804e0ef5dc000608025b102f2d0806c07ecc800ee08019cf024144803065a8f4000e1422e000ca080353b00f2f48056028460000408001010485b881280801091006ab8809a095bec0006288b88002a041ea40030080c4cf00021c814a08178d5001e008116080017f01254481904019f4014a125e2001e201c00c0012080044f007ce8803608001b70134e4803c080d6af00098c806608015830f4a78805801f578015e0800305684adc80120800607023c08803a02e08c0018310df400a208011a10145b0806c,
  0xf9bd4006408013f30030e4809212fb60003461ed08014015d318055011ed5800f60800b030040bc800e06c910001e4bbe0c000c08012310282c480120800ab515eab88006533f2400ac0800c4100a884801808003f100aa1c80060804ed100a4888002c1548400301c68bc00400800af3005454806e0802cad052a788006080137b0052e4801609900000080806475004d3080040b7af800c81f436800103f7fc804d034a15800161ab734001e196170000808069c50003a0804e081219300094c808a0813bdf000790804c25b468002c0800e57002180804c0800d8d01f278802c9cc530023a0811b1300014c80a20802627002a58805207c32c003808002878cca34802869cbc4003658d8080030128a180048054918002603328400640b9dfc002a15a650004808004630dcda08030cd3a40004e,
  0x8006a10028cc80040802dd3000954804e0800e9b00e808803603506400086e3c2400300800f474e2c44801608004cd383400807801cdd0000c2a40c80014080069d017e7080780f62e0001c08062d7009558805c0850ddf00013080240801c8b000de8802213bda4002c0800167080023b06b8fd012c47432c003608219230008088066334bac001802daac005a44fab800f00800d2b0027e880aebf25dc017a0815bff0000c885340856e01000100801008008a503996080200804d3301bb2080547704b800402d40f80054080417b009b108048cb4b4000308137e000300809c0100438080a227741c002408110bd0000fc80480800053080006122d01d0044072904002a16a3c80004c5568000180800683035130802c0864f6f000068802a2ef2f400422beb20008e08000890337ec801a07bcd00016041244002008005ab0075148076080052f0052f88176,
  0x41d7a001260801ae301abac82080807a9f002fc48062080023959ad40804e01f414008208019971348e0802a0807897009b1c801e080009508000d3029a3100329166b4000a080059f09f078801e0800a99001fbc800804fa24003a080074f021eb8816401feb000be080263f00492c81b208000b3019c9081c2041e3c00486016ac02ec080a2bb0007ec803808259d9000094805e87a3c8007401efd000820836c5f000054805487339c0018197a3c003c08002f904fa1c803e9d0ea0006c0807195002e4880b40444e0002e08000ef0800623027fe5002c08201ad0015d4805882ca1c003008005099b08448020026b4c00220812547003df88056022d44003a080065318fa08800e0809f89009d4c812a10beb8003608490e700009c803801c82c002808006a3060054802608005db003ef0801008006cd08c0708678080001f08007b50783c100f0588360001409d378008e080483d00453c8038,
  0x800a1f0025688036305184052208010b1006588802a0816769000504803208002690323e0802208041f900222c800e184300001608a342f0000248054cef12400325562680028178488002a08a3db90000b480269511a800060805bc9000464808a09f96800240a6c3000481064e000301dba80001e08004bd02482c801e0808ac1002818803c4d0ff00006080030102d2cc80100e5fec001420d24400400814dcd00024c801408005db04e0a480ba081aa110000a080ae03b49401365116f80032b19c740090043144001e08046090074a88034080980b00b13080c838f0e0007008005ab0405c082720801bf70b33b48126080c7bb0005b082040343880028253c9800180801de1002a48806c19bf90005c212218003a2644a400da08105d900065080225bbc84002423e1c400240800617004dc480a808004a30944ac8026,
  0x8002c5348120803810ae30000a71385c0020080535d00436c80be0801c9900a6e0806e019ec400b8148914012625741802462000940078023064000e035f50004e8d8854000c08087dd012b14805a080179f18c2188018080013d026a6880662e679c0016081bad3001e608020bfb360001223665c0030080032b18e534805a08026ad0059d880360804325003524804e1db16000240800053043df880462300040014074ef400c0081eaf3000514805a080017b01667081da0808d850009dc818c01d27c001208003130505c0801008002bd00e5e0801408b9b51000068802e3c819c009801bcd400060216e0003c3758780034080716900e88080120813bd10001bc807e080089f00b6a0800e4322840072080207d0007a080d20800dc90017e480241b9584009a0363c0003e0801bd101c87480760803b9b001b7883de0361ec002a,
  0x8058a30036408004080078b172188814c08001910ba1a0805a0805c29002a0480ba0803b5900a07880ca084fb250002dc80ce06081800e2090ddb900005480140ae7fc000404d0f4004a08230990001c080300334a00016062364002a0804eb30007e0802c034a7800ac29abd0000e0841b0100025481a208030710758708014b837f800a01f8048000c08030d70264f0807e0211ec01c40bcfec044a33ccc8000abdf9fc007a1c3670007808001c1021bc080b20809b8d00d2b480de1ea0200014080259f039728800a08013570048548012080046903174080260811f63003d3c802e0800a3d00c34881260800d81002fdc8032080aeb90003688048092d60700002880960df46c00342f985c00020840cf30001c080282a471000125d5f04006c080016f0757748014080b23f00024480763e9a600050080015100bfc0807808001af08003590472d1025c0802209009618821c,
  0x1d73000aa08089450002fc80d2082e2190009e883ea26eff4004c0500dc004e080004903b190803843bec0000a16ffa400780801bef05130c80360f9e1000020800d1f8ad70c802a0800e7d1d4cb8808808008cb01fc68803e64c10c002808003053fbc0480180800f5b0090cc805601c340008408055b1000c88801604694400860802bcd0162808138080163901a9f08094986cb8003e080010f33df9c8172080396b000d98804408006652aa10080ac2631a8035604dbdc0010080049d3a73ac804a080597b00032880b2080025948120c80c86fd924002a1df500005eaccdf4004abd52d0000a186abc001a08046f9021f8880400809c23005e0880980d88f800420835077000104802208000c1014a90801e08024cb00318c801203baf000082294800016080c1490002ac8132082d11f00009082de197734004203a5b0003c10df98003c,
  0x38b1dc002005102c055c0805b2500075c8030d55cdc001801d7fc009e204488007028dbc8002408000290b0b8080e40800407117708800c08113ad0001e08014080132702942880340806e9300bbb080260804e910009ec803003a79c000437f134003e08000ef0108a080300800e355f2880815a080007f01d97c80140800685010b648024080226300158c801c080927d004e6c801227420000140802bbd001478800a770ed40098b50e7400a008006df00d1dc83e6080629500494882c842a128025408002a1b24dd0800a08009d91c0cec801e0801ead17cd00801a08100c100028c8040080754d001584800e0a48c8f00001080160801241086d9c80140263d400220800611149d18800c08001fd037c808014021bd8000c080356f006d4080160c2ebc009e080025900614880827541c40044a7a7c40072240128005a2bb2bc006a080b8c7000960830e0bc8753000004800a,
  0x80004f0800593056f810076210354000c18d4c4001e0e6c4000561f16140042c50fb000ba082e8af00024482fa0803ee100d568805a0800779006cf480960801319101a38802e17e704000c1110fc005a08006cd0742208014035e5800580801e490e944880b408000ad26766081a008a718b0000208046094183b00000c805a4eac20006c5256a8003c08017c9014b508050448e70002808128bf0004e0805008085db002f0080ac0800e5d05fb9880380800b9b1e48f880780800b2300b60880340614a0000c760c980030026928004294674c003e05ebc8004608018b9000b04808408016c30044c480a8080058f1a960480200acebc0046055e78001e080006b08001a344061d0008080dc93000b5480ca0805b3d005bc88272ba797c000c05b25c0028080067931ecb48032091270b0000288072168e2c003c085f33b0001e480b8149acc0056d079500022,
  0x8001990822848042019b90000e0804cf300df54801209069250000108046080ee67001e0c8002080010103f560802808003c701d310804e0229a4002408006530070ec807208010931997588134080009701d420823e02f1b4004a089a0870000d0801e9643dc002e1427e80012da142c00ba080568f02aae080060800595025be480543591e40050080824f011c3c8004a791fc005a08016f9001530806e153ee4008a0800b4700316080a008220210001e08120032ca001460804b650070ac80361845280042080cb3b0067dc8010aaf8d400320c6520004e0801ac90da554865a080008908000b501ccd1000a080007fba56f48074080010d08003a10191cd00402f5974001808021f5006e048014080ff7f0049dc80280800089080029503fd8d003c03108c002a0320a000500b4140010e8460340118080006702a8dc803e0801bef00dbc8800a0800e4b20fff4802420c364000623c5b00008,
  0x4e7f50005a0800e59048fe480620b6798002208170bd000bdc805c08008bf7a1454809a0800aed02e878802012d1f8003c157390003a08004451761e4802004abb40034025a4c0254070834005eb1e0700102083a03f00012c814a086fdcd000168835a080214f0017f48056080fda90019a8801808023e30009e8801008908b90000a8801a080181d01014480cc1ce5b40012261fe8001608ecd400603d6ecc003608030910007e080142b3e98002206ff2400560800089025b8880d8a2abe8000a080bfcf00012c801801e1bc001434499c00542da91c001808005bf0487b4801208242b9000410809a080119b00519c809c01971c01041a638c037e08010af083c00802e1fc32c0036080022d00d008804408018eb00493080780811bdf0004c0809408032750016f88090027828020cd23220001608047cb00099c809808007b50229cc80e8,
  0xf39540026153ce000120800b8901ab3c80ca08000c508003ad04477900120800a6f0f68f4804a023470004608a6505000024805a076cb00030080004f046b9080f00805b4900249080b608019db029bac816608004450044e8833e0de814010c374b2c003e0821c2b0005c880480803ebf044e48806020f4c8004c080033d008b8080080b9030005802364000080802d61002cf08100050f7001f808000d3080023b08cc41004a50b394001608001b700f6008044bbf388000a080051504cf5c80bc08010255b831c804e33803000064130bc001e05e138007e658754000c080872f00ccd4807e0477f8007c0801f85002400804233b34c01580800fe90056bc81d208485b10002e8800608002a10a4814807e08000ad4bb220821c080c06d000168822a080090700448c800408113cf001a4c803608006ad00372080262423cc004e08062dd005f1880a66db20400a408000b50e24ec80ca,
  0x80944b000854804c08000c5d0fd04805c0c090f9000004800c080033d00fe0c805443eb240040080be750001ec81dc08052430005bc809a0800cb9001410800202b27400a813b7cc0010040c8c002c085240300014c801c08003fd2c04fc80440831e1f0000c48124080e90300021c804823889c0164b0b8a4000a0801597006570805c0804291000a28805e082c61d0002c481dca87b04001608021af10d838808c02258000c4080024b00f228808c08001cf00b6e0838a08008e90be5bc807e56c930001c09c70800068669f4001e2bbc30006c02f0b8003c61fb0000320800cf103dd5c806496f8dc00660803d2d020d1880c2080115f00394c8072080227f0c5de0801c080042500d90880300caf38005a080010107c104800c0800199430a94800e080082903ef2080100800083087f00814c080652f0006e8804cc2a5700038cb53600028037110000e081e143000f7c8004,
  0x80094d6e5b3c807e3de5280030a32c18007a02d58c001802e95400604131c400fc03b354009c080321d08141c814a092727d00001080dcb33688003c08024670006c08006081b16700015c8030100003565ae1c8078c5feec003c021eac002a0803dc9004938802403e49000c8179e4001f8080025101f25080460804ecd004c7483923d7320004c08004b10058f8804eb8af940048019f5c00180808ff900479480320425d8002a06c28c005a0800607094ac0803a0805713000324801a080848b001088802e080031318270c80b6076df0001c181668003c080bc33008520802c027458002801ebe80030080020b08004cd017479003c080ba2b000360803e08011390c69a48150080534500044c80be05a528004494eb80004808001150800565026e310166a8a11c002061f01c007c08001f701152c814ac95f88013e08023350b56148098,
  0xa1799c02ea8f05a800ea08030cb00198484ba38055000f2a69acc0004954c0c000c0844a400685a7b74000a0a078800149434c000040805ced01951880560814e750018a4801008000c5015504804e272250003602fc6400020800071080023303cc21005810d49000500805da90209f0803c0800175025c78800c080026b039280839c0802be70008d880ac2a23d0000e0800aab00192480120800b15001f30802e08004b1037ecc80360d71a800381233e8001eb582fc00a00804c1b000abc80960800d2165e830803c09968bb000018801a0847fe700004480420800029080002f93bde1004808043390003d0807e0809d2d00287c81d829796c003e17d7a800d08100d8012e39476c00160800af105f1c0804e0800709007ac4801e3dc84800f00804c57000af883800802351000b4881f608073df00d6ec800e14cf00001e08017bf003bb4802408c37570000148004,
  0x803f67004360801e84be2400240800a81b208448010081eb2f000d2c8030080863900045c800808002e702c524800406cf2401320b6ee0004a08003ad00acac800a023658000e02f0d40036080e101000950806a08011d104ca64805c08000ad06eb54802808014451bd44c80080801c09083ee4800c080015b0755bc801e080e1cb004ab0805218f5f40008080c2e3000154801e080008908004cf04f4c101a8080092385cd1081500801a0303165080363a18a4054c0c9144002011a0a40042080057700401880d20806e1500052480280802eb70432e48002080010d010450800c3260f8006007e6b800240800cb50055d08054080006508000ef055c19009c080015d08003cb014f31002223c75400020801843000e38800c0803bff0042b080101d799000180811197002be0803247e42c007e080009514b88080162fb5fc000e173548003c0811cf50011c080640813bb30002b88036050d3c0020075f1c0070,
  0x8018d7003184800a270db00036080375d00b04c800608007e1142548803c47d6c0003c08012df014a488054080033b08003b9007321002a740184001488ad44001008075d900614480c608011ab004788802a080028d149754800e30330800e20800e8f002e2c81920804643019fe0817c091bfd500003880300876711000028800a08001b12d189c801825ae44000609d788000c1e0ea000507bbe4000480800ddb005ef080fa06cd4400320800c8900339880120801a05002c8c804208477c70001708024080d6ed0063f880040800821003420800c12c25800260806241001f4c8006040870004c17d1f8001e080121d05a744800808013af0c0bb48016a5a6e00002080bd1d00019480167ff830003002c430000c0800067080008903754900d8080022d08004c700a2a9006608013191be13c80841c4fdc008a080059f03dda082ea0801459004cdc858c08016d300c90c803c082171f0000fc8002080d1ff003958800c,
  0x2061c0188080332b0013948030a043cc006a080006569d69880960ad274002a08014a100160880804e9bd800d208001330403b480be0b149804a00800a7f001df8800aacfb3c004810debc000808004b1bca5a4802a0477e0005aa5af0c00ba08014b10e3e188070082ea8f000978801e08009a327a314805c923fcc00103aed8c000c01fddc0032080037101e308806001c16801bc2d52f00196443db4001408b5cc100004480160800175764df080180800251102060803c08571d50001f8812808015c102154880340806cf50016b0801233b1fc005c080041b08004bd00a9fd000a0806f11008b80800c080259f0603a8800808026cb025598833c71bba000b408026dd00156880ac081c35b000420841c24eb28003a01f404003c09774c700000c8026313c1000d01c3f50001e02055c001a0800b1b7723a0809a0806c310028a48002080002b1f82188012,
  0x92500000a080467f006f0c80308f45ac00f2041d38001c080138b04be70803c0834f430002b8802004aeb8003008002690064b88088080015100e8c8803e08a06d90000dc802840068c002c08011d1098234812c167264002208046010059b8802a080127d03adf4807214e8f000a80804541002400807a9ef2ac00ea08013693c1268849218508c02d01512dc00040801b3706b9ac8012081f1bf00016880960db204000c080786d010764801208000e30ebe6080361f599c002608030910017a88030032708002a0c24df9000004800a4e9060000602f78400180495b40050080152b04e22c8082080006d08001a335c581001e0d5e34001a080028d033b508054282518003a081de870000b4801818f48c000608002571befb8808a48d7f4000208021590a0d20800c0617c8004601dd24015e3e45c0002808068ff0011108030080008b03e85080a2,
  0x33a8c00069d245000243f3918006e0b5c1c001c08000a70719c4806e6efb58000a4a37e4003c050cf4001208003d15d5fe8809808024670095988028081067300346880f208002870301ac815a0834fe10002d0810e080000d75c27cc19208553cd0003308026169acc0022081e2bf0000c080800801ca301b740803c080091d5a5048801604e05400622642c800104d6238007216c05c00327f9f700412086654b000084802c685744000a098be000502632400018bcd2300016083b09f000444806e08000970187a880064768dc0076b790900018c830a0000825fb70000c0801a11002a688058082fe5b000258808a0807b2b0015fc80c02cc5a4007a67580002680800d3f0f255080682e396000280800c9d0119d0805a08003711f517480200cacb3d00000480225d8aa800241c0650005008003e502bb708078,
  0x8026c3089778806608092ab00030c800c098844001403b2e400a808010f3022c0481304abd6401e004bc9c003208044d7000ab8804208006076877fc801608002e302dbe8807835d4080032083340700074c803c081e413000d9c802e08001fd00a170803c20d04800863dbbcc003008000c118da44846802713400ae0801837046b808184c5b548006e0800eb9087e24806408052190084e480020801d41005e90809408d957700007880184eae7800180259080018231dc8001a02fefc004008014cb1fc914801e0e3688002408001b180ec208084080bdcd00769881ee0cfa0400d2ccfff80088157098004e043d1c00d4080880300125c804001d214015e3cfe0800cc08002c52d0a308186080294701ba9c82be080316700a898800c080c685009130802e1b5844003608004a3b37588802a08055790099cc804e035238001a0801dd7001abc8004,
  0x800fd304430480304fc5b400420440580026087951700004c8064076794000c080124700c6b481260802f51010bf0850c4508a8000c080a28b00e8c081f008001b7112e6080180e51100032080052904ad4c80b2081f7e1000618807a0800f6700131c80520802bf305493080440800e2f0038f8809c080179500961080060aa404004011cea4000e2002280028072a08001e9f896400e608f8c4500001080520f480c00360806e03000d8080203d0cc00018070f70008a01a1ec0028080096b0c61448012080023b0233e88002cc0b0c00520548a000b425bb5800f807cfb8007e02c48c000414b434003e081790f001348802e08000bf027ccc8066080b1dd0002a080d4080170900d148823402cf900016080bc450001a48044080013d023a1c801e080033b252d60803408001cf08d978809008503800420259a4003c08005ad0470f4808a,
  0x837dbd000068801e1544d400466ac1d000305d1590003c08b518009e0800dc700f79480ea0801c2d1279b8807202e474005e205e78021e09619ef00002c83580800d2d001dc4800208022a308867880480252680028080008b0283c8801207ec3c00b409462c002a114f48000e086f08f000034800c0a89bc00220803865003540801a0800b9b00a85c8040080207d002dcc80a8080166f2abde482ea029758014205b0a4000201c5a0004e0800cf7026ad48036080049d019178802208032750092c480549abe94003c080051b01830c803801e25c01420801dd7001e00827e0801d5300334c82a001976c00186ca18c000a089b80000608003730073148032cab7f0002a080e66300010c804c0bbf8c003202014000420aa48c00c6555d30003008006d3009a1080040806809000738804208001d300d0d480143680440028,
  0x2c050000c408001193152b8800c085da000da02edec0036acf640018c080bd350019288036080083f06628c8186080062b00e450813e080157d01948c8006027d180004073b6000020832f3b00010c800a0803eef02a5e8801408121750012e0801c7f0038003c425970002402c658001e081208b0002ac803608000e308001250bed41001a09728c001608138ef0001e0805436f828009c080025f06ae0080540383580006080281f006cfc800ca1fc0400420800e57004ef0807e01e4d400060800757003d688078080121f001ba8802a7cbf5400a8080085f01b1d481102645840256155dd80266080801501409c801005777400300ed6240018080028300f414801e027570006e090ab79000034801e01cf5801c01383780030118db8003e0872af9000154800408014a1037584800808020ed06d8f4800a0801e2f07df708038bb10800024,
  0x8001cf0800223042f71004255729c00940284ac002c0806fcb0008248012055f28001e0426bc001e08020ef000f50802808009f50e98e08140080254300fe60801e0800cb5005cbc80f40805e07013554808c399584001c23cd6c0056080297509c100803c3413d8005a0a2f0400602b52840028bbb9cc02660803eff03254883f4080003504551080120800cc702d39c80180e4aec006e04efe0002e020d9c004a096cb0004c084e487000048802463b5b00060361230007a7b993400c6038d10008213a22c000c24d284002608023271041b880120804783003724807808012fd009e3c80d6035ec801ec1a5c5000544297c8000208009591155bc8094c0e13c002c08a5df90000a4800c080051100b344804c10bd14016a0b25e0030008059030051e080400ba4e000182786d000142c00c80024,
  0xe6f84004e0815f9b0001f0800c0313d80006b0c584007002d9b400263639400022080177b02b9a480360845b770000908138080a7bf0009608050231400000a0804a5d0043bc8066080041b003960800204c30400228f4a980126080655f000aec8024080006d0473048036080080f001cc8805008009eb004ec880f0379dc801b008002390082e880e208007510025bc803c08003f103aaac801e08001cf095880811c039ad803340800cb900efa080300586800048080035b004b908072082ca250000fc80021b6a4800480803a2b006088802408005930116508016081fc190013ec806208738ef0000408046081244f000aec807e2388d8002408f250002044fa50000a09fe64004408025f701f964803a080006102dc6082040800f0d001d58826a02283c001e1392a800260800551007e2c81025b7768002a0d2ab400b208002330800277009301002a310524000e,
  0xfaa9c00be7feaf800aa12e20c01bc0806539003cac80160403200050080006b12910080dc04d358001208db859000054806e080121d0062688010083df7b0000a8805070994800900850a6b000188803408042e3012000804e080028d00aca480420802531003720801a163f340046082101d000660800e149e24007e080024b01f8f8817208004630046ec808c3841ac00a6080094f033cc0814c083758006a08001b108002dd02811d003e205c88005813d3e800f009850930000188038d23c68010808033eb00993882b60802cef001adc8020131c7400b21b1f680014096ea9700001080609acb70002a08002f506232c80460809b510096f0802a03060c00e40bb044001802841c00e6080187f00e638807c1eeb20006e11427400900bbf04002408038d500919480f403885c006c08000a308001250cd71d015e04a06003460804091008cc48074,
  0x35ea800900800a7f0243b8804c08182a50005a080024cb5ec00520800083080008b43b1f900a40800bb91837908004087b22700004880600895c5d0000a88038080009701cf18808295b8cc008a08003e5011520802a08022310006fc80247f344c00080802840036756f88001e08028f708e81c80243dea6c00826cd380000e08008e194018c8096080e5570010a8803007dbb8007c081d66b00042081ca417c7c00fa0800a39001ea8809e28ea4c007010626c008c02dc7c002e04c8a8000c366ff0006208275c50000d4809008208c7000224804e02b9d0002a081c7330000c48070080085f003d5c828808001b109cccc800cabac44001a08011c3106c60803a09d639f00000c80560804bd9000680809a40ca4c00fc080183506912c800c080279500bc1c80380f9ecc0042137fd80024081de67000500801208039bb004094808208036ad008e68806608867cd00003c847c,
  0x800a6f0019ac801e033cb80004080a41d00027080ba088a6400420199f8001801d9b8004a0800c6102a104808808110930004d4801a09a2b0001c0800aa90077588026080008b067ffc822008096a90002dc812c0233dc001e0800eb904924882a83559b8027007eb98007201e64c00460934c8001208083e90078b480123447f000240804fd90010c8803011b5a8001e02f664002403a74c003208169330000e0800408009890272e8807a080026508003710081650108081af8f00020c80060801f7b001f288030080f155003068800a04b66c0042080713300057080183f22e0003e404e4c016c5b5b04000c0800b7b004e84804e0800ab5077f5880060bf39400081469840012087b3110001188004080178d14ae70800806b9c0011808005b319aa30804e0807a7d00021c80a8080139d0011c483cc083ee0300003c80a2578e68029c8b2130003c,
  0x253d10001a080080f0d7a14803a0762d800020401b4003c4b484400840804333002b548034080386f00243c80240803bd10051cc8012084c183000030807e830394004e07c0c80228080a6e700358880fe085145700022c80a603e280032608003012bf21484cc0862ec001408004270088b48016080087135be48800c02097000022420a400123dfad8001c0805135005910800c0d5258001208eb45300003c803008233ff00018c8014083a64004808bd11b0000148012021c0800460834cc005622fee0003abdeb4400020800d691577d8807874627800be080366d03531c824035028c003e08011e700b5c080e808004550053108242107be4010007b3b400509e49140010080afd50022d4807e5158b0002a0e4ec400560800c73027590816e08aede1000044807208032c90852d08060c4b1900184080024100a128801a,
  0x1144d8046e0804193010c6482100802b13006874805a08067ab000938801c081b6e9001ec0805018ece000640815fd7000a9880060af3ec001e08197bd0002108014b4c3680036c2b204007e45980000181974b000460800c2f09b73c80660300480018186e28001e0801e490015fc800e0800ae5338630807c096018003c023580008c08010b1274738804e36a3940022033ca8007208084f700ec6480c01ef5dc045808015cd0323ec80160800481b3b12880180445380066024324001203a0c800543b328000a25c8194000608000350800139045ab100c613bb4c00cc0b6e8c001a083ee8000473af70001a0801b59000b0c8036080169f0b3690817808032290006c0808608062d50003ec804e089af8001c0800fb300d0e0805a0805aa30249e48014028db4001e122468002a06da9c001e1111880004,
  0x800a31001620801410892800720801acf14522c805e065088005c08007511240a0842c278098000a100022d02be3c801e08001f7067de880aa08000e308f8c4800a0800f5901e33080380800269008ae08016021084002c0800f170158448028080077911db9480420803a130010688030081d1110013988024080017f074fa080122a9c3c009208039800ea080770300748c837208019fd01cea080120c041c0016ca3350001808023ad0007e0807e05829c000e080ee63000428800408000296f2a00805a0803059000a44802605f500017a080927d000e3c806a2b4628003c777e4000780894139000090805407b918013808065c5000ca88050211628001208006cdc4394c805e4fab080012080245f0010a48066080b8af001a58808a080035500c2c4800807168c00060800151033e4880060d6f9c0012080016108003290379a9003c0817e430001f080480800f4f001ae080be08002870084e4809e,
  0x8000df1372208018080815301125080360813987000504801e080065301d2988014088474b0000208018ab6e30000a08011390081848078082e1ef000abc802a0ff9a8000e0566cc000c080092b00364c81cc0801faf096294800e080120d0091d08028080016153e32080ba3b676c007208006a30355388012040b9c00261bfaa8001c08006834d08e0804a080ac3700055481ce080042731b4f0812646762402520800e9b06940081a4080044f082a68804e049bec0034023ebc000686737800240404a0003603bcc400240802b690174b48006080028126b92080f80344f000340800d13001338801e05292c003c0801b831168a4800c4341b40012044d18003008001190444788032080406103925480dc5f5ecc002a01cea800aa095875b00001484620803af30015b0800c3d74c8001004a268000c0530a00066037704004a123d400010,
  0x148370008ab3f12c001e0801e8f03b8a080a2082d9d90003dc80b402c44400960803d9700164880040803ba7007b00801e080bb4f003c54800608755f9000198801a0525bc000a0cb9d0000808001371ca1a080280d2570007e080024128be04802c060e0c005e0696000222080384101c3448216080033d074f108308082813300068081a808051a1001e30803c11d5b800568fc95400160bbda0000e08007570033bc80300800269009694802e0800649ce0808802c023c50005808000fb39210080260d9f8400102daf5c00360905b6b000048809c0c1590001408113cf0003f88024080748d0011808018092e69b000010802e080004f3d66d4809e0800a9720c258802408b4f000541415d803ba0801f390fe62c819c0809985000b6483f80800065080058103163d0048080015d028bac8058086b10500003c801208001371564f8801451ef6000347358e8005c0cce8000d0,
  0x84f80b0000a880203b0a38003a0cd0bc003e0915b13000028800c211b70006608153e30007fc8064080003b08000c5100ee5002401b8dc0102a8ef100150054b1000420856597000294803e09a7300006080774b000574802e77398801e808019cf052da88412080fa5100126c80f80aefac0010080bbcf000174801a08000bf080038b09df71002e08008db02871c800e030cf8001e08071870010ac80e4472d3c001c08050a10203dc8068573e5c00c402dbf4004e08cd1ad000018803e0a0c01700001480360801b831ff7e0801e035c44006a0804eaf0004b0814a0802ccf00099c801808001b70d0fec801e080470501ddf0801aba647c00489c2e7c000c080040f057b9c80b206c9f001d6179a4c0024080199302662c80220800ffb000e28805608132cb0019348156080251300884082f8080acbd0004b080c0080cce50042308038080031308008f5005fe1006a080310300402c801a0a89f80054,
  0x8daddf00003c803c2f04cc000e085aa6300015880460800407006d14801e0eeb000062080284900505480e801f9ec007208245e10001f8870208001518278a4808008214870001cc801c0588fc000208b678000c019a90006c286e28005208000c7360e1c802a0802e2d0382e0803c080754d0184c8802c027250000608000c58c8564804c08000bf4829ac804470f0840004086c2b700008480020801ca500b038800624636400d2080021d029018803608012bf000fc4800a0801a21001c688012081ca8d00177c800208d80000100800043080006d09b0a1003e08002510800509010335004208002810090e080780805efd0007f0810e0800a7f052f0c8036186db802fa080106905abb4820e082b14b000528803e14888c01f01bfd2c000604a07000aa0857e7100019c805a0e9678006c0800185080023900c3b1000c0e64f80018086151300026880d608001cd04f40480060800469422b5080067c4eec0036,
  0x804a3900737c80789f52e400e818297c003c4cbb1c007e345fa8007a080012504b8b4801c080076d00e754804808003f118b9ac80260800463005f00801202c76400ac064794002a08000ad031d1080b4d41d38009c566c700050080142f00215080041372c80032d08c0400060806f850003f8802e0803d03060b4c804e08137c90010808008772310004008030bf06cc3080e40801dd700112880242f796000d402fc3805e8085798020a08002bd0307c4804e02a778000a11be3c0026085bf01000028806408028750b06d0801208018eb02cf3480247ba824003c2cc664000608000b3080013901a5e10008020590004c0800b2d007098801a16ac9c003a0800f4d227190804a080003b087c04801c1988f400480800527039354805a0809a91001440800c080060d007c688158570658003c080067f00a100802e080e983000114800e08001cd0147388016,
  0xa8266400ae08a5133000018801a080035b02e27c80540800829afc7e4801c080224b0095c4804e0833623000108800e552d4c003a080097736ffd8800e077594000a076b1800aa080993d0036bc80a60800935004128802647485400ac068b8c00120800dab6f53a0802008001b100cee0800a080015b0abc0c803c080025f0800445005e750018080248502109c8006080973900ddb8802a22532400440801a5100490c818662e0d0031e08005db0e3614837e0887a4900003880100800d1f005bf8807808019150033a880780802db5019b488002062d7c00a2080077326bf70800a06558c004808003b301260c807208070510004988036080015d02f94c80060ee9500018297780000608007b51264bc800603e5380030295ae8000c08000f160e130803262bc1c00f00827ccd00022c801003c99c00182fc85c004e052ec00026080031d06764c80302ff43400d81736ec0594,
  0x8018d9002cd8801e72c7fc005808003710f63548042030198001ea7229c001408462d90000f480040809c010062c4802a08018d7027fd880ea08161a10001d480ea080009574493081e60800a13344de482c008029e300475c80160801d531998a880020e70ec0042bc2fd000040213780032080a475000d4c8016a6624800080800fd90053d88060897d28008e0392c401980869ac100005482040b3f1c007e26f7780002088368900001c80300807807000794804e0805917000d58807e065d5c00063e7a10001635cc6400304c67c400a827b70c03d44ea4d400180804c33000b3c80282668ec004204ace8000e0519c4003c0938c4900001c8070bf00dc0014048f7400068b0ba00078083e2c7000050805ac8196400300801f97006844804208019510e5b38801e4e199c00cc080264b03ce8c82a002c59c0058,
  0x8341870000cc802408023ad00128480020800029080002f0644f9003c02f0c000100c38a0042e089f2210000ec806408013df0e0604800c01a2d4002005c584000c01a72c0006284b0000160807fcf0040a4802a080025122548084a6080a2910006748010080089f52db2c80a4031c3400300800bb70d004c80300800fa119939480162177a0006208061910002448028ad2dac00202f91c4001c0808119000294805a244e600012080563f02cf6480d270c5a80020080027702faf8805e02e32c008a1bc138009e080009d0173a480c0080121f37c18c80fc01e824002e08006f7022038803e082ca43000074839008017d5053c5c80c6339890008e08008830075fc804a182a20007c114cd801e8084c8801662f7f6c001808008ad001f448020080be9300937c8010223c74000c0a75f5900000c801208008e9003480800c0386280060081f1d70001388020,
  0x801835000ca08010080194900120080320800a21791fb4800404038c002a08003290b2a40801e08001a308003550148a500240bdccc001408185270022c480180b8b6e1000004802411c9fc0022d2691800080801d63117598801609eb8c0018080091d0079bc803802f37400600a1fcc00220801e17002ec881b808b8e80096080079f052444800611fb70001e0800443004c04802208005cf00303080120818c9b00015c808c19555c005a080165501ef20804603a47c000c0800cb900fa5c80120801223000fd8805002cb1800d0074388014a08007d301280480c0082f3030002c48050071b1c0172dc2fc0056c5ef0d80004ba4c2000680805c33000dd0806a8551140062081cc75000088805808019b500bb08800e0800277035ce480180800a5707c42c8006086d5490001d0800a12acd4000e15ab4000160800c77004164803e0800f67015db8803c0964d3b000020808e,
  0x3de580042116c54001608000e307456880320803f7d0505dc802208005290068d080140a0bbad0000088024b95640008e1e7ca4004e01d268004a080d70b0020a4803a0800233011280805608000b508000d3023d05006608044170398c88094072ea0000208040210485bc8036d8f3d00108a29760002e080082701c1dc80aa0bf150004207c204064c66ab240002080474d019150801c1570680026080191b00526c8022080024b175b48800608060cd00fb7c808686dd1000540280580016080095f0023dc808408006a11ab2e48032086f61f0001308016080064d017f4c80b0081981700008c80660802429001238803408039dd004050801e01a94c0024080111500d14c80320802b3d02b408811a70425400ca08000e926d000801a27a894004e0819aef0006d0800a14787c00420828bfd000a688006080f8dd00012c804e0801f1b02af9080320802a9d02f4ac87a201d7a80014,
  0x2dbdc000fc080091d066fa88258046c08002611bce400183c32fc000608027c10058f080400802e3703fff08066080b58700330c80320ac6a0046e081d6e7001094814e080133709e7d8803208075f5001a0c801e2e1d8800120802c57000b5480041b28ec00320800aa90bcee880040800101cf0750802a080004708001379d74fd0078080012501b4a4802c0803979004ab48012080037101c01080881531e000562bf864001802a3f40064084dec004270a0b80054085fadf000090804a0803d91037fe480a0080013901c77c804e08005c900906080544a4c1800501bb168001c20c520010a0bbe1c03ca08454d50000a883d809c4269000018805c0bdb30004c070878004e080493d00a6148020356fec005208005b30b887880260259f4001e0800f0d5f4dd0801c080cb05000408800e08100ab003784804605a030006202b9e4004e080ac610004708054,
  0x80006b064ed88062082fcc50004e480400800c0700d4f480b401f1040030080c6cb00030c801e08039a10110d0800c03082800420800251a6bec480aa080112d21344081085ef3f0000a4a364c0006080393d000570802c080aceb002a28801c27510000020284a4002e0807beb00156080d40938649000028819e189a7c0042032b1806120829e61000394802e087d185000078805a08017ff07b1ec80bc0800ffb0316cc801e08045af0149f0801608a534003c0ca5e4003e03533000100807ef10005d0801e080164500617480964e48a80014081412b001a80801608008ad58767c805c08018b30247548016080ecdd002910802c08008ef02c4f88064080bf330009908024365a480030021dc8005607651c0010080011b01e68480420801931084a088062275e6c000c0800f070017848028080080fad316c808408003a1031014801a2edd5000280801855019c20801a01993400d6,
  0x80022d1fc868800c3e1650002464f17800066eb69c00120801f670044f8802a0338a400240513740004080035f00e55c801a01aae00004080031d004908804a0801f8500b0b4800c024c5c001c08000d307b12c802c0803c0d0019f4802a080010d01b6b88036080008308002b30b54ed006052cdfc007c2bf65c000608005cb2376d88006510d7400c81ee4d401440801d871598bc803008135f5001eec826a080179500898080700800fb501a3a0804862ea10000608086cf0007448026082b2a9000608800a3c3144001e03229800020223e4004e224e1800040858c0007e064434005008054350031cc858e080002536e63880400808f69001a58800805aa580024067b7000100b9430004213a31c001e100000708000138b94d1001e0820e4b0006cc800e08002950a6868802e080069d10fe3c80085a061400343f2d0c00780800623046cbc801e,
  0x80add5000b2880140820335000470804e081cf5d000c9480ee10000252529a8805606e194002808bdfd900005480260812e47000a308064082169b00028880140829fa1000b20801008062530002408150080044f0d60208030080011b00f2408030a54ce0002c05b5880036d12b5c00540803c4f005b4c84da08030a3017bc080ba080f2ef00026c83780800665002a74803c080249b010124805e08132eb00010880082625c800d208068c501ba1c801e06c908000408adf2d000030800608001cf014ab4802a795150001220d474004a084f877000068806a96099c001e356538001208016db0303fc800e0f24280034080260b0f03608018093b9c1000030803c0806d61004f98800c0802a1d02c6a0802608ffb1100001c80e208059ff000330821608bc5af000024811a080040712fcf081f20a266c00200800b93003e448096080003b058520801817f050006cacac6801185cf808034808001f30087488008,
  0x2544c0000c08004a30e2188806e0912d6b00001c80180cd86a5000004800a0801843156c78802a23c97c04b0080b58d00344481525969300028080040f0209a0803c08003550042d880360806f1f00c3fc80085670ac0052085956d0001c8807e11ea1c0056a0cae000040801d3f000b5880320800d5500b26c8010085c015000084803cb282dc00180683ac00246ed9b4006008131290033cc804e0800d21024a3880ae074a24009208018eb00c5c880900489c8001e0800f1750db0c802e201e70010a0802f750025fc80306724dc002a08015cd0065a8813603b49c00540802dd303b544800e35841800301031c80036080620900a274803008043f90003a48006218b6008c20800bb901773c805c0d79fc004c0804e1d0041048018080036d10295480264d1a7000167af2a4001e080017b1a07a8801208030910023dc80260815cd70012388024081745f002290801c,
  0x1f000002808002f9029c10805061ab100004080059357a72880060a1264b00000c807895d8c400361bcd2000241c084800187534c8002008014d5028618805a4596c40048080175d00b3b4800a028650007404e7d8002e045e6400800e1ed4000ca9acfc0096080e1b500042880f0080011926c64881200803bcb05dc38804c0805e070006f081dc075718007c080009508002390436e100180805b8700a2f08020065bf0002807b7200030080015b01e1808026080119b002b3480120802089019bd08084352ac8019004f218024c18a170001e08753400381ab1540088080202700792c8080041e94011e1fc878009e19dccc0058080194901098c80260800065096e2080ca022074006e08018490e8fd0807808000df0aab4080be080003d080011507766500b6085296700006880c00e6b88004639f084003208001b10c26a88094,
  0x8022db065a40803c0801c81149f388064032a0000140801337001ce880a80801bbf00f9b88060080b2690073e880d60802f4b07d43c802409213c0060080020949157480480d9fa400ce329978001e089499d00002c80600800151395794804208033350004d8805208001c993276c804408006530063c480b208000c5035c88802008002ef005758810808001c110fb3880100819fb1000ac882940800cf700dd40810208039bf006f6c80d826487c000e2296f000041acd78043a080121f0e597c80240ec39c001c17dec4000608d8187000018800607d604004a0fd648005808000655a8fb8802a0aecb400083a7a94002ac58de0009c0800bb73b30a8800c02d3b000780804c990002e0804e0800133181dd480040802597001c748038300f34005808000c7023364806e08004c700bf8080480811e7300023083f4080060d042768807e0a5c0c045262a3c800a608012bf00990c800e,
  0x80004903b3588020092e48002e02fc1c000e0802197000bb0800a0807fc900e3f4815008116ab00036c8162080db850071b880140800f47050890802408000a708001af0a5e69001698781c003c0800f95072d4480860630f8000408001f70800305016ef1007a11d334001c086334009808001fd02812c8022026a90019a7778bc01e61bf67000fc4c878802ce08005c91719fc80120357d8008c16b50001540a3f08018604bbdc00140c4efc9000004800a3b13f0002c12ed580016080aa4d00042c80380801f010541b480160439b0000201cab400403ad15400140a5bd4002802553c0072081c9190007b0805c0805dd7005978801c080011506fba0804435df680036a7df94003a0808d9b000288801a080a553000634800a0804bf100d41080548eaa1802a88a62c80064082380f000090807e2f1a7401bc0800853004854827e,
  0x8024a1000628800a08004690149ac81740806d93000bf480180801b73002fc4802c36c0c4000c01e794004e08018d903254080900237e0008e98246400b038638c058c0809c49002bd480020804159000998801e08001fd0db76c80240814afb0001dc8064204bf400a2080132d0080e880083174b80034080004908004fd04ec01005a080011b1738ec801802d75c003808005510038cc8034134a3c00d4814fc4008a100007115e5588030080034701ec08807605210400d204c5a80020080dd69006158800a0800bc3001fa4804a084acd50000708010080ad5d0073508018048660001e064194001a08001df0082f0802208042cb04d4fc800603156000900d3f800044080062b152e78801e08032f90008a4822e250b2002e8515a500100054c9001b208006b903574c822c0800d693c35ac80ae0810cd50001088042134e44006e08119e1003c288012b95f540016,
  0xb2440800c608012df00124480101fce3c00aa377fc8001e028b44007e4a20c0000a080017b00d0bc803603b640000c0801ead03acc8804a08018a70045a480040818f5500011480320803d2d0152d8803c0c77f000280801ec700192080020804e3500085c8052a8a878000c08003a90103e0801a0800bcb04ea848028ab89340012036ac8005008006b9710ba880060af91c01440821e7500011c808e0801a4d0021488120020ef80002080df2b00010480520800f072148c0801a0806c83000a2480480800b3f3f576481360d1d300066082426f00008483260672e8031c0800e9b05b140804a08160f7001dfc802e46de500036080009d073764800e817da8002408001391d9b0080040807eb90044588020091058002e1039d4007803726c01b208174a9001c28805e08055ed0019ec803608722c90000608044082d3490000c8801e0803571008764800c08103490036bc8006,
  0x80684d00030c8212c7f10001cc080009701add8800208ddcc00520e8a4000fe080044301de94825c0756e4007a080025103fce880d608422b30000cc801a02d038002426abb000040800373d5bc28800602c5ec004408005573b9a7c800a572dc0003e0dc99c001208082c70071e080880800a9300acb080380879fe70000a0808a05a73c008e080146b18a0b080bc8f466800ac119220017404186805fc080059500a4c080be07232400300801459147d5c806008243f70006e480060800bf50e14088042080026519f6a480080800a67002dac804604aaa8004a055cfc000c08018eb0034dc804e0819e2f001f70804e0813c990003d48096141928003008113ad000308800a0800b5717a234801e0800419021198800c08001251f8f60800c2fcb9800320801693000e0c800a0d6ad000bc080e40b0003e8804e09e6fc07b46e03ac000c05b3a40002,
  0x1f7ab8000c0800257894e00801c082c72b0004f880840802351009240804401f6e8002a0802a830024a480120dcc400042081f8c001803c38c002a0802e6f0101f8804003b928005a080137b00eab4803285dd20004c080006b05a168802008000890335d8801008068d100b6b8802c0800cb9006fd0806408009c775b538805a219b64000208279d70000708022080157f023d6c80320804681005c18802808016f70070688092080a1b700394c806a01ed20011a0800edb007bb482880800083064e9c837e08024c500d920837e080463d0068ac80064f11480012221124002a10000251f0ce0802c0c34580036080d9ff00100c8012122bb8002a080fdc90001dc802a04aad000180288e0000a080098f1920b480680812e1b000b5c801c082f8c004410703c000602a110001201a79400d203d648005a080048b7df3e480be080286100301880260214e40064,
  0x35f988006005d108000e08a5c8b0000c4805a0800251cc8d58802e01acf4009c08001b721f90c802408028c101f02c801806b6f4000e0d0ba0000c0c7d08005425ab6000e23c128400020800dbd07dfd88006080c51b0082fc80340801525019794806c082ed390002dc80d208007e10068b88020026818000c02827001de0b72dc0104082ca6d00008c85b62604600026090bb40040080356f0035c480505b01fc002210f17000540830e69000138800208029210d31d480760800515004bd8802408003cb02ddb0801e02271c001a3a6720003008017090af4c0800c0801e13000bf8807c0801ea100a590804a080a2470008b480c00811f2d001ba4800a0feb98005a0805ae50014f480142d0fec002e080059f022dd08014026d6800a0082155d00007880360a27d7700000c8252aec5e8003208036e300747485ec0803c650489e48062087ea970000388060,
  0x814c630001d4808c0833bb300077c8136036ca8001455b8c0000a01c35c00425d1638003808a598009617baec0052080052f006258800213a97400c40e88b4002c1746dc00880e08bc00d20801d7b00087083ea07e09c00420806c350127f880b608ce57f00008c802a05f0180030080025f03b2b880360cd57c0036038d80029e08052eb00492c80febb32c801000805077014dd8800c0800eef03f5708048c1cce0001a063c5c0070080205101cd7c80320800fa3005c088052c3d5b40002085c4370000808006dc30840022080004f17e890c032080158f009f2c802808033eb001a4c8032080148d0087e8806a020f9401943d91e401e01f7f6c01f29820480028080fed70012a8800c07e390007e080037305067c80e608001c100efd8807c326f100252082c563000144805c081276d000fdc800aadcbe00084,
  0x802ba302653c801e0800f5b001088801e0802851004a54801c08b7a3700003c806208001911b6380802a08bc3e9000014803401eda40038080421900203c8066a386f8026e07cb8401fa0217b802e808952610000f8821c0800cfb1294d0809c0803a6300483880040800f5308bd10801e08023c90059ac800252b350001808001e722ae00806a08727930001d48012080534700ea48804808011ef006cd8804a027244002208000a3408f60801e08000bf368cac801208005db0990c0801e08004c7006f54804408005c902aac4801e08095b100124081000a4f40004a08002514df714801e8dd0d0004870936000784f5d3000780839923000500805e83139c007404d8b4005e080035f0166e080da5e424c06ca02b6380008443038002e080074b07eb4c8006054ba0004404ae18005e08000e9080011905b2b500080801ca501a98c805453678c00400b3b2c00140800755313dd48028,
  0x80817f000264800e08010e702a640801c08006a3004308808a08003c7830a84800e0823e9100050881f601e1d4010a0610a800fa61218c00020817a1d0018a0801e08044090034648058039594011006e5ac0016080051b004938800806fe38001c08043e7028e60800c0800a7501495880200800301031f188018464888003c08204eb0000e08072506abc009407fecc0002080011b02c950803c080049d6b894880460802527000fcc806e046e70011a0934340054080040f04f33c8028080588d01a45480960a92d80156c6c4ec0080080314b004a6c819002de64036608002dd02178080b408000fb03a4e880b4080026523fc1080180809a55000180804408009ad25c678806c11ae60000a0800805005034803e01bdf00028080008b08004cd064141000213156c001e080217d00f700800a2653ec0044080560f0125848036081417d000128802e1983540084611dfc0050,
  0x65cf400360821a0f000b28806c08346810003c0804ec3c0b40078080055d018da4800c0964ec0066100002b08000950871b10092080402b02116c80520800cfb0431e880140d20a0001608004a300aa0480061057c80042080094d02cc34801a6d583000169cd8b4010e0805777009fa8802a08015110236948162080565d0029d0806602a6fc0014100001725097c806c0d996c0006080ca5500195880222c619c00021ee5100046039d8c0036bb480800f816de7800d0080008b035b38828e08021fb00140480ce08099470001908034080258101d38880120800f5b012444815808142e10008bc803a0800455051000801a392da400f630c9a00006080356500d354800aa844400036063f0c00bc644104019808000df02254c828c080013d08002a103e7cd001408004d5080068300727d00161376400006086fb510000b48020086482300014c801e0dd4f8001608447130000848018,
  0xcef2c00826c3f18001e080087101737c801e1cea8000541cf6f8003c08002834464608078080629f00eeb0801e0219cc00500dd924002e1800007502788800c0731a0005a0800a81037bb4800608003b900e820801e9679d40078325bfc009008017e9018654817c08000b302927c80f60ff59001f68d1e54005c02057c001e080024102155080b408022090e7e188048080682d003058804c51e640003005646000360d43ac00063f8ef8001e10c17c001e08497ef000030823c080014b034a0882b00370f8000e08032770006ec80940800eb1491a9c80021541b0002807a100008a0800097080033d08a0fd0032347038008a080353b00a3b4804280c990000a24044400682d86a40078905d5c0234080009d0f6ddc82280885b1100004c809a08005c900363080540801183001f38801473b7a0000602857c0028,
  0x80101f0144a080344a5e48000e083433d00004c812c080018d080047f00d3650004225924003e0800d2101798080160908ac002601e75800a2080ecf500343484a2b5ae80008609d06e700001c8184080e58b002a6c801408000e30156bc800a89da500030b4d0b0002c0801d5d1353988030096745f00002880661e145c002808022310041f4808c08005cf205dec81cc0800d1306474c80c60802851001a408030080005304b720801408001cf02643880104fc1e8000608000fb03a2b480260478c000100805989003420801e0805c7d00570c801a08029ab049430804835faa00066083bf3900039480100802c810b95148036080299b00f108800608047fb000c6c808c0802bbd03ea1c803c02f404003c080345502ed248294080bd0d00033481d45eaef40216084468f000298807810a188000a09b02b300000c809c08007c300455480c808011fb12dfc480de029b30002214568c000802d65c0030,
  0x800527080078d002c29000608000ef0dbcb480e6290d80003008001c90b222080667ad55c014e30dae8002a080092302d47480300800d210459e4804808022f700065480840807a9f00243c820007df8400e40445cc012a51cb1002100801d9f00b1f0806e08075a7005b1c8010055d9400422000d0005a03294c00c602e7100078080033d004980806e5c8fac002e31c9380042080023910773c8002080003d08001f367c6c1002a0808fab001bac801c0801ddb003e048020557854004210ced0005a08c0f3d0000148078091924002a096c98028802000800227fd99402ea0805e2d000af0801c52a38800420992313000024808c0823a1d00010c806cb400ec017275b4c000e4080134520974880a4830d7000583a1d00009e08024850030d48022458b8000140803d03001e5880722b93fc00849b9ac400640800bcb00ac448062,
  0x8030670005408140084f50500004080ca0790a4027e0800b6f931270804608033fd0190ec803c0801567009c9c8086080149f00b2a080480645d00118080038b3f59a0827e08335d700014c8028080097723fc3480420800f7f00fd5080ae0a9bfc00621670b000a8a0436000ac0c5c88000e3b23fc002e080010d0d9cb0800e0dc81c01983f061400660800ceb1e041880e408065b9002e10803c5252980046321b64002a1cb7f8003631fc140002080071f033568805a08012bf07a5e4800a0929a000180800b9b6780f0807208002f900aee4803c0820491000414802a080c9e3003c00812c0800a1f142788841c08012371037b0812c9f2fc80076a84ddc001201d14800020858ba7000064801808051cb00eecc80220808e91007c50801a0800cf1097cc4807c60f99c001e08012fd0066188054101880005c080c179000cb88012080134901e904808a0801efd0041f0801c,
  0xb4a430000a080298f0007d4806608001cd01f950808c08001910f6068802208002e70752f480320802ed3000cb08082bd99fc00420801297004b78801408000bf01658080540801319000e78800a0800bb73ac86c80ec08008e9074edc803a0815841000cd88126169cec0312082fd890001c88156080835700047480ea0800d3f012fa8801a398d34002a080013d01e400800a080045500414c802005890c00420a8818002241190c0008080ef950056bc806c080201d08c294801808063b301d6cc812003bffc00b20800223131d48806c0800d87038610806e0e71b40072080150b08c750801c7ae42801d6564d340018ac1ef4004e082a4970005e0801c053ef80008433508002409ce989000010805808002a502136080120daebc00a40800c9131f48c80060802a5f04d1e8800c680ef0004c01aa780050245138007209b78c001c080020901296c8026a146700118,
  0x11d09c00f208024c5027dd080220762cc001208006a100c438806608b5cbd00006c8060081d64700099c80c6080059f0edc90800c084aee700016880d4394ff000520696240026080595d0052c083d6081c0d50014ac80aa080010706ddc0825e08076b500141480961ec4b800acc97b00002608055ed000d84808201c89000a20800ec30093fc801a081a4dd0005a880c408121730003308024580548002a08060ad001d1c80060801e0b0352688036080134f003d8c800204de7800041fbe1000780f16e000860801c3d00bb7c8030c5f8dc00c00b124400941a241c001409dc9cf000014821008074fb00064c85020801bc50ff3c0800e90b5fc007e08005ad002be880340807fb5014c40800c0f8c5800ae080244d00180c805c2d90c4001808157a90005cc807e0823123000118802a089f8fb00001c81560395d80004080564b00b760805c08007370020a88034437dc00038,
  0xb0e13400201a1914002e08005932311808044045d8800a03dbd08003822644800643a7e8002c00f5900067e0802f7d05d64c80280800c2f00f99c8032080068502e310803008002cf01d77080180985c000280800713082d10805a0217ec00240800107080014b00e875002c5781dc002e0801b2300c84080ec367cd8001c08108730005d0800c0cf2b80012084978300009c802a0800a57a5f4e08026049f1c003c0952dc000a0800b235ef5788006080406701fe0c802acbe008005a028e24008c29ba6c02ee080085d04394082ca30b44c000410001010136d480901153ec003c080208912f32480300800d0f034044805a08005510435a8800e080217d0021c4801c080189d005a6c801a080136900deb080060800b1505c95c80400800e17001d34800c080050903a9448048083544f0000fc811604a29000de084b45700004c80a20802ce1012fd0801008024f7035610804e,
  0x2fe740000e08003b92c466480f604f898007608041f9007fec806e0801d690391f082c80800d2b0176a0814008058df023ba0811826fa9000421fcee400621bbe8800a6080199300885c818046b29400a22e99380008080038b009248803c08061570091908004080591700472880080802c09000578808208007b5011db4803e08046030016d88066080002f65506c80060800107080011914d021007607341c002008001371034d48054080438b0066d480b20801d53114618801a0823e2b0000948004080a0d90038c48044080074f119a04801608078350010c881e204a64400600489f400d608004ff421ab8839e15280402eecdd75000222e92b4002c0c4f95700000480220801855016410801e06e09400247121640032080215903c868801808000f1080031d0187a90066080094d005144804608212270002a0801818c39000060803325037c8c801e7f3428002c08004d505e630807c0396d8001e,
  0x800515008f0080241a0f6800c6080006d03457c80340800e3b0170ac80840800bb937bffc80325b3a18015a08008ad00b604808434e6e401b216aa98001c0800049969000808010003a91dab00801c050448003808002a50f614880460804121000444804a039598000608092ab00859480ee11883000020c4bdc0040080075502a7448054082cd2900009c81220422600010280ec0006829e990011e656154000208001c1a1ba30801c08000e9017358807e08043f9013be4801e08008dd01a1c0801433fe38009c0852a00106081111700090c80501dd614046808004bd006644811a08003f504d5f0809c080139d003f08801e080047f2205448016080007108005e70375f1001e0590c4000c1833fc0002174ab8003c08d740008208a1f3f000024803c0f5214008a08326b70001b0801408007d3006d78800a08006ad7c2dbc80a808000df7d7d148012062b800060,
  0x814e5d002e48801c08000ad03cab08012090c1a700003c80480800551080069d00336d001e080014b0194a0800803a1b0004808002816acd8080942131f800aa080064914125c80167e44b80008686e88003a4335cc00200800fb3003674800c2b37bc005a3f4cb800420804bbb0005548006080015b05397880ee0805707000b1c812c1429d402b809420c00de0801bd902401880c2084f2f50001b48184080d77b00057c8378084079300003c80025835c80028080017500d1288038080f04300014880520800c255732948020088175500001c805a79d680001c0801f0d0008e8802008030a300146880240800a13025c4080780807b2b00059080060f9dac0072195ee0000426c2c8001e01dab4002408008bf0e3c1c803609d3f800800808e510003e8800a4b567c01bc3cef1c00a8082dddf000084805608009e3019a608144080232f000838803a0d794c01160844de9000068809c,
  0x13a28400640801367007b5480800879849000064800c049874000ca84afc0012759a3000a808201fd00028080340800125019b4880622d823c015c0800ef900e08c8010080050910ed448050146d64001e084b1990000e08004080065b0073f8800c08006838ab880800c08000c71efc18800c080051b0cc3f0802415b5f800300801b3b03e3b880ae0800cf70264fc80b6358f6002e040452002000829ed500022082ec0805d3102b548804e111a44000636e5e0002c080127937baa8802e080a98b00015c80384e1c5400186cf86c00640800d3d0b16b4822a09cc50000a0792cc00329e5af8001018241800120800b51001a34800608000470a1d78803e098bac002a035258000657cbec00060800a9300b380800408cc82d0000188038080044f01b178801c21357001b05605b0073415bf680036086005500028c801c08000970259a4800e,
  0x803c1f0196fc8034083d0570003e481442ff12400f00806e3b00ba0c81da083e08300006081405fa0200048080143b00d33080400803c1100ab30802425d1a8001a080015b01714c80780800d69003e6c81061d2f38007405c6f00006080076d120884808208059e9003ae080900394800038085f10002e0a6dc4000804648c00b4080f931005114804817375c022e08021dd003650810608139310000b4815613ff0800600842e8007a057274029e061b48002008000f1714b68805a6946cc0058237a44003e34e96800520816e410008dc80f044b5540008083cfa3000044803c01fd5c002e0800e5d0035a0801449ef68000608013ff005edc80722086780028054a6800b409c6f000205b5d1000226c7b24007402ae54000c080f8210001b480580807dbf0013ec80a808012cd003f9c82ee08016251c00b08482,
  0x7f62001080803e1d03945081221225c4021c01c0b4023e0b9778007804435800020800059055744801e0804e1702ded8801609b92f500000c8008080179506a0048022080cd5b002b08800e08004251300f480ba027b4800a608021950060cc81520803637004c78807e0803f7d00115c81c808038650021d480040800955210234801e0806a8700c4c8803c081686d000420801a0806c9b014a6480220800dcd00be688024032fa0000804ba100046080456100095480f60802881026b9880609d7718000e3d22ec06720814503000f9880248c1d10001c08263cf000108800e0322fc00160807d03000d50801a0800dd300a6f480d20802063002738803a04a16c002c07495c005208029ed0648188018080062f0c3468808c080006d08003b90bb401000a082a8b100009c802c0ca990500000480be0801ac90014b881a008000b3080015b013c79002e2fabdc001208010e73bb2d88014080041b0197b080340408780152,
  0x17b1f8018c080169f005ef0818a08000f186f03481b21f86b8027408000e901d1f0805408005d5551058808a2132040066066618002c0803d7b0009d0801e080011505cee48028080373f0005f480981e521c000c08255130000c4802e08003130eeaa080420800c910243cc800608748af0000f0804e08165b500024c8002300bb000040805803003fd880080fb4680030080138100165880cc185de0007c2a06d802cc039b900006080109d003f5c8066080754d00263880767d850c022408196210014bc80a2131140003a06d494002cd49ef4004e19467800580801c4b085428801a0800f291c9fac8012083b8f10006508052080025900b034803803eb84000401c9ec0024080049d008f34802c34028c000a08000e502a600804e080568d008d24801402f1f4030c4a29f4000a2d57f0002a07fb6c003c080d783000324812c03621c0006,
  0x1ae24001c080013903237c80200801a4d001f9c800a08afc1f000030801208057a1014b14803e08000e94796b0803c0805e730027f8801e0803cdd00106c809c142d3c00720801ca30086e082bc2ba268002602dcf4002e08000bf0372c0802015d880000c1a72d8006a035b14001e368ef8002a0800af30284c4802a080036d0f48908060028110018208005150130fc822608000c70129608008c54fb0006c0800d8d3b8dc881020800283016334819206c890002808010f117afc0801408009070a92b880160800da300e2148012080aa47000d98814a139d7c022801cd3400d208002a100804080022b83d40022080058f0c7bd88024087cf0003c08016bd01a688800e170e0400101e7b6c005a0800107080010f12afc900420803b45000b7c8002080082100d9c0808a0800ffb00a7e4800c029b54001e08030cb09ebe8806c080048b020a8080c0083dc2b00020080580266100134,
  0x46b680036022fac006c0bca04008e080094f06136880a80379c801700804be903c84884d207e564006c08000670518f48002405de800042adf80007a0a0e74000a081180d0045d880806ab4d80088089e63b0000488050525c980042080010f413df48048055c64000a3983a001020843edd0000b4806c35dcb4002a0870db70000f0802009906e7000010802410b1b80006083927700004c8012080030500a01880063a7f24000a091698014a0810d0f0020ac81580802329000de4801e080050b00a648801c08018df019aa0806c08001b76cf108816e080010d5ac8c482580832da30001ec843e0800047035700804e120474002008013df00170c805a0ad93000820813d330001a4802c08032f9015cf48024031d44001e19af5000280b16c000080801d5d05b750805a04732c002a9679b8003008024d900a97880c40e70c00032,
  0x4ac7e400420800d2d0079c88024055410005a0803a2b000654805067d054000410c284008a9d33e000120801e4f007b84802a0800c91013458807e0801b9100c21c800203aef8000a01dfc4000c3cb64c00060810b79001fb0802a085cb37000294808c06253401b0080a44d002654802a2eee90000a2783c4006e140f20006408005090967c88036246174001e04cdd000200801ead02387080d00800ef9001710804209a762300000c801a0803d6f005fc8859a0710a4006a080033b0069f08002080015b0800329060a65004c340704009c083841f0000cc8030096215d00000c80240805fc500444c800c0d59e40002080fb3f00120880060800eef04403c802ed88310001a0804d9b0024a4801227b3080046080109d00ca8c800608075b9000ba080300800fa1064e0080080804b43004b50804e081870d0006dc8034d3953c00127d1768004208001f3016c8c8056,
  0x666ddc00240800b57003494801207ebe0006401ef1800fc080010f0d00208002d67444000c0801de1000e3c800614e67800300254080018383ca8000c062ad000f00800287040fd0813608036bb009dd4849a096b8ad00001080280800dd5212e808038080008957d2b0c01e0800acf00b4c4802a080003d2da7808046c6deb4002a08077d5003420804e0e5b3c0120086373f00014482286ab1d40030397f8c00020801b65000cd080180240a00004909ca8002408024b5000630800601b9cc001408000d30b5edc802a0813b0b001fa8817a06e12c00460ff618000808f468009c0800e6b0343c08126080044f00fbd4814a081dd61000ee0800c0357c8001c0801997006330803208c6eb300004c8498080064d00239c80d20806c55000ba8802402297000fc08037f3001538804676d57400440802da9056b1c801e0817a010001188058185f58001e,
  0x56e6ec003608358730000608042080035f01284c802a08001e700868880540bf760007e080089b2a9fcc801881ab9c00240ce5a4013e080066500999080200814093001310816c08001af05170882a8080153715e308802e08080db010cd4800805000c000a0801115003b288006382d1c002c10b4e4002a0800a85071e30800a080044301145483b40c8f9401f80804db300b67c8008022b1400481175a400882355cc002c0800a1f003d948012082f9cf0005c8800a080018d08001af088af5001211d480001408001cf00c92880903f980801780805435009a08800678ea84000e42eda0000a0885b4000e0bd4d0003a08412af00003c805008011ab13612c8028080118d00d7dc80620811563001a98808e0802b8d084a44822e08003010e8770802a0345e40014043544000c60176c002a080102501d4588018082742d0000888016080025f05c1fc802acdab0800b6,
  0x80224f01262080f058000027f2a1cc1a2080015d05085c826c080166917b5c48054b1e6fc004608004e113e870801a0ed8b4001c02a624002a04eed0003e082fa9d00052c802a0c2c6000220802beb005d6c8018089e8c00a804176c003c083d0b500003c813808001df7ffaf4804408006fb09a3e4809a026238001e082c8d90000fc806c0804aed0098048008027e84007c019d64002c081c0450006348022080546d000c00802a08000d3055674809226315801ce02b48c0186026aa000522058fc00320800d871e3d48804e2bf00400060800e8f5f18f0838a4b370c00ba03266800127b1fb4003408003ad020d3c80080801675019aec80600800b0304516c8004080107b2f4b64803c,
]

theorem S0 : RSFrame.seg 52065106000000 52065106997492 0x410400000110500114000114100000414410014410104104000000110004410404104110504114000114510000414414014510104104000010510504114404114100504014014114510004500414114510105551004014551500554410454500505555054151550414514410104540114450414514101410010410115450505511010154550014414000145151504415414154500404050454555050411501454515510505454014514515514014454515505555554514555551555454515555554555555555555511555555555555551555545555551554555555554555555555555555555555555555555555555555555455555555515455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065105991808 0x0 D0 7586 = true := by decide +kernel

theorem F : RSFrame.finOK 52065106000000 52065107000000 52065106997492 0x410400000110500114000114100000414410014410104104000000110004410404104110504114000114510000414414014510104104000010510504114404114100504014014114510004500414114510105551004014551500554410454500505555054151550414514410104540114450414514101410010410115450505511010154550014414000145151504415414154500404050454555050411501454515510505454014514515514014454515505555554514555551555454515555554555555555555511555555555555551555545555551554555555554555555555555555555555555555555555555555555455555555515455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065106 * 1000000 ≤ n → n < 52065107 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065106000000 52065105991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065106 <= b) (hhi : b < 52065107) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065106 52065107 RSData.cov b hb hlo hhi
