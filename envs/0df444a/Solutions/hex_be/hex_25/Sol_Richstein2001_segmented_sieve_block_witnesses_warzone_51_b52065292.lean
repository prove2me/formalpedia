-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065292
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:50:52.559507+00:00
-- url     : https://prove2.me/submissions/7981b1ad-7ff8-4df2-a948-1c67d7b40eb4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065292. Every even n in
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
  0x80463900f4e08012098814002020ed5c000616f510000c49b21800581e50e8003e0897c400300520cc006a0a4898000808007db0057c880480307a8006a023c94000208008dd00a5808016058b54009e08111bf0017d88046080079f0054fc84a408025b1003174821c2351040044080305901f9fc805a09fd4dd00001080dc0be69801a40805aef002250800e01c49c00060801e4909c0c880846d24a0007c0800095180558800805a508006a2e5774000208078dd0017c08012083cddf00010c8004032634006204f6f0000c593fd80066080035b00fc648018930b8c007ed52540003a0804a8903801c801408001b700aa9c80120800233080025702e901003c0439b800360857f41000034801e08004e102d020804c03f138004ea6b984006e2cd3d0004c045018006008005a7003a98802c080013381d5a09614,
  0x2e095c001e08003d13973e0802c9517280034080cea500012080080800c83007910804e08000d34f1e9c805408003471d8c7c803a09549ed00001880202035b80036037b44003605a800004e07ecac001c514b6c001e0801b5500129080200846d4100005080360800397065eac805808205ff0001bc801a08009d90098e086760801d7b00f17480fc080028d0800683007b9d003808009590017d4802a0db578003a0803d370013ec804e08017f5008fb8800e08366c70001348028080015d436ac48032081cf5b00053880120863f23000064800ab0b620008a04ea2c002472e154001a08061c7004b50803008041650017b0805e0411fc00560817383001228800495a0c00008044a70002a60f75401a20335b8003e0902ec0066080787700107080f408000a732c0e882a20804159003314810008001392d97d481a6080102133777880ac080064913e7808008082643d0007d080f008024790016d081d8,
  0x8033eb00f6848014085fc9b0000348006080016f08001cd0148f100428d253c006c086af4b0001fc805808001cf0435e4802c0ce974006408002cf03939c8008666eb400a8080297500364c80220800b11002340802408d79800480803b89017d48808c08011e7001ab080604b11b0003c0aaae8007c08000fb00f42083f2330274025e0517000078080006b21bf508018b35ee0000a08000bf080010d02e74d0038081f03d00122c8028082dbe700009c80180a95fc005a073548008c503b90000c08068e1015fe880100800527054c18800e080353300d99c8012cc21c8004c0800277009c00801e08024a10075fc8038a1092400cc0f526400160800b2d03f390803c2c8b48009016b5b8001e08180bb00009c847a0800617003e58819808009250d786880744467b0006a08001750fd5fc800e080020b00efc08006080a5c50007e4807c08000ad02d36c806e08006ad02ae2081cc08001b100cac88036,
  0xa4d05000ee099f54006201c390011208013370026dc8464369f1402be10ea780004055b0000ba080042701cc148030020e740024350e740024080037700a5b4806208007bb5be508800a08008c30035c480840807af500558c800e08000c70161e0809c04cbf8000c490b70000a04377c000c08016d90b6304801222b300001408007c3695ea88138085c2ed0000b88006081b2a5000f14803c08bb829000014807608004bd0668e880140801e8f0274108018021da0001c08000c701d538801e0800c0b002e2c802a022248000c0800dd301164080440801c55000ef8800c08333350005e0804c0800eb9002328800c08009ef00387080e433c2280210030af8021808175510008c88166087333f0000e4834808010930d788c806208000499168388040d86df80008080061100be8880341b27c00006082e54700029480c8081518d000154803c03841400300807655000c8c8004,
  0x8aba0005a0800b2d9c0bc4801a2128e8003628f61c001e0800c11162e90829a214db403060804229001f10800a0b6694000808001eb0c95b480a014a75c0020783d4c0216082b0ab00034080521f3434007a7c0378002e08001070800265035dfd000608001eb00bc4080305287200006080019108001cf013cbd001a086e8c700002081e0080b32d00106080460801ec500075c800e038bd8000a35b1ac000c08001f70800239044cdd001e0399900036080015b01d244805408040f70012b48048080010d2209d480020800aab00b9f8804c01de50039208000f108001b709bbad0192080112d050738804c0800eb1001d108036080033b010c1480a8028aac00c80351a4015a675d50000608002f50aa4848014019f040022080387d01fff8807a08798af00008c803c083d0b5000064806408001a300e22c80120313e0002c469d780070080005303ddb88030019a88005a08001d322f7ac8002,
  0x661f800a419c42003880805c3900225080200802e5b007af080040f6258006e0800cb9003a9c81b0080052900385480340800cc700bb2c80800864aad00017c80361ea13800420801723037244806603f1280064080025f08004cd018d21000c0813621000108801826e998008c106d80005208003df3b7c84800e080a1410038c0805a0809cbf0005a48046052680000608016af004bb4802a0890265000060802401ef180018080026902abb880e408004eb00c8a0803c262ed80014080857b000dc080160800347012b948762082920f000150800cb0c9e8003c03f3c0008a0805fc5006f3c80120800265108768802c1714d0002408002e3b416a8801e0396d400120808fab007598801808015cd002018801208000fb08d8748052080064702ac908056085656900004c800613c588001c08029ed0ad2208092748ce400e8080580300030c801e0800e2700be5080025f140400c60800049071b608040,
  0x8013c3004968800e0807dfb0003bc800c080502900e5c4801c0841b6f00057c807a61f41801d408004a306aa0081920800107080017f02cbdd017e08611ef00006080ec0197d8003408013670299a080081853f00054080f269000338800ab99964004e08006bb0601f88018081656b000468802408000df080015b0468c1002a035574005032366c002a080259700c60880400812289000588800e5239dc00a0091fec90000248008080022330ed64805a0802b6903fc28806484a350032a080de3b0057e483ce8607a0016e47ff2c01741a643400520802a6b0011888014080078b0917508030080235902dc10801c188418002c02e820001008006ad01068080120800bdd0ef9648006080010102a0f08014b653a8003c0800b4742f670804e200c8c006003f964002208048ef002d30802a08021e514c25c802608155d5000850812a08198830008ac804e08003b308508080ba03ed240072080040900d0c88240,
  0x809c65000288807e4debcc000e092a80003c0806c7701c8f8801032a948000c655590000208001c1033a6c80123f3dd8007c24e670004e029c1c00a2256770006e083cf7f000494814ed10b980050086dc8d0000588180080177b01287880160813f87001044822408001cdb05ccc801c0800dab07f404802c0803d210045bc805408011050ad20480340806ae1000f3c800c1e7c14007a54642800ee080037107458c8168080bcff000eac831203346800062cf8a4003808052db000bcc802208af529000018801208a1a1f000084805c0800191016e4c808a064bc800241df0500022056d8400020847f7d0001888010080010717ec38802c053870003a080043f074dcc805c08006d9506764803a083c521000090801a080048108004b1007b45001e08001af05530080040802f0902602880200a76d4f0000088198080c8b700578882a4080069d103d40804208057c50075fc802c708634002e,
  0x802e3301328881140800b1b01a38080047d6448003c08001e72211008084063ac800600814f530008e880840805fa100075082f06889d0006a08018c103c5dc80080802273029104808408038050285148012080260b07b2c080c40204d8000802c368005a08100ab000824806a0c2760006008017ff0525608012080c56b000144803808157b70008bc80161d95200030080080f0393c0802435eae8006808009890acbc8800a0315fc026c04ea4c00d8826454000405403c00180b802c002a080006d080010f03bd010008288c100052081205f0000cc80540d52ac00322d95c000b40846b803840801c73006430804c26adc8004e05b13400262a1f70003a0802db3025a4c809c0812be900024c80180800c6100d5e4802008027d100f35c80462948e80030080263b01af5880062807dc003c0800b231bafec8062081bd6f00010082100800b030c5c608124,
  0x30f14001608004b105a1c883840817ed9002550802c080cbd7008d98805a08043e7001a748036230be800107b74b8002a0231cc003208016a9001040800c08012b90068188076a3fee401f2071c58008601e7640024035aa4000a081a1730007b08002080056500588480d0080cd510022a4811c1c895c00340800bb70124ec8018059ff400f278a4d80004080005902ecb08032023ccc002208016cf003f18801439bec0000408006ad118368805c080690d008300803c080017f01271880060268cc0018b0d73c000a08023d5003948808c86f5a000e20a17fc004a084111900008880b80803e09000d68827019e4c800c00745f800140808ab3000bb08060080013909e750801e02c7f4001623326800080809c490003e880540cb590036ab44224004a0a3798000a08019b5003f3c8050080107b0021f480600804b430015bc8036,
  0x8175130014d48022080018d2ffc2880200805db900b27880ba0815bb100033481fc080db1100140480d2056fe800ec08335110008f081a408018d7000e4882a608533bf00009481500805dc100e17c801008039dd003924801a0802e0700291880701b4818005608008c305075c8016362a9000020800727006ea48064077e4400260802ce1024fb8800a0e8e54006c08d8dc00061df4000024019c08005a0e1ec4002a080020b0260d08006179fc4003608000e908001a504d869010454053004bc08084f7000338803a08023350049bc80207add94006490b61c00921c61780324080092b010eb0807e0802e3705468c807207e9d000041122480018050658005a0800107080028d01a94d00420800565366d808006080102104b2dc804206dfb0008a19d7fc0002144ad8006608000c10251bc80581beacc0030080033502c784801e0807dcb00024080180c9e1000e6,
  0xb390d4004036bf9401500800be1184f5c81e0080026900792c8174080531d0073a480a2080d9430006608240080115f3e7f60800c08068ff0003188080080245f0848c880300800e3501ff288018706ca8001e08001af065014800a08406f70000a880420800035080083306489d00028e936000b408001990165f8806c08f45d70000208006038a9400820bf3d00008080fa250007c0804809228b7000010807e08007cf00b5cc8054cb34c40054080d181000d7c81120252c000e60c59fc1000004802e08032c9000e5880c2268364007e0943083000038800a8a92dc054837012c005e137c28001a153c0400d295a56000040821d79000d38801e46fefc0026080876b005b7080521a8d4c010e07ad9000180806ee300ada0800c0815e39000ac8800e0800f075d6c648072080079f040e58800c08010f10011308058db450000060800a2113986c808c0805209000314801888b9140078,
  0x80044910444c805806f624002a0800293a0999884748d018000c817bd30006c029e18001008c003b0000a8804a0872eff0000bc804c08006d9017a6c80320800823012ba880223418d4002a0800cf173df70800208021d7004bbc804802d65c00ae080026b04ffa0804240e2cc001e080013908002dd06aa61003a01eb94001a0801d71178138802a080611300957480160801d3900919880240807aed0007b080140803383009548805208000c50558fc8018080a6b50011ac80c201f43000880800d3d3236a0811c080076d016898832e080031304c58482ea080120d007768809c080008902ba80801c0657d800140810cd50003a0800c088c3e700009880cc0805aa3017ef080ba080fd55001244800415ef94005c080521f02209c80580801127044ab481820a6dfa3000008805e0c651c0032081685b000ab8800a0801b310207e48002d23070000c0801ddb003b78804c4b6c60006048b5e000120802987001a1c8008,
  0x80035f00ac40804008001910ff84080f65774640050080532302452480120804255000530800a0801e7119b03c807a0805a5b000698800608004d503b59c808a05ad78002a6f1d140012066a7000400801e2f005fd0801e0891673000024819a0801bd90a9000800c08001150aee18804e08fd12300002c803a0801fbb09ce2880fe73e4040256080239501f290809c06d638001a0391cc00ba65da10006c1767e8007208894df00001c801008030910008048002d94d10007c10a53802c0c502280178080055d2f821880f60e68d4013408017f3000cdc802808001cf76a2a4804a08000e3011330802a0808acb003fc480100800329687414803210aba8003c18f380005a02f0e4001608003b32e07a0802a0802239026544806c08048e5015ffc82880800c41009894805a08004fd113190800e0809a610057a480b408000e30a0594c040080090706dee48002080042d00cc88801c081342d0003f08002,
  0x8018b3001f308016081816700066c803002cebc002008057af005594809064789c00ac04608c00360804b430142208014080071f02dbf8802437645000160c8e2c002008013c308797c801c0801273174d74802408005cb0d20848024080406703b4cc80f008016cf1fde2c819408006f7008b7c84de081dcc500028880080800ad900276880665ad70c004c080095500288c80a405193400fa2e30c8004e4f1e8c003e0e9e10001c0801ca30050e8801408000712678508016080352d00690c80180882a53000114805008002f501cc9c80480800a993c427c80ca0800829007110802a092f940072033af8000e22d11c0012090d06b000028801cb51dc0001a08033cb01af0c80060825a75000280807c0800fad04ddd88044123a0000c002d680008208012d1004ddc81e00aa4e402c008002e301fb14810608006a300537080b6080570b00653c810008011ab004b84816803387c001a,
  0x282cf4001e022cf0001e42f9ec0016080097100dd88801e080169f00f7a4803608000f1025560808405c41800962f169c01560808509000e40804e083682900021c80021e3460000a11703c0020080e58b00016c800602c9c0007c0801a3f004a5880541a6fa000ec0815aa5000518814e08886ed0000fc853608081a70037c0803a08b7b8700003c80080800fad070f348072080478700b858801c08001eb3a8720800801c870018a0800223080051b00c30d00060809bf9000d50801e03a164000c02ae04008c08002e30800397007275004e089f32f000098801008000df0800283046d59001a0801bd7007db4800c88573c004e0800ef902972080eacddc0c00760805527001020802a0209dc00060804f630047408062a9e06400a2091035d000028804e08f10f700001c848a080003508001a519e76901520922e9300002c8036093e53b000038803402f97000421a1e0400c2060398004c08004450035708110,
  0x8000c50800337018d2900520245f40012080f6eb0018908018080016f1232a08024080012500f4f880cc080095f0020408026085518300008c8030c3ed7c000c080052f08f584839008001750180a481f60859b0002684526c000cc7066c004608021af0009008024080258d025b4880e608006a301084c800408011a10201b480180556440006161e9800a404fca0001e8d2c0c002408060730188a48082325ab800500804ec100b3c8801058d1a8003c4538a0001e0800185016044805a125610008608004c70145048094080661d0234fc826008070cf0001f4802a04a8e8003408003c700a8008006b6f6ac009608017e1003a98800e080406d003cbc800a57f798010406421005460e1674000408013eb393ffc8042120288009c08001e7015540809e2d4e44000a0bd3f0008c314248001e08006857b96f4800408082610020ac80060800d4f001e18800e,
  0x8017c90046a88400080094d002d1880c687ae9c006c080062f338e2c8020080020b0247fc804e46fbf8003c0806b0f006050802a061bd40004080018597b0fc8042080bd67004650800c08020e30007388092080b44300059c818c08016b50028ac8112149ec8003e46922c00701851240008081834100017c800a0251e8009808008e93c1628803a03258c02ba080205101b2c083340809d61001038808c37abc0002e125cac001e0800fd32275088006043b84008c0976e4002a0a17f9f000010801e04241c003c1d67ec0030080026508002ef036165007c8daca4008a0f0cf0003008001d306c1b0835008297670004f080482e0180001e42ea140052080243d0c4b6080062954940036274608005c080ba07004d5081c213f964025e0769d0014e10b4d4006c15d1c4002a08029d5006678801408000fb08007e1014fc10024080f5170002088030,
  0x1753bc004a0a4230001e273d94001014d09c003801a1c400580824b0f0001ec80120800773002df0801e2522f4000e0803cc7012f58803c6c8de00004033c180188028348019e080145900de7480a608303e90003c0800e08010c100c53c8004080059300c99c8126080083f37ffb080320813d57003bd4801c080184900227480300fa59c008c080a5df0007f4826e1469a001940820d25000178819e3bbb14003407e39c00120807cd5000450801e035c7c0024080052f061c2c8014a4011c000a080025106cd5080ce0802239002c9c807c08017f5044cac8054080013901545c80020a0910003c6c392800161333bc001409a9cc01a20808ff90090608062d3dd34000448a3a4000c080122912b85c805408006c5042bdc805008083dd0012c480641d9c0400d4080e1290079048036a1b9480010080457f031f3881386f316800b0,
  0x4501ec001a08010e70e3bc0800408045ef0007688042080082916a97c801433eec400400c9a4400440800af100245c80a0080009701a3f480660801763003498809e080179b001eec80160802ae3000750803008072110008d08006d9e6fc001a100bb0004608008213f6e94807208020ed01278080960800c2500caa48014667ae4004008895c033c01ea8c033c08026270095dc803830847c00240872c970001cc80940800dbd04394480d4081124f004b8c8004080015100e51480720800251080040f00cd3900205cbb38000c1b5090005a082d6670004f4807001976400500cece4006003b18c00460800b5d25f710802c0804a7d0034d8800a76d9f40012060060002608000e908002c5044cb5000c08642a70000bc802a08030df0180b8805415cc8000ac04099800ea285cb4022a0802441035000813c083be450002e8832408004ff00e340828a080ddfb003a24801e0800fa30033108046,
  0x330ac011404b08c0016a48b78015e080063d12a004833a557d18019a0cd48c003408026810097a480362f028000380802c390b0f908022080011502052c80260817cf3001a80804c0806bdb0002e8800207763c002207f3e0001208008bd00654c80120800a1300dbd880480801c450018a880601f4ec8009c05d09000265ba0d40006080011502808880240b0c50002e020544001805d7d400b013e5840228214e5c0148080ce2f0030fc802c080130d0040cc80240dc154000a23433000021e2a7c00a60cab6000480800641019230801e08000fb0800329011f1d01160d5bf80004615de000c801c8b0002408003c702e32880220ab9cc0006154218007e08052970003b480c60801a35009c3081c40491c803e4080035f48bf20802208015c1008b5c804a37d66800cc03e6b00172080010f08003a901cadd000c,
  0x47f7c0062297fe000100806bbf0141c0801408151bd0001a88012080eb3100187c80480807e610122fc81b43dda9c00320800c11006e78804608084f1000ec4800c098536f00000c80b408020c503534c80920805e0700044880f6080247f001994825202dbc8001801fda8001006b568001e0801145010674804229f89800122e0f4400240803e1d000774801e3718e0002408019ed00f408805009b408024c08012530120a083e44639d8001808004fd028eb880700800047080004f26395900180800b2900e5c8800202f4a40064080035f03e094805490012c008c117e24004c08000474c5504805c080002506e87c80280807895002d0c803012305400a804ff2c005085c8ec0006410530005e08001c1009f848042029b50000608013df01449c801e05bf68004e08013451a7eac802a080028d00f61881100a023bd00000880ca0234840092081355900014081da,
  0x6f9a000160896c400264b39f8004604f9d4005050143c01cc08008cb00a1f48014285974045608006110073f082be080051702cd34802408000972160dc802208b0a97000048803808006f7001fd8801605571c01ac09ff8c0016087212700007880305003b8000e0782fc0052082ae8000e08002a1008c6c800408021c100a0d4802a0800c2504dd30803c31f9c80008148d38013e0800eed009ac48028081f2c100012c8080081258d000b0c803411ad8c0012103f50002a08005ad01467c8054143f640030080493700033c80380703ac00220806dc30044a0854e05b964000c39b4a4001cb2a03400180836c40026083a213000098800c08028810565a0801e03a36c001cbab4e4006c0801d5d00119481ac081e41b00007c83ca08050c9033ac8803c41a15000024e41d4000c1bdb5c003a080295d05dde0801e,
  0x703bc00360800af1006af88060ba697800e6c799f4004812cf1405e608863330000f0805c0801a3f00162880a62385b4002a0803b230028c8800e0adcec0042033388001c080003d080007f9021c1005a9de7ec002008037df0017d4806419b66c000c08001a50cfccc80200800a7f0173ec802e4672b000680d9780008a0800a976684a480c6080098f001720803c0804643022268802a03f8fc006a08001c905e2c0801a08000f102cfa480f4080f7550002c48048023dfc0062080c99d004df080540adfc800ac080075500f5d082cc080031d080036d006fb901de06351c01da065e98018c0b3190003c1963f800140a5a90000c0800c2f134e5880be08005f301bf6c800e2862e0005a1873ac000a0800a9300286880140802e7f009710806a0811179004ac4801808ba640044080040715866c802a705ef0003c0800e95060e38803a08030df067cbc8062,
  0x1b5f8000c080013900ebd0808215c39c00082d4de400280802fed00e6dc802c0f24ec0024080dcbd00088480b202be7800200296f80052082b57d00018c80840805b1900183c806c08027b304efe481b608211b1000bb881920800233080064100dfbd005a0800e2105bd408012080af750007bc806e531740006c08006cd0344d880480800a630169b880524766c40008244294000c60a9f4001e080151f0af8d080060801b3b00b1c480788ed78c011e294c48007408000e367ba1080d0081d0f3001230800e080480b00093480e408038dd019244814286a5e8009c08061cd002970803e1edd2c00a80808d85002fec8214080021d02ab3480020816b1f002c0881c8080183b1daf5880240802cef015460804c08008f9010e7880180813c87000108803c0731a000301dca00001a08004eb4e6e6c80348c0d0c01220425e0003c2a4ec800160798cc00060808285002d908096,
  0x8005c9032e7480840801ad702afb4808008000471b59a4800a2d3930006608005e7002e4480022fd56000540511e8011a0800a81686a8c809a08003711db8f080c202d374003c155b8400b40ba3d63000004819e1a4b50029408018550b1028817a13e50c00c6080010d080017b03a8590016080003d0800059195655004802229c003c1272cc003208000b30278508048983c6000241c0c28001c01b7200006a0c9ec001e080017f0094f8805402db10003e4b89e400700816e05001104801206ab30002c0625d8004c0fbf40005c0800649007718800c080003d07795080e20800ed500281480ae0800b7b050df083c87be2c00058032910003c339d98024e08c3c310000148052080098f032d1882880800ac10039a88008059938001e01e19400100801d7d0025d4801208000b301e2e8805a080090500dcec804406d5ec004805b0b40012,
  0x800335d9c560811608006490a6ef4800a08000ef08001f7122e21000608011c3332b8c80420807b8b012cf0823003fbb001cc080052f63319880b64e4874003a0806475001ab8802cb1cfe00108a142b0025c080038b0358c8800c080ba650027c0803c08d8b810000188008080013d096c98803402c31000080802e5701aec0800a080d48900579c804208dbe8f0000188084085f2000c212a2d40184538d640008c0f814000a081760300069080120801583034f2c802cbe5a84003c08ad92f000074802a0800239015da880420800a7b004eac8034080017b009c3c830006e064009e082b7770000808064080175d0013f880b408006a3019fb0805a265b6c004803cb040098ac24f4001e0800a7f0024a080d003ed00010e0e6334005a85f2f000080d6520000a028584000e53f1d0002e080057708cd3c801a080015b9cc6e08036080632f0023cc802a04a920000a,
  0xa4c218001c035370006c027948000c0800065a1ebc0804408013ff002008800a080341300c8dc80140802e39000eec8028b4657c00080c8be4001609fab0003208005d569c74c802208006b9004f98805a080a759003f24802449535400660800223080025f047a01008a02a8dc00b638c08000700335a0009207de4c010659fa3001a408023f300529880600801e170277f882c0080044502a448808e4a0d84029a08000293e2d588026084aa6b0000ac80340801eef12431480124c62c0004208148af00081c8026168850003c080327b0051e8800c0804f850006a0805a03f2740024080d757000334803608451ed0003888058080064d02b218803e0483f4002e026070005c207d780046025b54017c02020400281c21d400200800b5700af54800608015912e56088012080035f494d7c804234bc70003c0802b6f00420881c808b57ab0000288064,
  0x8a51c004ac501f8008408a12550000b0802808508330002a0801470d5e8002e08006070365c4800808078e50174148028972e4c0002085be8f000028809acd794c0008087f22b00003480fa05c70000300800b6f1afd6080180272d00068648e2000063c86cc00220800c5f446af080024f9264001e0fec900030080008b055df0801698c13c0078080011b012264806208004a3009370809c05f858012a0802b3f002bec8038080e4f5000314811e0803191001f088194080cf6d0003b080b80811147001800851e0800f59002c5c80dc0800fb503327c80080245cc000408001070fec4c800608000bf1cbb28802608014330834f4804283130800220859d5500006c800c08e631500003c80360806ff5001650800e06ba8c000a01b5a0002a0801fb5034fbc80502e525c000a08128e1000d98800e0801c73004004804008001511ee5a483da08011e714eb5880a80d5ff80048,
  0xde1400036ccfaac00160591d800264a9774000629d7d000701e5af00014086890f0000288012080137b05ef6c809c12c2b4001e08050a10069d0813c0801bd1001d88805a0800cfb08802c80080801a87001084802a048760006c080177b0089d880047866c0003e080026504e9f4805e71cbf801220800eed03930485a602a3880024ad93500004061e7800060800175022ca4806c53e7ac000c24b7240002081849f000338800a0800335107b2c80380800257008aec8028095ae4005c074284003a113238000608004190b0eec8024025ecc006815667400646b3bec0044080553d008dbc80460ed498003003b718004e2e952400de5459700002080041b0052048006080ecc30002e0801e080745d00cb3c8042026860015408001df036f788096080819b0004bc864a12884800906cc7780046,
  0x800a1fb9e3088002024c4c00a608072cb000eb8807e0635040024080042d02682c802008229eb000b44800c18e80c006008279dd000d84801e08191e1000500800c08012b52c7b188016befdc4000801aec4000c080098500b6ec806a0803b89026ac080ea0800301045f3c80e643072002ec113c28033e04eea4004608003c7006b40801a427d4400b40ca29f7000004803c08001cd6dca5c8042291ed8001c08011832a4f50800804be60005a08195c002803b31c00aa081fcff000c58806610c754008203d21800980f30880028080003d080006704c189002408005f3027e7080a8024060005c080125304daf88016071844000c1016dc001e0800a13003498803c5cd15000500f7cf000a601ba4405ac2118fc00067912e0002403e478005096d8c8003a08002e7005544811408002a511f214800c42ed840062,
  0x9b0ccb00000c8018148bcc003e080011509cc9880520825bfb00006c8002080046905dc208046080326f035a3c800e8af848004c08001070800373028b61007e0829afd0007bc80960800283052a5880480809a0f007c6881b0081ddbb0000a8816208005ab005d3c814c3a003400726414e8008a080102500418482fa272a8000760803901000a7480020807d450098b0800a080363b0328748068080071301213c80189162f4001ccd45ec001e263bf8003c4b627001580801b230009e08006982fc4000a0d05c0000e080588d00040c80300f29fc005808003c7307adc806c11eac4008623ed9001000800139013f50801e4ad99c0174acdc9402644e510c01704aea5c016c082e82b00024c80fe09e653f00001080463a4bbc0056020428003002b208009c263fc00006081caa50005e4803a0800b470015c08044080e02d002fa8800a998874001e,
  0x461a8002407cc90000c50a63800104379b8000c080006baeaec080300800e9b003420806e0801ddb0056bc803c0717340028080013308003e501d76d0248080089b02a57481ea080259f0c508880601351f800322dd2d4001e080099b2d09b8803c4f120003ac3976f8013808004430062e880c2024e84000a08012fd00e8e0803008002574e8ac0801e409e84001e070e78003e080214f0055548010287544002a08000df01a20880260ec2ac000a040038004e0803c5b003d5c804a06156800a009f1083000018802606fa54003c08002c500b20c80840c1fea900000483820801343076ae8806201e614032a08012712eac6080ba0b7ac09000004814e08001e7030870806e08005cf0048d4803608034190008f8803a73b75c005c02d0c4005805fab40030080abb90009e4800e0800449301ff080780800355217b80801e019c9c00460801da7021a3880a2,
  0xcf6480012080bd9d000444805a0814b850019b08098080e621001400806403a818010808004fd009438836c73299002e80801d990a36808014080013d0181e8801208957c001c14687400020800ed554a868801ccd4c40003e033b0c00840654ec00b80babf40048080d97300083481ce08157970017a0806008001af9827a0801a9c2a640018349684005441046400120e15f00004080c8110001f8806805c5280022102384000846ea24000c0cc8ec00dc08010f1003c0c808a080ca090001e08020080152519dc208010080018d08004250276c100240830aaf00046880380800f4f001d38803c08025f9012c50802a07fd0c00427fe77800b808006650b404880b60469f40028117e1c00926a8998005a0255940198023224007c04e68402c60800bdd00308081ba608ab40114080065b0041dc801e69c2880068,
  0x8286e1000870800208008c300df3c802a080085d0256b8801e01e59c00460803cdd0198f080961d89ec003005b61400440800bb7060d24807803d3c4003c144e0c00b208ae88100003082be082c09300056480ae080f293000b58802c0800a9368fbc081a406e1e801a4080030111a05081fe0800e2f04068480604d6a1c0030070bc40042755090002e08017230029c4805402f0f4001a9d2148009a135bac000e080305909c178801e080ae050004fc80100da3dc00240802d8900744c801208002bd2dda40803204933c01c00479dc001e08001f7018ba080720393cc001e080028d05ca00807213a00404320800f5912802882580801f3902c05880020818d5b0025f4809c08008ad07399c804008796c000e08057a100f790802409be48001e0800409004a84804e08000672b0df0803a0801025001e3c80080b00b4008408000e329f234801e7bc6b800a0,
  0x8013af0014bc81722a4098025293665400ce0807a110045088060080057706e96880e2441204001808013bb00561c801a68b370000408015490053b88042080327701f11c8002080069d00a760802403017800340801da5033db080322331c40046080000d16f800803e0a36dc02880805cdd0007948264080027700fa6c803421f15c003cbc225400060800b9301824080320a59ec001608009050750f0801a0800347080061100790d008e0800061080031d1339e1014cac13c800e20209dc0092161ba0004c08017e920f238801e09504c003cb6f094006c0813c39003564825a0803cdf02f7888070143a18007408a43e7000040801e0e65c4002830c894001a080085f418400808201fe54007e18f600000c1cb7c800560802f7500acfc80cc0819f030000bc80d0110904041408001e704cc74800e385ac0001e0807fc9000a0c807008004190061bc805a,
  0x84768c001208006a101044080b4080183500bd78807861f8d800b0028ee8015c3f68b001ea0805a4d021ce4801a08139670000b886360800eb90016b4800a080375d00a90880060a2edc00300800329060dd4800c0ab207f00000c8036080008b067a588048080c4f7000258807a08023450707a4803008046010004c4804e04a488000c080153d0643c0803a01b4440006027e4000380800c736b3d70800a028b54001e08001af0d1880800c020c58000c02d21000080807703003a4081ae1f8c6c00f2080159702480080880908d0001e08006fb0af884802a9bd8a000260df28c00220802ddf017c1080923af174001e08000434c8970800c04c76800280807eeb00604880307b72a8019a4c861400227872f0001408007cd225b1881202ed60800be084ec40008080440b000fdc803c15adec004031256401d40838dad00011480b0,
  0x574d0004c463fc800380e9b5800040800641023ca0802a480c9c00d4ce6d7c010208018b3000e60805e01edec001208898000241dfe3800060802f2709e634800e08045c700e75080540800e2f04a1e880a80800af111c03880e4080041b005390821608026650215cc8318080091d9c99d4805e0800cbb1f50a88006080118d2aa4ac80080800a750056e480422d82a800280440b8002a08008db09cc8480d414696c00523ce9280006119ff40026080d873002570804046a490004e08002410bf34c805a0800c950acf808230080112700212080d25eed0401f8d9aad40024080637f007e7c80b4c8a154003438e4dc00780805d4f005ff4803208013ff0126e08010066f00000c18ac68002c08175d50000b0803a7faff40008080003d07600c803605ca20005e08004e100408c803608001cf080041b00d3c9002abe1d6c002421f96c003c,
  0x80052f5d6420804a080b3f90002ec818c01a28402e688972800440803feb005aa080700800679004080800603a11c002a026ca000020800443bd75ac808437584400465117b800600a5d98002c085c2090000d0800a08002f5b14a9480067f48b0004e080029316674c802c08533a700034481ba0808f2d0090a880800800683005d388198080c17b00192882880a76223000008800a080138701c7c480500922040004cdeb94000c1043f4002c0800a5702aa9c802a08008f5055a7882a610a8b4021410ee4c00080800b110121f4800a255810003c08005ab00c048802002267800340521d0008a2d8a84002a09a93800480e5518000e080340f0102748010603bac00089a25740064083ddf90001d48024030234011402411400543c770400244344cc001e081129900154880ae08114d30007a4803808304ff00048480c6,
  0x80371b07969880200800a759b5618803a0a9cbc000617f058009c081aec9001c208014090a1eb00002880a0292368008608056ff007534803a08001e700d5a8802a13f5540032080007f08000c703c7c100460681e4017a080022da7b14082960800ef9074944805a19e320001838647002220800dc946cdd48076080094d371e8080c6080003d3412148098157f9c005a0803df300cbb0804608041770017c4804e08053fb00061880800800377a4d7488090230bd800ca2cde340054a3e89400200802cad00094c801e021bb0005808000c7080010741dae1029a080582d002d9c806c0800265078024803e0802921082dc8805808004cd58c9c880b40a7340005c032fa800541359a000060800e2706500c800643cdf800b20800cb3001a6481581daa3c02f40804bd901a4c480660811bfd002080800a0d6344002a0801feb001998808c0c1d00002808002c5320e508012577b3c0096,
  0xe2680000e030ecc002827915c00800800df301811c827c08003a1080059f00872d005a08001cd463948807e080263b00136480223436c800860803c01001354803008013eb18e00c80a00800f6b0052bc801e0809f370021c08012080010f080038b05dc55005608013af036eb0807c0823bb70009a88126080452b002b2c817a0dd65800ea07c8840038080df4b0022c4801c0a14240048084c9c00020ea4a8001e08179bf00068c807008068870006fc8080080c95f0036048114082100d000ae483300299ec02520804423005fe0800608ed15b00002c801808cccb500001c80180821029000664801c193764003261e158003406fa50003c160638002a081f5e300009c80061be56800aa080413b00321481f2bc5b20000c045358001c08000ef170790803e08000c768c5f48058080004f080006d0f20dd004809027c003608007db05cbc8804208031910662c480300800071066ec4807e08034130161288018,
  0x822c7500007880aa5beb2c00e80800b65009cfc806e07fa68047a0803db5002ccc83423e5000001e20f90c005808009a900d41c800c422c1c002009d144001e08002e308004a300bd8100040811593000a9880a4207e9000120801b3107402c801c10fddc000e080468004c08a3009000060800c080009708000a7025879002c08378910000d0804e080159700d2a4800aa94d00000608002ef17c43c8006080341b0016c880261069340082081222f002c58801a48cd7c002e0801a2d0044b881020800c6d01c11c812e08024c501e748808a08060bb00275c80b23c5eb0003e51805c000c080062305bdcc801c080184900243c800c24654c00123d384800ec0800b8d00503080ca06c1ec00d408338770000bc8190019a4c003e08086ef0042c8802e08fba4300003c80905283e4006c080134f004e2480f223044001780804c79002fd0802610f87c004801d3e400fa,
  0x803b530007ec80681ab76c001642e9100002080d67b0035ec808808001bb011e14804a4653c8003a0800d79002454801808013d91afd0c80380800449b7e0e481f60801ead160ea8802a0adeec00300805dfd0003cc8020720784001207de300082080017fd2993c819a080462501d1e8801608020ab045c24804a080643900068880100813d470000d880e629744c00ae19dc3000280800175033d80801401d818000440f1d000060808981001134801a08010f1016c7080280800e5912384082226b349c04d610165000220664bc0030080b2c3002724802c12542c00100800623002544806e641b5800ea08012df42ac4c801e14562802ac080164f000d90800a0898e9d00009c801e05c9a0006e0e3584002a10f6d00022080319901c62c801a081e8b300057880ea080619100065c801e027db8003a080e35700039c8042080046301af1080c0d91f70003c,
  0x80094d0651a8803c080159103f84080723e765400b40803d9701d61c80080800dd5010154801208065ad0058c0802814a2d00054974c8800620becfc000a079b9000141047e8006008000b503c2488006159f4400e445bf7400be0c8ec8000808037a900048880161b31140012080263b000ca8801e08032e90062ac808434dacc01dc08044fb0031e480c4082a8a100051c834408063770085fc80280401dc0068081a95700095c80f408010f300260480c0080bf0b0015cc805c03c184000608107fb001700802e99984c0006944d780066042f6c002084874c012006f86c01c80810c6900374c803608045d90352d0802408009f70404d88036080188f0027ac801c080006dc8eefc807808005571508c4801401fc84003c0804243019f6480ee08000c5017e388018082e943000228804e0f40ec00180862d650001d480620800eb10056a885ac833da0000a,
  0x800a9f00267480c42ebedc0024080025f0800773008c65002a07b9d8002008000e301f528801c141e4000480804bd900ce708044071a0800340801ad70129c0800e080325d00711480cc080217d0039ec80769470a0014a567d2c003e2030b006be08001a5080035501f8fd003808000430800359122b6500100b09dc004a01e7100018080175d251bc0801e081469900046480420801d41080d80800a504edc00424bab1800300f84d8000e0800fa3078844801689b44000420800b231498448008080502900ddfc8006080151f022ca0801e08d33b100002c809c03758c003c01df2400221bbaf000387800002732d5ac00408002575f72b88018bf6fb8003804121800cc038e40004c080219500ef58800e09d52c0040043b54010a738328002401d23007c0081763b0001508002080011904a7f4801c0803ee7000e7c806097166400680231640016,
  0x8040f9001b20802a080003d0c6124801808f0d8b00004480460878b870000308068b25400002e01fa1c01460801079040c1880a208009ef12df648024b5cae4006a08002bd1cbe58809057706800480800b5d00df98808a080024100a47c81a608032170021988534080792500d04080d008423190001e080140e337800700801cc900b0e8802408730990001b08020acd7d00072080148d283b34805486d434003403f444002608002bd26d170804c397908005408000a734ddf080480801933000f00804e174ffc001a0ead10006a1c9bfc000c071cac0060505b2400aa0912e2b000010861e68f95401aa08000a308002cf03c0a1009613cff40034080183b033dbc800608114b900360080240198a8001a147094006419f6a400126bb9680002080141b00b93c80160804a6b008cb8802a45eeec00da0294e0000a1a6cdc001e08004c70a2090801a,
  0x80877700066c804a08003a91f37d8830c08081430003b0836c64ac7800460800b2d005454801a08006fb00800880a00800503005b0880180800061514ba880180654a800423dbd44001a0816207000a6080220afe3c0084080005304b384801808080ff00e6348006040b78006e09674c10000148028080011b0132cc80542546dc00060825211000078803c080118300870080a80ea690001e08001c96364448038083da210004f4802e1cba3800120809cfd00216c8024080149f001404801e081580f00300080380806949002f30808a0800175066bcc800c0801025027ca4808e053f58026408005d5002b80803223f57c0040080051500359480723f46380042080108500e2d4805c0dff8402bc080014b4708ec80960a5e880284c0b5d0007c0803379074988801a1ceb9c0022066d20002044552000460e1d5c000c087fb290000cc80b4ce3c940002080099b007cf08018,
  0x80e557002314840e0858c0300009880521ec60c00020873c27000020804e0800853004f9c802808024b500263480489d692c016404f6cc006a0efc88003201ac9c006a080025f99ae3080120a8bf400561dfa80009408002659ac668801402e99000160d3164006001d1b4002a02ec50002434f30800a40626e0010605d92401861a017802a60800139080050900bd0d00020803749002cc8801805dbf80036519a24008e0246c00054080005305e75881aa0800aa9005acc80080801f1b02dc7c802a08981d30000e08004228bb8007a0804165000a648036c76be8007e0801c33010f7c800c49f25c003a07d550005a08bca4005442f4d400060d98780122080072764cc9c80de08016331c1ff8809c719d10000c01f888001e846aac00fa080095546f93880a2080019101cf8c8012080015d0104a08012,
  0x3ca38001a048d24009ad3d760001808002ef2c511080b008001a504829080b40803f8b0137f880661f697c00c03f614c009c0800097080013d47146500100801bef00f78c8032080206900dd208196609dd401ce6670f80026080149900ace4800cd7ed8400240800493531374800c031574000408001af00f5c48062083ead30001888178080303b000e2880900802b1300da58805c080080f01e9408262062bd4001808013c300791480540813d0b000444809c08000bf082fa481a60801cf9130a60805a08643ff00006480120802e8505904880180804e1d0022b8802a2910dc00b201a8e000f60801c2d0339e48264082ba830007bc800228e208000608001bb080036d01abdd0006086070f0002908090084a725000070805230555c00cc0800dd5005b5c80da02098000300218e0000a1ff20c002a0802327009e88801a8e519400700aa1cc005408001670800239067a05014008005cb051134818c,
  0x59de7c004a1988480042b64dc4000a080fe570001e08002080175d2243ec8024080017508005a701f2c500160c7f3800200cd77800d20801669001514837208182b1000920804c080040f0e12588014d809a00046080098f002ea480540210cc0024430b8400f80801181009884803c02c21c000402316c001408003fb06468480580800665006edc80124b5d18003e1d93a4003034fb8c00b808002ab13cc8c80aa5679e8008201d0640066147f180144080283d0023408014a6073800840801247105950801c0b0178004808002e725df28803c0802e3f02a210801e028f8c002a0800f5b007a40801a2803e4032208007450aae3880969514ec006e0800bc3179e40800408018d7016638801a0809343000e24803c064d5c0028060d740080066ed40016080018d014190825807eea001a4242a48002c08001e71a9cc0807c,
  0x21cd5c006209dcb8001017a7f80024080015b2917b081880829e9900062080461d49fc030228a890016e081aa53000dcc837208020b90a75d08058080181d17a36080840800061026fe8801e078e4c0012399d08001a0ce98400120968fef00002080121ea8ac003a098e5f30000188020087a881000028802808005270072d8804408000890740f080048515f800980800823082a98802e28da0c00365112300054073338000c080730300d8908048080035902baa08020ccc7a00058080009d1827f0808c08033cb00da78810608322e100018c845c01c6ec00e412506400964319a000f00289800132080130d02a0b480d20800371004578801a080d26100071c8012080051702ea20801808001a3059c50800c4738880058080380b0022f8800c080017f080067f00e85100560805135007544802a83a730002a44f38400b408082450004b48006080059f025be880be,
  0x801231032cc083a00800f31019500800cd7fda8002603e7ec003001978c00340802a9d005b2c806208000830598708048080bd9b001180807208031c70493dc80360daff0007e45bbdc004c080fd0d00030c8228080014b01e8f481b841281c004e21bec000d6080006d0581ac800808058d30015d4802a08f86890000108004080258d0266e8800e080384b00182c80583d089c000c080114701ec9c8056620c18004c0800199064b008018567bd0003207708c0060080170f0348ac831204ab78005a08086210011e485620833233000330808c08053e9018848800608032b70010c4802803dac4004e17ee00002415e4a800066c909c003080e824006208000530594e8800c084bd630000708006032344003c2b1ddc001e1d2070001008006a301bf90800e080980b00349c8088d2228c000e081c4a50008088004080047f3653408002080169f00100c8010,
  0x8005c9007f4486fe080094fbeff0081cc0801f75041208804a10211c004008023f300b31c802408012bf002dcc801a080064d047a68801c01b2a0000e0905cc005808002cf0a8ffc80e408a0bad0000248038080023b316d3c801e0d7c60001208008db0d6e04803c08003fd1f3e1c800a042390000208196f30000d4806c081ecb30001dc801c0803e090008348030080184904ff8c8032a90fe80048907f1800400a2a380008080a00d000bf88016255fb40014024afc0064019fec010e0875991000180848208cee4040c08080230019a4804202d5a0001408003f1144e48807cda0c4000360803ee1000ccc800c3ac71c003c080088306129c805c0800e9b002e9c80241250a40006cfd018001e5d57bc003c03407c005e080061138a5e8800c08008a50c5df0802c14c578001c33222000a8080004f080007f4f4d9100d274151c004e080025708003cb01b3310068,
  0x4181e80068080e72f0007d8804601abd40006080026b08004c7014df10024080061f05fa18804208003ad005c94800e08005ad6827f8802e0800151126b648062080025708664880ac1d8e90022495d668002a083a2bb00067c80523208b0009213d984038a0800dd50029f88064080015b03c6f08018080b3810002a0803c1d4618006008063eb001128802608041f30092d48010244b84003608011a10135f080780800dc70173a08006080094900e9948068988e8c003a33e3700054080a855000978803c03d2300042080585d00030c803e0806c550004f0800602eb7c00168459b800b65b45f400d80800d21039f8c80de080109d1540a08138080096b0069b08016080018511679c805a0803aeb000f90802408003c7012a98805020285800900802ae30030c88096022d9c01200807c1b003f74803a080047f00403880180800d4f001368801208001f7067164800c05730c00360802b4f009390802a,
  0x16e000005c08002efa13f38806608211bd00031c80160800f7f01b930801a096e240012080229d0055888006082c71f000c1480420879880054be1740003c0d7158002403d40000660800eb72294fc80be1fe19800849a647000143cf3b80010386aa800aa084e8dd00008c823208003d7007d7081d63986b4010202d500000a080067fc1c35c80c65c8fe00042080428300051c8050081169500077c80040800283048b4c832002e96c0010080035f8bc9a48018080227500de0c802c083f50b0002a4800c0cf254009c0801613001ff4802a16694800780805aa3001b88802808173750000d8804e08011d10371f4801284ddb8003c0825b470007b0806e08020630023e4811201f890017073073001a20839a4b000054815e080501b00aa3081420803509000ec4806646b0000030408120004a1ca0740186080d4590004008090081d3f50004a08064,
  0xad03400864fd1a0004c2071c8002004811800eecb9a6c00f00800ef9026e44808a04b3d8004208336230004d4803cb8e03c000e080001708001cf19d1a1407e080c61300629c80040804d050010d48032080010f011608808404d35000f43a165800380806727013088801e080999100071c806605a5b000281fa1c002420802cef028244843c08003d72c049c801443ca5400300800c5b029a74802e636ea0000e0846bcd000134809c0817fad0000ac80100829b0700006c806c7513440030081424b000a1480208d04ac00343f1d7c013a24a80800cc026f80004c1b9df8005a0803bb900e184805c23a76c0084080a91300065c8034080507700174c81d40569f40020080010708001511e3b3d0046080010f5bd6e880bc08002dd3fdfa0802808016e50c6990811008000950194f0808808000e5063ba081f224920401920802c2304e40880c00807f190060d8818c,
  0x7decec00021a9e18007801f7080150080335b00d86880120c947d900000486fa2f4060001818000070800059507271000208003ad0a639c80040fa7f400260811401000d788042122edc00645abba4004a0800a390592a880466c11c400080800d3d412e2c8094080211300072c80ae0802405001f98803808140830039b8805201a4b40014399a0400160801cb7165f9080ba08013670147cc8050027694002408141b900068c801e080d04b000bc88046080187d1338548116080032b04e9e0800c390cb8000408001fd028d408096248e8c000e128a98006617fd5c000a08002ab00a42880aa026aa4005ea787e8006805a65800462501c4005c080090701459c80223df170055a085fc9f000034801e0803daf0133c080220800bfb0f4d3480060801ae3019c50801a09e8c400104090d4000e0800067080038f02a681001e0923dd5000034800a080020b0083d08042,
  0x4623c0002100000d8a2780802a0ac0340034080041900da1c8074084b6bb00008c806420a7740282080044faee2b08122b8e2ec002408030fd00791c80881e2fac00e008001c9024b3c80060d2f98004608128390019bc807e0f2ee0006c08016f7047e98800e1416a400124b7aa800360801ebb006a24802808039cd0070ec800eb4169000d219fe1c002e0940b001080801a69038160834808004a3006570800c080085f1ec198803c08000d339c600800e023dbc01cc0a08b40266081ac0f000880804808000a7024d10802208004c745954c802451b88c004e071658000c0800ae72472f080200805e730003108048744f20005e3daa3c007408007275ba9ec804608107470001b0802c01e7880046084468f00042c803e084a62f00005080220814ca70011ac802c158a6400483094040018080f3670005ec8042081b7cd000eb08048080ab4d0010a0800a,
  0x800ae50441c481f8083e54004205c1e80004032310001237c3a4002403df140038080be79000f94800a04a5200012080058f196d64809c0800713002244800610fe180090715de800200d5638040608000c1023fdc802008003f1080042d00e2c5000a0800581156c48800c080260500f6608014b157b8001008012530696188012080c01900114c801e419c5800020800d0130c49c803a080e675000480801e7a985c0050077f6c002e080018503cc7880680c62080196080035516cd7c825401b74c014e0802a8b079f3881400804997004a98805808013810373c880560468c401aa2d53c8006004e818003c08083d5000460816c08120e9001ed88044080017b0c6dc080101628a0000207e4dc003a0840abd000198801e09b694000e0800dcd0037d0800a081394f001a348012080280d044598802a3a3e9c02b443393c013c04b7440030,
  0x6a1b44007a0811d650000c880120801139038d648046080cc41003c18802c08936fb0000808046089fac004e038ec8002a08000df049d3480203d0bec005804389c0092087e3d1000170804808006f10731e08018080b3450047b080240804283044ae8810201ac14003c63fcec000a080009708000ef074d79000e4d85bc00640806b930006b48080089bc5f00008c80e40bb4ba700000480dc5155d4027808157670021ac80460802615005988808068bd68008808001e7035c58804a1bcd7c00520802bf9008d9080aa0639ac024412753c000e08001cd50bd188010081c08b000168801e08002cf0b598c80720802cef0008b8800e27e99c00ea2bdcc800780801105039ea8803c8d76a0002e0def0c010e025f68006808082b10012f88010c253c8001a08063c500052c801808007e119045480820805ae5010e90803802836000c604b7f400f608055b1001dc881ce,
  0x26b50003e2731fc00d2080006108000c70254910022080019101140c807e107250001e10020c01628f781000ea1f937400fc196d4c00500800dab00779c80480800c6d00a5c4804e30d298000c06f3e00030080023902a800800a0800335080b748002080208906a3e8803c042050001c08013571981388078050208020ab5de14021208572db00007081de73d6c4000e080637f00c988801c08038c5022e0080e408001b102cad88020031288005a0801c3300b23c810605560800683f17a8004208013f3087ac4803c0800cbb031e4c805a08002690c4958804004e648014008037d5077c48809c08000b304bf80804001f200001e11ec2c000e0807d590005088010080966500046880540803eb90004e0806016b120002c0b5edcf000008803a080004908000e30f468d002c080ce0b0057ac807e0805179017200802a08000e50126dc84a2a5d1580264080120d36f4208012,
  0x86c35b0000d88024026f40002aca6ee4005a0bdfd8001e08029e9000d5c80aa080014b08005d50142a901bc080018d5a3350819e0803a2b00106c80ca081f3810001e0800254325c00160800fd90cad708030115950006e0800851004bac807608001613dd08880080800ab505ac988010080016f09aed8803803e55800a005c238008a086e72900006c801808007e15379b480600801307000d2c800e08247f100008880580800151022a888144080089b05e7d08290089f300018035180000a08005270144cc8032080975d000508800a080228509c1ec803209d52ad000010824a0db4d4001e2a6840000273def400124165b8004653369403c88c901400060800c894fb850800608000678479848058080333502b89c805608001df080056501a7c90010080ff65001ab8803e25235c002a080109d00bd5880180801cb7002ab8800a0805c75004f5c8036041418008c08001cf00af7080609091300190,
  0x39f6c000120244a400321ac0d80004080244d060030801465108800880800409004938805c0800d21073640801c08001a3073b48803e080bb6900026c800c03247c004e08859db000028800c0800175019840802a080015b080079f00d85d000408001cd080038f00f90d003e080018d00d5e8800c0806a2b0002b0802404fc5800822d7e3c001a1fa6f0026a0c202f9000004813e08023bf05ca8084c2a976cc00780800a6100507480cc08034a5002194801c080015b112164805073ae4c001611dbd00078082e9c100018080060805789019cd4800c04610400961ffef0004808021c1001ce08048100006d0fbb5080180806dc1001320801e080169705aaa4803608587630001c880060801e2505e0d48014080673100e74c802e05d8e8002608003fd00721c804608aff000a8080046923c5808008080246b011c5080280adb20000c080c63500034880181879980018080032b00fb28801808009599bd3d88078,
  0x80033d13d3d0801a081b59300020c80060801093001bd080ea08181a90000f4806a080586d00697880ae05502c00540800d2101aa9c8024092d840042150018000c080002f080005905a66100200801c3d0170e0804e332a1c003a08003a9019d70800c02cec80006631d1c00020b8f8800121c9144005a0817015000a30801608002dd080040901de5d002609eb48003c08c355300002080e208069bb00162c83260800af11496f085a021601000303fbff00004080148d0f0108802ac5c7fc000e23cd68003408020fb01db5080020801979001b8c802801d1840012080006b065ec8801e355e6c00260819d270006d08016039684004e0e0a4800508261780016080145931bc6c80d4080229d0298fc80300800bc3027bb4803c14c2c40040080184d00df8c80fe08411cd00020081183ea93001aa0975c3f00002480240569dc046e08000650535f8816e45a4ac001e,
  0x80098511f634800e0802267000a90806413dfb80018080017f22d868800e47da94005203a038001a080f96d000e74800a080038b00b310800e0831f610001e481005faf3c0084042bf4000c534744000e029708013605db940114a5cc8400e404f8b4011a080bb9700136883441d7220008e1e0d140198384bf400780803d33001dc4800223a3a000300800b6f035c0080122e1f0c0084728cec00180800d0f00551c807c08026830009fc803ebcc9b0007c080128f00d7e8803c0ad0400042a4ccac000e082661b0000e08036080305500262480100472ec0014c6b0b4004072398400020801bef01c318800c1c88f0006c0ea03800300b43f6f000008807e10684c0028080683f00039c80c6080d9b5000840801a0253fc014408164390000d4876c0802d6103f20480560800649052e80800a0800445003d8c801e,
  0x61be800dc080006709e34080020804273005e1c801e08022ed0311808016080082947066480260806c5f00461880640802333009cc0803e099a040018080143b010e7c80520817e390002d0802c06e908004c0800cb50cc600846a01b9a402320801d750354d8801e0800b93291d2c802608023530f51408012538ccc002a0814c590000c880700801e8f01def880080fb5b800040800107080056500e8b1000e0e5bf40024080618700d24c8010036a74004ad4345800180802065002098800608003731f559c804008000590800599062d3d00600214d400b00800bf500ee34803c083542500035c8096080044f09dcd8803408002ab137d90807a0399640004021aec001e0801915030ac880540cb910015208071cb00067c848a15cb2801b80800e1d1081e880f6032bdc007e0804c7900392080760824bf500042c80560d0208003c7f50b000280804393000d80801a080015d01e70c800a08006170041888006,
  0x8070bb000d48819e17c1bc0202080091d0c10f88036080156703c3248044081b26b0001f4803c08000530c51d48082080a5c50033188086080215b0143e4802808011a700258c802408006cd212334802608004c105f55880060a0984009408004bd031d04821e0801cf3004dd882940847b8d0001d0808202652c003840b3d4001c080b947006e048020080c9e30012d4806c080075700cd24801608020290da16080140b4988001c080005308000ad4740c1009c08011f5016428800680703c002a1974a8002a7ed4dc002c49543c0022080009dbdfe88801408006f10067f0803c08062dd0003b880a80205580028080049308007ed004a890014080198119627080a008017c9034350814408002c5038cb885ee08149e9001ac48030080028dd9d154802608062d700100080540482f8001202b5d400220800b65002e50805408001cf01ec18825a088a70d0000dc803665ecb8003a0800a57053a9c805c6afc9c003a080071f77aca88008,
  0x804091000b6c8016080002945a03880b408051e30002d0801220000075fac3c800c080114702b85480625ca6b0031c0199f8024005a8e8001409d850001808000df5d77c0801808004b145955080180802b690c302083700802cff0013808038057c70001e0c66dc00160806c830065b8801e372fe400083c63bc005a08021c100071880a208007cd00f1cc801e078488007608003f1a88c04806802764c000678eb60000a0801ebb065cf480aa883568004671c7fc00c24a2c7800c608024c5003ee48096080110b02c0b0800408013eb0b8f0880ba355b24001e0805f33002e68802a0809ff500093c80082dc92c005808061c90020f4801e089a18008cd210f000780b5ba0019c0ab2e802ba02af740018080361100c1b4802e0802a2f01dc8880541cf140001408014e705b6188030080119b00cff880040800067080006b0ff7b1001406f5080060,
  0x1056bc0012080716901dbd88006088b10300002c80ba07307800280800f2902d1688068086fc8001016b228002a01b9b4001e7d65c8005009cf1a7000008801e080017f08005b301757d00060800c91007e10800c08000d321fb38800c02a460000a0800053d7de6480080968840072081092b000448805a0800779297814801e086c0fb00003880720802e0100a6e480188aea5c00125c9450002a08003fb09a5bc803445966c013208004d524ced080c877b28002200803445000cc085640801069005fb880240800191042db0800c1499b8004e080006104ceb4802608675000100800bb90021908008067600003c05faf8000c0800f0d02b8108060431570002802d96000260a4b8400960804633001208803603240400520801ca3000a088024763b30000808033b901d180801840ecd0002409cd30f000008802a080006d04b5b4808a8b2260001e,
  0x4fd854004c54e0dc0012080349d000df8803c08001991e93c08006081be29000234800c0758dc002608003b301d2d0802a08018fd00e98480184ba18c0058080c09b00039c802a080267b0005e8801808012470581b880180803ad500121880420803d9d00d194804808bee7f00003c80aa0534800046080013d00ec04814a0e4de002c01530a0041a0800c77006e84807289f24801ae2e568400360802239001500800cc4d89800080aabe8001c08004b19fa5608014a404e8004e08238fd0000ac80160800013080014bade171000c08017cb016ab8801e0998ac0002080652f00cc5880600805789000578800a04ffec003e0800727001f288028aea84800120800ffb5460b48050082cccb00008c8004a280c400a43be7cc00c4d6632c012c0800551028c74877408618fd00015c807802fe8c003eb67a3000065d695c0004080110b0037d480060800595015db08032,
  0x8007b50e7694803c748f9c00222111580012d8261c003008070c7004bb4804e0838a9b00004880c80825c130003c88084080011b039cb080700800757006870800210852c004e0806539000ad0801e08005170063a4806601b5c8018a0821bad0011ac80660803d9100151880a2037b6c005004b56c002e08000b301f4e88048080151734f5a8804e08565f1000054813a156088034008007610143b8800eb16c74004801d27c005e5d600000084f0c3000280800bdd18efa080f2279f640108080568d007484809c080166f2676ac802e203a7800301c4e9800362eebac00c608054b30003c082ba90640c0096080078b02066080340642a800121b45fc002a08009f7006540800e08511f10000ac800a0870c5d000030804208001850813e4805494cddc029c08009710068cc801c08009eb00452480080261a40066080b4bf000208800a080ecc90014648008,
  0x627b58006808004631f36a8804808c8317000038801e5aedd400040802e07001524806002751c004e080051508006cd0035b9000208015cd0b6ccc80460801421023508805008014b10728d88024080004f068fb08054032698006008001a540e81880280802b270c5148803e08000c521ac6c802a08043800f40803277000ea0818608000bf08001bb013b0d05de0807e790014c88012080973700037c801092e5840006080001d137478c03e080642b0005bc801c080015d031d94806e08001190800827013ad9004008032b701309880240806d73000e10800e0332bc001808006c500dd0c8022055da000420801a3f09e33480540c9f3c000c6ca77c00d2080454904f3388006080022d275844800e01f43000227af064003e08012b9005ff080303862f00018082c00002a0806cc70003a480360802f81001c40801ead185403ee2d01f80132080003b080019909737502c60e0a3800cc2859e000400802ecd0070e0803e,
  0x8014b701db08802a0800e1d02f90481ce98fce8001401c2d0000601d22400820937e0005a0359040024137a84006c066b4c0080080047f72a09c802802d92400fe080fe8f000100801019fe60006e88a6e4002a0805683000c10800c02cff8001208009fd06121c81cc080862100020482546a423c01da461380008a0800e21072fec8036080009d34720080040e78e8001a02ecb4001c08d09c0032080442300cfe88142080122b01ab74818c08007f711699480200800137442f54813c08003a13952a48078080051704692c80eac7467000128aa32c002a05ad38007401d41004661e1d7c003297e980001c09098bf00001880f8084b980078080034700c5f880180eaa58001e0521740004080040f212de4801a080160707754080280d4d3000d80800047080064903e1c1017c1097f8019c306ff00024,
  0x84b83f0001f8806808029bf079f2880181c124800343558f0000608004e1003264803607d958006001dbc8018808004a900c7b8802ea1d48c02b808009ad008f64809e068aa00094080057701051885a80d9438000608001910b2ef480400800b9b004d7c8006065850004a0fbb4c00040806a91000eac800608009fd00175880502a8d38000c0cdcd001600800a310090f08008107de00018080016105ebd080060fde94000a08007c90103b0802c1707880054080022d50c5908172080029500ffcc8162080a2f70058f8832ca70810000a064ca4000e7011a0011298bfa4000208007cd11a83880ea0847c9b0002ec8060080413f00194c801e12ec1800060801df50bfb1c801e080199300cb20806608003594defc48070039a8c001e08032cf001488807e08003370063248048b8ce0c0050080d8ad00762480a04d4cb4000c038a9c0036,
  0x6796000723dac2c018a08008f9002628832c080337300725080460800257863f64831a1532300006019bdc000a0800cc7008730801a08095ad0002448030325c04003408001cd01881c805a110940008c081ed130003e88022080391d025e8480b4088dac0006045e70006c0800685019128800e080090599914c8024081a9a1000124802a0802da906d06080780800a8513939080460800043080017b092bbd0002a60160004603939c002608006535ba068801c08000830233d0803c08014710196f8801e080d5c7004a9480320800551003578806408a0f0002c0862b1b00005880c60800257080074f008c15077a08010f3079aa88030080103f0035d880b2020c4c0020080025903249480160806dc3002bf8806c0839847000270803c0800b7b004a288026080028316bf5c809a080166d008b9880a80804a0f012378803008001e752b7c88008050df8000a216c2400420c8f40000e0800b1b002a6480780800af3006754802e,
  0xc907810000048010080079f001f2c80540800191028a04804a0800727008878801e08317401080801327002aa4802a4a966801140be7300154080315d0487388210ac4c880002080222107284480660803a2b002f1880240802abb023bd080540800233007888807e080428300fb3c8156080010d8a0ca080705bed80000608015b5028254805a08003df02c640808608021c10079ac8016359388002608012b90161e4801cd385c400624972c0003c2fbd98000675bbdc005a56b17800be0805a8502544c815008442c04dc08097f70039c4802e027fd800c059bdb800560810237004b74804c0807fc90004d4802c0277b400040800dff00e97c803205fd100016026eec005a218a30005a08008db00456c801e08002d7016c80803008264f100006080380802c5700c3108010080092538631080140814a3500029880d20a5a5400221b49800098031f100018,
  0x800827019e1c803cd0583c002408032cf003d0480700800c0b2ed6f4801e08001158ec57880385bdcf800a00802665002a1883120804b2500162c822e21ebc800081ead48003c0814e2d000fa080ee0813d81000b4c8002086adef000140806c0803eef001d18802813ecd8012c0395400032080028d053e848036043f1000340803e230012d88006080217300d1c4801408010a54036fc8018035dc400300802c7700079c807e0800095094dd8803605ce1c00760801e4f00681081260801e2500785480140bf963700000480120b6e8fd000008804608012b320f6f480bc080224b001c3480ee09f6a8001409f89000f4024b2802608de0c801420809319002ab481e6cb4b280060080188f0157c880240801d3f000ff080500677f001841a1c48009c08004cf007950801402b2e80024080004f07a300802a01f904006606a46000104761c0000803d6f0007e,
  0x8055f3004704804e0801459388f80800c080017f7756c8801e0800d3d01bc9c801e63de90000e139ba4000a041040001e08b8e9b000054808a404370000c031d280032080014b090e44801008008c3070f4480140f4754005a01dc18009a0805da9001104801e0807633002da88024080005922f740802a0347ac001e6329d00060080021d00e850814408fc06b000048806606daac00600800829044c648032020918003a47085c003606eef80008023398005a5fd2b401c608bce5100001883aa1c9b8c00300802d3b06e2e4806608001a3aba4f8801008009350292f88036034f8c0038080c697000fa4809a2d085800500adf380024090c69100001080460cd914005c0802be70016e4808e0800fbb0042f082240802773037528801258c004005a05d650001005ba1000180b24a0001808096a9000510802a099b73100000c8014,
  0x6a4f4000202a2d80004080006517e4d080060800407aec054808405c5ec008a2bdfb80014080357b0037a08018093ce490000108036080016f04384c800408372400a808378310000b480c008694a30000548006080416b000360815808003b907d0b080a61071fc002c083628700016c802a0827d790006c8801e09d7d4009a02ad08002c080107300a63080480899f95000020820408002dd1e6dd882ee3869cc004001c29c003c049adc0050080017b009ff4805a508510001c08010390a0e48800c08016970064e0800608001af1ce42c80480800ac10026f4801e0802c0f00637880440846d8d000280805204ab2c006e080234500c40080281571d0003c02ca7800740801b9100151080340ff7f80054080300d00354080080a010fd000010804e0800355004664817a068960028e030c2c03480805ebb001864823a0800985011c80808e080993b00408c801a186eb0000a,
  0x50230400040801475001134803c08071c3014fac80420800d815b8a2081680801ab10045f0822e1a0ab4017c080033b005a94801c0801bbf00b3c4801408002f50800833006785003c6fb774000a0806da5004470800808010930cf880800a82bbf4002008010e70021ac80b208005d100a9988098080546b01e6b88004087b7004280800eb70da54080180818c23000850800a0800ce500597c80203740440022080036d0189a8802408055ed000930808c4c1fc8003008007cf002f3880120800b3f1c3d74801678373800920800e270011248022682b00002a080003d0ea8f48036081961b000540808c080c3cb0003b88054080007f901d808114d5042800240825bfb0003b0808802df0001e80808447000bb0847e0803a1f00063c80966eaa980032080bb610001fc8018080114700cf7c801c0801279006dec803cc991a4006e088107d00002880041ce36001dc0801a21012a48802a08028d900a9648046080058f6ab7c88006,
  0x684f4001e470ff000460821b5700054c800c080009d0c279c806018180c005a08034c900598882d28a796400120800829014410804016b690012808007370026c080040804f2d009738803c080a3e50033c0801208008dd49f82480b008019ed000c04829e28920001c27bffb4013a0807d770003f8801202b19c001c080163300285c8054080176301e00c8012153ba0003208717c000408011c50059ac800e05861800361239d4001c081c433000ec480a48e8e8400ee0800c8300a77081522d0f8c008e0806c730003f0808c7bb66800b20825d810004748050d03d2400221ac2b0002c4e2b7800660857c3b0000dc8046080006b0210c08002052d0c00be0800aa969d7408030080059904092081861cbf9c005074c174026413729c00fc0803f3b003efc8076080107b4b5628801e627aec002608007bb67e800804808009770047308066,
  0x14d3c0001208d068500003c800e080194500ca00806008019b11787c0803a080143b006ef4800e080006d15f830800c0a1681b00000880280800bcb0044288078080bd9b0005b880302eabc800780818ed7000378807a0440a40196d42998040a52913c00f403f77400020808cc5001d3880840801f4911cb6080420860c5b000134803608022730024d08082080098f00213c802608001bb5b2b6080220804bb301c20c800e1bfec0008408ceb51000028802adb17ec001c080120d0039e4802c3b003c00285273ac004e0825a2f000228806008011c30013c8801a028304006408038cf07233c801e08042070008d080800f9af000f608004810ef12c804681ab180006083660b0007a480e002ff8c01c80325c404c8101c44000a9038e80020026638007c0800ef906ec40805408006fdd694e880365e87bc001e0800d03002bb0801e080577d008a6c8044852a6400c0,
  0x348b04000e0a4c80007ca5f8b8002a08008a56a92e4805c78d69400e208000b5057bb8802cbe9d2000d008000291bfe4081380801c130446708254080478703a6a883900cf0f8001208046cf000d64805208000b5080018506edc100200801675016e8080be0805e750002f480122fe0e0005c081ab790012c88016080071306d5fc80141704640024080243d02632c8058b45bbc001e080033b0b11e0802a02315400540819aef00057c8006049278001e1d004c00200828a1d000464803a12aea80066080014b00f9cc801a0895f17000038816008007e1222a68800c0440100056057b740072080135703b6c080d0080010d01e9608090b695800044080060700fb48801e1b1f7c0082c681d80024030b7001f4027248010e0802acd0052fc828ed7629000a00d173000e6080df3d0041fc801c080037101e47480080800d3d00674c80420805281009008801c,
  0x321e000180800d8b7701b0810804336001420801357062f348482080094902240880300800871146b8880580803fdd002058804808000f10800139038e69005008002a5090328808a080024103459480120cc6e0000a19a6ac001e0801aad078ab080386b84e000ba0801e2b0064dc808e08032ed0015308006080015b120654802008009c7014d5c803aaa427000560801e6d02ca7c80584abb3c006629af4800120a90c0500000c80240229bc00a208004c7126678803e01d99c002e0605a007a40842afd00004880080811171000298804e2bfcb4001c01f1c4006608028db0028c8800208038c500068c80121915400034080047f0079c8803808000c1b6a2c8806a0639b4004439fdf4002e1c2f9000f2080374500062c801808003d100745c803c4c27e40006082914d0001b880480800c9d0184b8800c0807a150021d08006080cbe90001cc801e08153350006688016a67d240030,
  0x722df0001e08004bd0076148036110e9800240800d4f03c900802c08028d50072288004080004908002a105dba1001a23c80c009a08014b10105d8801a03a14400160e7d380036085434005608000e91d45c0804644a354015808001070800191019b9500281d169c025e0800653009b2880de581d9c0056214b1000400801d5d00c330810a0808bfd001c9c80460800f7f0019b0804a080079f002b6c8030082f76d000104800a0800337053ef880200801b7f009ff880be08881b1000054806e0219700048035ec0004c0801edd0f868881fe24afa401ce0c02d0001e5c74a400b60853bcd0002688012080519700410c801e0801f1b000b48800a38c1fc0044085a1af00008c806c0f7b4c002208005fb0056d080560f347c00220328e000e664fcc4010c09b0dc014407566c00080800a216f454c801008011830ec46c8002c59540006ca941c80084,
  0x80095f00ac588016084bbcf0000e4803e08031430006a0800485ba0800380802f6f00083881f0534738048c080e97b002610807e08000e3016ddc80120810a7b000b70802c08234710001a880b404fc10000608000959cfadc8006080211305252880120800bc30e410c806c080349701156c8004080074500753c80180612e4010a086492b0000b081fc08bba8006608002a108003b901c55500320804ed700123880180861403000038800c08001150291808016085965900009c803c24663c006c08086b70031ec802008030e5003ae4801e054bf8003c08036f70196d0802e08009fd0101ac80320951b000040b9a1801043d754000a8080193300e5108046ca362c00080800dc9005d9480063d4fd800b8176ec800ae080033700867c80e6081cd150002508052232aac01f4053a7400a803e4ac02fa0246e001500800175036740810e26eef4000c08001df0ce314803a0641b80054,
  0x811fd1000b388010080023b032e08803e1f62c400300808867002464816c080125f003d1481200800047080026b0950c50086870ad8004008263800720800e5701164c807e0800949076cf880ec5e9ff000180801b310063a0801e080a1c3001c24800647d418001c0c38a0003213037c000c08a91400e41b30bc006c080166d000d8480b80803fbf0003b4804a096880002408006d3002248803c080036d3bcec0801e080570700034c80400800fa3147504801e2f1af8001a3b9bb4007e08000c502f738862e09bed4001e0800a6120dc00800208448400100800ec30016bc800c01ca64001a6fd07000466d721400a2080079d1764c0800c0811d350002b8800c08002c56b72d08008027c800042025064002408003d71d984c807cb64804002c0b9c0c0052080f773002640812c0877d11000138822a0800b7b03038c8040072e64000808017770a3354801e,
  0x8000c5080031d01adb500500a7a14000408001df0193a4808c0819b7d0006c4802808008db001cec806008039a10050348090080148d0669fc8008b02264000c5a188c004c08166c000651b8f80134194140003a06ce94001209096b7000018801a205b4c001c080055d0127a4801a100f780046080025f6da604806e080121d0562a08168d35fb00636088186b00001c82b207b50000280800f0d28aa308018080013712bb808012b45154008c31e41c00341617cc004808001b7008cc4800608003fb00b0408014d2d868000ca1a20000161d265c001a080160f0047e08016080cd250002ac801e01ba98003e082f89d0000d4803a0de0180020080c9bf000bd8801020e6080020080063d56a4d880700804021001008801e0803c89003894806008022e5005c1c802008030ef029e34801608004b106dc2080ea02723401aa090768f000018823408004d504ce308194,
  0x8025cf001734802c0c6b84004c36be74000e081ac95000148806c08000fb01172080846bcbe8006c1277c001fc080001708000890ca0f901340800c070174a08318080120d1eec9080f006c2f00120440b300082aea40400540801433053d0c8006086333b000108800608aac4d0000248012787cf8000c080661d000930803008006f14723b081ac1d2b08003a0819b7300051c803c020bbc00060cd6200012080138b007cbc800208030c7051278801e080269f03fd4c8004034ac4000208525bb00005080760808dd3007104805c080061f01a28480540852f970000a4806a0800f1700393080684b4e8000780830581000470808210a0dc01343d4c2c00c0080358d006bb4826208003a9406ce0813e08021fb0b15dc80620800685013420803a56c58c0098309f44001e100f4000f408002930e03288140a7165801b405e2900030026f100068080016105f9c0802e,
  0x23103c001a080280d0024e0809a0801aad000fe48086022960008208046d5006bac82be0868ca10001e080623b50b40006097510011e089634035a0800e353c8460813a2a7c9c002436a7ec001801e95c005886b3d4004a2b9070001e130bac002408020b9097e648012081c60f001208801e0800bb93c1e34802a2e3a38001e9969d4000a080006523bab88008080111500125880640c2af000420807d7500282c8018080023b03fdbc802a08012d11a650880480a4c28003008478e50000788014080d40500415080c6080f97700013482c20811da700012080900800097b8794083309daca0025e0806ac1000d5c802a0802159000f9080f608505b7000144802c0800cb50011d4800c080e75500030480061a1008002a080392f00043c802a22afc0001e0282d400240800241426e2c803c4a6c440022081068b000900801220fafc003802fa740034,
  0x80b68300429c800604c050001208000e902265c802608010f1003160801cd4bba8000c0801237014370806e12005c00280800da30b2ee4802c05d794002e135c900054544158005a0802ddf0009b4803c15aa94001819ad9c01263e5f200020080028da5616080640804193000468803607917c00380804fff0122e48046080689f01d610801a08000fb207d6c801c081898b000594808408001a50800295023425008c19c4cc00042cf42400e6780d3001f8083e51b000160801e08000ad0522dc805e085090f0000a8834e0802f41000bc48266b084000016080275300152480080f84c40082107c40005a08104bf000114800c08001011be994803818b38400343c4f14001208002c58c9e98802c080038f05c920801e0800b3f024db480240800a490f29a4805a096fc8008e2516940020051524000a57c978001a0800493003a3480700643440048,
  0xb475c007e08017cb0209888002d900e400480418f4004229371000040800cf17d842881ac2de51000dc3a810800120823809000e1c80720802419053df0801e0cc06c001408004cf00b7c4806a0c65b80072410844002005bd840402080cc1d00181082a6080010d6bc9ec801608004e1014b688020043598003a088e36300003c801201ca40002c080036d01fcb880700527e800b4038760006204cab400342e6e3c006206ba50004608082450047c4804217ee60000e081285d001bc4801e080268f0095088124da7a800036080376106611480660800fb5082758801e01ffa4002a0808e510003d8803c08001c102f64080020d5a0400220d0fc80038032f0802160c7a3250000048480080023300a0dc81ec32e91c001e422378000c4ff85000d02159100042a52a0c006e0818569001510800a,
  0x800fad2b5a48801c080006d096090800c020c880048080015d711a6880ba0a2eb5300000c8014080e98f003b6c80400800083043ee482ba080134319b1a8801e043954003a2685d80018080010d08003c704b019004e18810c004a0807d3f00026880f4681c600006080092b1cbb3480b00806401007e2c800a080035500c1208032080141b22ff24804e0802185002b6080b80801aab0311d081d60801d4b108aac8292718fe000fe080c0310002a4801e3aede800a808000c101df688060482528000a0807baf00b7b4800e1a9dc8009410000251235408120080038f03bb80807e0709bc01e82516e400125d6fb0001208002b300773c8034080051519ca94801208070ab000ae0805c08001fd12a868801c080692f00165080180802bfd002dc0806c080371b01d08881680810b8900412882e20817cdb000c0c8020037c1c00782efb1c018408073ab0003b480b00801ac906a1d480ae01d620005a1c81840004,
  0x800047080004906f001001a08072cb012fd480160800dbd0ada6083448562e800700814ddd0001688036080044371f2d48014027194006402c424000802788c00f60801ee30077e08252d53034012408018d1047b1480420803f0b000690805a213c0c00320c2c1800b80803be3005b98806008004694c4028809e17d10c001e2bd5f0003408002a1031128801e0800049080010d32aa8d0048019be400381381dc000a2212c800b0080279d00b21880040800f0b01a010800c0800d3d0e5c688044144250004608b47c00147596c4005e0800b6f00468080da0800dab0021d4816c14e5fc0330080043f020634800e08016750c225880240801915055e10803611d3ec00cc0b879c005434b29c01960800bcb24250880140802e5b002270802a03217c006413671c001808196d5000444805608ea8a50000288138a8614800be1e252c002603ac00003c,
  0x81ea9d000274801811247400483cfebc004201ea28000c081fff7000a608006082ecb5000a04801038ac3c001810b12c003e9f53f8001608002c500d44c801208289d5000078805a08133d3003b4c804a08ad3000a8a3f6a0001e08032cb0103948024080768b00091c80060257f0002e37d64c005019bcd400fa08000490389a08746080a8a900d9c4816802f8ac00340228240038091858500001480120801807007f4880106ccee80030080015b26af188024082283b000240801a082dc1f00031c8004033a8c005a0800de50248d080500a1c50000c08002b3008ae8801e080132740fb8c80161832700006083578b0002ac8018047c4c007e035418002c0226600042080527300194c804808059ff0032b480283c830400200803f5f00430c80580888ea300003c801e56bcb000360800b11011f04801e03b47800060801c45019f8c80ae,
  0x800685003df4801c26cf1c00560b06980028080683900b8f880f608000d3582a8c801401dac4014ad644d0001e0802bfd04dc24800404bb94001e087930002402ef6800540800823050b8081e807d530001c0334c8001e5f337c01f408002dd088f048264080b37d00357481f60803db500be20801408777710000b880100800373101f58805c05f2600024a9b0e800040a7130001e080122901787480080800e1d5eccac800a071bb00090056df00044080484700032880520879f73000084803c080973700728480ae08031c700cff0806808001b70f01008058080011b0ab63080080800a130068c0802a3626e4001608001b104a1c08128080460903b9b08066080118300314c800a961950015c7ac568030c08344230005408420080f763000480801a5d094400180851d3900032c80180834bc0034080051b051414800e0810933000e48800408003fb4d4ba08032,
  0xc0b59c02dc0b0fa404a4080059903e2fc80b40801aff00455c804c2d870c001e02c47800120803325014ae480120e88f0000c080266f0349988002a8be6c004c082366f000384807808095e90001a4802c080016f08004cd01b52500c6081ad230001a8800a079584004810871400380809d27000c1c800a0401a00030054cc000d21455fc002c080161903778480300800fa33b37748084089255b00009480d008005dbb27a3c802c100001f3d40a480220802f4d033660801e11337c000c081557d00047480664e4200003c080d10300019880b00c8ae804024ed8dc004e0634280228c3f03800b208006fd137b8c80606617ac002aa9d1c00018080079f0076b0801a0855ced0000dc800a84c67800620837f210006ac808e08055510007f880480b80c80006080aa59000cb4803c6d46f4003e122d980022432a8c00c20820d1100097080a2,
  0x155784005008014990f73b480160800745ac72c88084080055705157080ae908d240036089361f0000188044140780000c080ce15007c18804c03e1f000360800089430cd4800204ada0001e02ad0c00064c2ef80054080dfb50003d080300801a51010550813e080008b06629c803408000c1080033501a57500120802f0503f5e8802602c0840502080135d110d7880a408cdf6d000070806008009a302d230804e04bf9402620802029042b108048050dc000020804c15004e6480304cbdb400589f8424001a080563301a4f88004298a700042080028731bffc8044086ab79000034804c0a2bf40024276804017c0601040004540324002a0800c952807d0800808001515c8120802408347050001e880600c96f800540549b00060080009709e2f0802a0800cf100c80c8010086051b00008480660f5730000c130ff800b016ea48004603b10c008c,
  0x8065ff00c2e08012238ef4000a0312a8001428810000640813a8f0004f8802608040b701309c80f40cfc5400060e7a68000c08000610800065028c2100b0042f80003608026ad003acc80c6727fb800640800b6506144080266ff97c011846fd9403a8080057701b564835a08000d3050940815c2e87680002042adc001c080321500af14804e488070001a4ce39400420824de5000938801608000b5018d5c8012080001d968ef8800208016af03d474802808008e9025df48008905bdc00ca129930002608000e501eba48018082098f0000ec80540800d2d00833c8022489e880008080010d5ebd48801e08061930076fc806603ce30006c19f7080040080681100b448800806e518003a177d5c002c080eab9000c14801e49cc40005a39d96400460801ce1002b8083aab621fc022808a0f402b80803995002b348046080103d1960e0801e,
  0x85ee5c003608005ad2e2f808048080463d007270807e33494c0030d552e400403800003c7c24c801a0681e000cc08007574e6098806c0800e8716715080185b0ac00018802f30005a08001b7014404800a0800e09003528807a08000b508001af0fa1a5005e3fd9f801b801fa7801d208003d700a1f4824e27d198021607245400121b551800460a6e47100000c8096080474d0003608006080284906494480980ce2fc00349c021c006c080021d03690c800e0800e590046188064080040908004c1007981002c08001c100a79880a2080188501cad4808e3c1f38001208006cd03177c80f26a2a40001639942c00141d67640010080011b0c78e4806e080003533b170803a49074c003601d070000608003c7011c1c8318080022313fd9483200d460c0040080545f023814800e0805e39000b38802208104ed0003b4806e0800647685fe880640801981021a50806e08003b31667a4802a,
  0x5f4c400288f3d9c002608003f5014db8809c0ab980002861263000244b5208003e0800e0900aa9c802a083bd73000128821c09b720005408009e3003b08800c08005930074e08654052a080016080efdb001f8c80620800b5102618880400ce2f800c808010912b91c88010323fe8006c0800239196080801a08009050032a480300800f0d13148c8016082ec0007ed6f77c00120801e2b046f20800c294e8800480808891004908813e0806d25017e4480b6080038f1230508030080037700f19080221afc7c004a07c5c8000c08031210008c080ca9a76c4002408017230bee8482520800a9900534080e4026fe801b608001eb081c0c80c03a113c000807f8ac0054080276d0036ac80240cef6c000c5e1924000a080504702166080bc08059e90003c8802e031b84009e0a2fc910000108082243ffc0056080033d695ce0802e0a3001100000c802c,
  0x39f914023405032c0006080008b05492880900805617021118806a24888c003c08004eb080c7c80241796c4002434146c0068080111500448c803a08001cd00f8b8801a08001bb024f148016080023b106008805a802b54003005b1c4007208018d90f3000821e3756dc02ac044d4c00062b45a0005e0d778400b6836ff8000a080062b063984801208000b5080015d032401001e049974000c02448c00020802e0100ede8803423f340000614337c00c20801e3d00d33080d0080476f00cab080c00800d3f053b50801a145ec40030a1e36c00dc233e2c01a601b8c800ee08115190002f482404b3fcc019e0511200002081196f000d84806408006850663b48192081b9110000908096081d5a900008480120800ce5008520801408013d90197a88004c5c5500008080009708000e30f0921001eac569400601e47bc00427f18a00006,
  0x8026ef0970688032081b3d9000e7480120a8d70002a080098f0838c48052081f18d0005e8815608005c900543c808605002000709fdbc00044080017b073b88809c53938000c403a7280018091e36900001880080800ab52da22880346d03b0001e080075101b1bc801208028db00b610803008001cd0cc150803608001c90083348054058c5c007e0800a310019808018226ef000500c583000160808edb00b694809608000ef6ba91883a2081d1fd00012c803eb8ee48003a08151a90003fc802608024bb005f4880a608007ed0bc9c4805a08035d502782880240800137080025903b79100021925cc004e5d2d70003408001f7080036d0091f9029c0800101018b5081440a162290000088078096088009c080008b0e70e080120803ee10019fc8088ad56a4001a1d4458005810f3980024080098f017dc08012080235302d4d4800c08036af05b224800e0a66d110000088064080baf10002a080420800119214f5c8248,
  0x12d50c000608010f30f29a0800204e55c007621f330002c083e21b0000f880a808064f7009cb88004a26780001e1bce7c00ec08085cd001e648016080184d024b40801234da3c002a085b3310000a88014080010d010ee080a809b5f000ee082bd1b000144802a08668e90001e0804a08037030458fc802e08000170800779114db101ce080544100545480381d9edc010e080cd25005ae8822c14151000ec0801093007eb88004080010d04a7f0808608016f71140348040080023b08003fb02acb50006080026914a2888086024934008802649c000e0800fef09a000815c081621700174880be1c767c000c4eb5140014249a4c00420802d490092d881549d0b60001808004092286f0802408000fb01828880740818055000100803a084ca3500008480120800097080014b04675902f62e450402ca0803f37003c0880302041a8002808001f3080064700a48900321bda3c00580197dc00480800dc9001824801e,
  0x9a9a40030219f2400782987640132020b68002a08002dd044d54820a7a75a000f6080605300285c809008061e10018e480140808d710013dc80848c9b24002808ccaeb000054809608010c101789880240800d21005460800e080018d08003d7011a6500600d78340048080c40100014c80160c1008000e0777ac005208001af01e9d88054021ba0004e0812f170001ec80803611a400283edf3c00140800935006784804001c0ec001a0d617800b80802921002e3880f808282f7000ab8809c02f000003c13f0e801f810c528004e17d00405be08002ef0800481012981000a08249e900012c802c172264002247a7b0000609c12c004a04a9f0004c0f091800060819a1b0000b480020802f4d0015388064a476c0000c20eae8001a08002b302e52c8004080042d02994c80180f4374000e08001f700fe2080be080091d57fb04803c,
  0xf0e600046080009704af4c800214dc70001c052008001208075d900053480424cfad000240801b2f0c1ea880120e4e340060080033713ddfc80120802db3020d608012035ebc000e0800959001a608024080014b080025701ed49001810ff780018080254f0013b8802eb914a400180802b330020dc80323244d8000408483c700018080244db1e8006e0b0cec000408007732df6e4801228ff5000261cf24400280407c4003608006f10723d88006080d265002f4c80189956f4001e080cac300015080667a523c003208583e10000808010080035f05cb208036a59324001e08186130000a8806001cae80054080015101c4708072048dd40048080010108004250202ed005008000d3080037306e4ed0012080ba0700338880b80804ab1004ab8805c0ca5b001c2089f8a100001c818c1b4dec000a0675c00012080024106851480320d2c2801120801c090016ec800c,
  0x80116f08f9a48076080024b00b388805c0800095109430800a081075d0001ec86ce08000e326c5408028080314b063ff0806c07bca8003001ace8003608081310012b4801802b3d4007e080b91d00192080180802f510017d0805c080f3d70014c8801e26ebac00345fa27c0030047d9c002c0800fd94ac8cc80307efa3400520516180024269c10001434b4a8003a0434c4001a080217303cbc0801006fae000e00806bef001a2080ccb49c9800de080f7730020bc80520806ca1016f98801e080586f00b67c81042b4b3c00282f625c00244a2ecc00062121000006acddfc000e0b31a45000008802e100001d1fac34803008036ad041394802408027ef001854801404316c001c1a19fc0020084364900014c80120809ef5000650805a24580c005801a61c0018080253d0059f488f097fda40006092b700114080205f02f1f88024,
  0x10047800280eb1b8001408007f70176b080ae0807b7100038c8012659ab00010080e3270012308032080476f0011fc80a29bce18000cb06c3000a207f0c400420810c690020a88054084d07d000200804208012c116cb6480d0080e94b000f6c8302082e3cf000ab8810007a478002c49aa800040b48d00003e08014450014d4801c119fdc00381188140024080011b02260c809058247c03c012aa6c0004081569100066c804e080003d1c13d080860803a1503061c80180224bc001808cac6100007c80160e6fe800260805d3d0033bc804c080e9170002348060029b2c0024093a94100003c80e008022b7001184801e0f78b0003a0b5974004e080007fae09c08102319a7c0020082574d00017c80160802203079a7080120808fad0008ac80500816da7000c94801c080a59d00e214800602f448001818a2a8002a0801ab9019adc801e0c7e48007a,
  0x800607007ca0800c0953a8003434fce0003809d78f90000108016080044331275c8050080a0df0002bc803608005f30828b880540802e6f01cf3080243acc48004c080092b02409080a285491c009808017d5017dbc80426d5cb806ac08001cd08002570085e1005a080cd9f002dfc800e080b7d1001690802a080cc0d0001ac802e0808da70001e08048080013d6746d08066274e3c00729856e0005c0b42f800360804207002d5c80b208067510002e8804482a410003407bbe8004408003df8cbae0800411a8580012082601700036c802a08044a1029e20800806a2d000120788fc00365000002d6f12ac040080163d1c788080aa080b92f001d148072b377d800580dddd8000c08079c900d38080de0eaffc01e601c2780162080064706125484744a0db4003008d34c9000024802a1bd5a8008a0800b6f3a239c80240801feb000e34805682763000067817fc001e,
  0x2577c00ea08000f105823082e8082b00001a038aec0004080009708001a3041a55004408033eb0007e48040081c14500008480d8080116f0039e4823c0809463008c5c8154434994021008004e11b26dc8008088aa990000ec8006080a469006050803c080059f013748805811110800060812ef50008f4801408001c90218d4801e029cf800882fe36800140e2b2000544f07a80034af5690006e03cab4005408001cd2aad5c80420801df5013ad8807207f2ac00a802f86c00be080125f21fc48801a080becf00092c80107186740054080077300252c8050096fac00e8080016f01a16c80a2082a0a700010886a40249e0011e0801faf036bf4800e1703c8001e08011c30575d4800c0c98b27000004802408016551496b480160808e79004e00801e080551b00060c80602b7d3c004209b88000624af19400760808893001ef0805a08085ff00021c803001f1dc006e,
  0x80100303021c800c100083f002cc4803008002951ee0ac802401b5c400321b36100040080b4490001508048080094d004b00806e267adc00342ce4640320080128f09838481420816637000138801e4f33d4002c13a0a40016083c2630001688062046844004208002f5ab295080b208137c5000f9c80ce09c0d29000010800c080266901ae28814a04593400b2080686300bfa082ca0800ed501929c801a2b2c280006cfe174000a08165b90000a88050137bd800040804e170052b0801408c7a050000888036080118d01003c807048ddf400060802e79007ad08068074b000094080975d001668805a02b53c0170084fcd50001cc83420819ee90001c0802808000a316f5f0806003bf1000e608000c55bad748040080581500129c80122bf2c00038080036d03521080180808617007d60801c39a5a80026080030100770c8054080163d000d24800a430aa000ce04cf0c0010,
  0x80b629000850810c04c1b800600800c9d4677a8802008025ab03e5a88046080eb630003fc802c3d588400426e465000580227a0002008228b9000320803008000b30800277065fc1001801f970002865c1c0019808052c702049080440801bf7001af88024080093500acc0800a167a5401fa1efde801e05d833800a8080c037000518800ac52cd40050080786100103483660a5e18001008000c756596880240800b2314dfc08002a5836c00c409ee14003c081b257001a1c802a08003353172988032080266500b284809a08000e91599f0800e075f140004080ca8d00636c802a086e68004a13a6a40024080085932f52480f6741fd0010201d5f40004080397d00054c800c0518f4009008008cb17df9c8072b6f598001215d164003c08002bd1e8304807a0800f5b11dfe880ba080183b00293c808e17ab88001236b39400680c695670000048010,
  0x4c210000a0847e43000054801e676f8000180804e3d0035108048080006b277a40808409f228009e0800a13086ccc805463a94c00240804177000f8c8064140eec0032080035b3570a0805811c6d0002c080448301e0088006080312100562480520800d8b32287880140800b030f2f808052080058f6217bc800cd0073401d008012fd203d1c80ae08003770c5b7881540810ab9003ae0801e09b087100000c8032080041b01b8808100080065300fd8080a208079670035ac83c82b16d4000608002a10095e080fa0801b5500095480800805147008e548046454aa0005601afb40082080161b1c68f0804208039e50088d480120d1058001a03adbc000a166080000e08fbac0010080de3b002eec801a080184d0012b0804c0800af30070088026234dfc000608003a9025d6080300800b2da6d3c0803008031ff00226080fc080006d02cea8836408010790f41a080c037b5a0008408043e70506588104,
  0x80085300eaf8800c0807bc7002110800a0ea0e4006e0806a4b008060802e08010390023dc809008003290056c480420804d9b004560804a05d9ec0054035dd400cc080d1bd0005cc805a0a880800422bf1bc007e0801f910672b8813c08000970178e080aa0800c3119a21c836683e640001c11f7a8001a080c86b002aac809aa38de0005a080268f000edc800215245800ac1438b000200800b4700cc5080b854d1a0006e198a1c02083157ec000c08000351da3e4801e039c6000ea02a54c002cc420ec0006019ec8001c124fb000380299c00006271c34003002d74c004208028f70010308022080008b0d377c801a806e28002808007611306f8803c08016f701d67080a208001370de33c802cbf60cc01e05db144028009297c037a080035900904080126b9a34001208006fd02244880160876271000084803e,
  0x59474004208001c12e2de881de080028176083c817c08008f908822c80160800239015558803c0800f590343808060080008bc49140802c0805fa100371884d233c14400b66083f8001c08016e1001920801402b418004808017770074188028044d18005a353f7c003208004eb00be008004080038b044c88804408246970001f0801605dfb400380804b4901c2dc809414c3f400501ec34c002e073950007e0800853211344800c040d64003034f74c0078030da40068080134906bb648178080101f0120fc8008080ba610001c48144085e03f000074801c0806c55002ae4801408017c9001144800c0800bc3009f6480640e205c0030081dff500021c82847335a400820801e2f002d4882ea08054910003ac801e5a7af8001604fc14000c08004070bb254815018d6d400120250b003b617324c0004080587b00093c8060087e589000024800e0934a0003c,
  0x1e07d80006080123712340c800617b460006072056000e403aac8002e0f068400c6080047f00c57082220800d8b00168c802c08166c1000364806c080236b0122b4800401a64c000608d5a51000078802008016f9015e088192085412100002c80400de87c005608004271ec638836608007bb17d6dc805e03981000200805aef00bef0804e027b2c001604b618003608020c50cdb84806c0fa2cc003c032fc400240800ffb00b19c804a080023b501a308034080033b054b58804408a2c0004825cc1001aa13fd4401e4072c0c000608004e100bfb88030100006b0c2e68802a01abbc002008011d70044cc80285895cc006e0fc158036c091cd5f00001081b00848293000410804e194b04003c32a79c0004080063d01928480060800dd300442880fe02a6f4004c0801c4b19c4dc8042083e4c500015080120842ded00027c8030073f140008,
  0xb72424003c08205450000b4800c539034003208019a9018d70802a043f240040054da40084080191b002184803e0805bc900f3c8802e12405c00542ff8d40008027c040018083817900022c802277eef000020800dd528292c80e808008331279a4814003acfc01680800c951965c4813c080221b0029ac82160805897001b488008c4e8980046080328d00099c803e0800dbd0036d080160806d2701140c801e06fe8802040801d631b9cc082480855b07000170804220b5d4000a050c58002c080348b00e5408012080011b0be4fc801e080009dcc9b2080161028ac0092a8ead0005a080015d0c3fdc801e6032e00082080548f005e74800c0c0a5c006c84a83c0020596efc000a08aa6803660499a4000203c8c80004064b0000680800fad006fd0810008001b72252d0803608001f300969c802a0800fb305a7b0804208002330651e4807a,
  0x58292c001eb055080006082a16f0003ac804e5969200060114fa00030278f00004c080026b01db98800e6bb72400666131800010050be002cac1563c04a63b8b8000120486f40034080562300045c802619c348002808156c70002b88008080121f002e18806408017bf048a808032080033500b1bc802a08003590062a8808a08061c7017a34800c0849267000124808e0800329213a8080240807e010013388014080149f04df30801e0809931000c948004080091d0024e4808a043d880002082967700025c8060080083f01df748016051f78006601c08c00063c4dd00062080562f004c4c81260d7ba0007009b4000038080141b0eb0f080dc5ecc98017c25ed60046803301000f00d7b700082c552b4002a0801f490ecb0880de08037c90019a480f606fc3000060800fa332028c801208011fb03f30080120801a930dc17c803c,
  0x2279c00720a297ab0000108046081818100014480384c4114006a080010d080010f33c5a1003601f23c000c080055d00d5fc80a2026b6800b01b117805ce1a4a2c001a080194500179880040811e73000720805408001850800251012fa9008c08008dd138860800408003df03e3b8803c08000a702df60801208037d5001554807a036bd8003c0802e330005b0815a08016b50f0b4c800208000ad1c1f38808430013000a608101f90003e4804a0803a27004d9080be08000252f015480440807b0100067c80301b566c00220812f8300019880ce1a0e4c00be0943b001b23874b4022608000b508000c748ac8102b808007730e0af0804a02df9400600499f400348b950c000e490a6800460686c400441000035d0f52c804803c314002208000e92cfd90c02a081981f0000b48228080d685000624803801ad5c006408086a500108c80140444a4000c03a5340016082625d0001388002,
  0x1df84800a60800a1f039a2c81aa08896800140991d6700001080a80800f3101ca6080e4080094f01083883840802e0702b1b0819e0854ca30001b4808808000bf2182d480260d8308000a0800c830f3abc80360806e890023e8805642fae400220813bbf001e48807e61a9640066080089b3cf3c0809e5508bc00600ad16400280477cc00260800b1b06194880160800a9f5d8b5c803c0cc2940078a9481400140803bf50163ac810c0800e1702b92c8060080c6130001d4802a080074b02d3c0801e080691700210c806e08011d7011a58859e026a9c001a021e980018080085f70bb78805a0233cc004cb627ac00380470a401b64906a0002a0aa12c001e26bd30005e08000ad080071f0248650060080436900c2c4801e68c1a8006208001cf02d46480481d3bac004601f8d8007a0f9064001c0803acd010284800c08004cf0dea2c807e08012310059b88032,
  0x8152050008b88012080003b080030105b5cd001e08000ef6d6a28808a5eec9c000eb758880118083575300073880e408015250858908002080191b000f9480120800049080007f142919006cba889000460805df1003bdc803c080005908004cd057ce500681038c400e80800bb70166ec8026695a800016030dec001a3765e0002208003f1003fb4800639ec70004a080086905a64480548f38cc000c0806a87000b54803604b2900018080dd0f0004a0805409d601d00000880ca08145130003cc80eca4b47401ea080230310bdc8814408000c701ef3082a808617ad00016080beb0306400ea08f0f6500003080e008001d30670d080640800ab5293ce8800841bce8005a0ae40c00124cb4a0000c0804f8000c0668b0005808007570304808080a487800006080564b001f34801c1712c4002a032cb800900d9188000207c484003440b0e4000836397c002a,
  0x3c98c0004084944d00033c804887eb44001e0800a8504b39080740801ba70008488016965e2c001e142e0000121935fc001e0800107440520800c04690800060801b6500501c80420802ae300c8e881c82384580134080013708002b3019d01016c1eec5801ec08000c103f9f080261367540100081c3730001bc831801e83400eac81600000608164030000b4804405a1b40010021114003256d5680012497b9c00121449200052c207240008080102b0574548018080025fcf88f4805801a28c003c0801ec502cc3480da1a12600022080042501f16481140800d5500acbc80080304840006080116305b628802e0393b40014080033d240dc480780800d0187187480340802a6d016a34800803ae44010e0a1db0001e08039e50008d480cc080109d1d6c8c8216b6d5b004a808005a70c5d00800c279e88006008178cd0008888018,
  0x80004903689480620d5da8000a299de40006080002f340c9880124bf00c00780805a1f0127bc801e08034d3006a38800608045a302c18480380603bc002408db2a7000064801c0806b39001d7c80d2080b23f00064880362fb35c004e3a7460003c08001a3080040701c099007208025130494dc80260816ef1000ce880300299780096226bf4010e4369d00228080070900f5c0807608005f3012cb48054080293f00f114801a081a94d0002a8800a08028c003c07e0cc00021504e8001042ceb800540800b2934a160800618d98c00480810a0f00120c8020081e63d000074827c08069e3013ce48040295344002a080594d001c088078093c2cb00001880544383600024080443f00a5188030084258003e0facf4029a0800ef9007cd8801c08cd1fb000030803c08004d5043848800e01a1d400460801ad7001530801aced3040082589e48005c056a40004e,
  0xbfa67800420800347007b9c80120800281664e90803e02147c001260faf001380803acd000bc08022080364d00050480020800a6300d77880046114f000540800f0d006dc88048213e2800b40801d69002c1080141030880106080582d0051848318080115900318c80060800bb77e1da0804a312b54008808000950800151027ccd0242040d78000408001a3151b90802a080068500732c802c0f584c003c13d44c036a080043f07c0f8808c083b8c70001a0801203631c00040805b3d00054c8006084ed37000078803677253c000608039fb000e10802002fb9000700800727235a10800808000c70800115394e41001c080013701e258802c0802383032390807c19ea0800020801c090017d4801e0800f67001a688030080025f071c08801008014a10044288078082492b0001c880ce08010b1046e7481380801a2107e3ac8120876e3c00640804679024e6482fc080103d001124828e0800ad9a0c42080280807c1b000270802a,
  0x5fb4000d0080078d01c4a0815e435c44000c33c94400540801bd11a80cc80244bb48c000a11e15800540804c1b00ca20801e02affc004a08016d919de9080400815bbd0003f0803e080091d03d184800a08005fb0072c080380800b89076b10800a0fdb9c001e124080003c08001cd047dd880780801f7b0ea858800c0800061179700824208006070027ec82280236fc01b608002f90f1f4080340800305024828805c080048b147be080580848fbf000090802a0800515028b6c800608049d30071708048080a6e7004e00808c0872ebf0000b8801c080189d017bb0804e2f1aa402a0a3b36c009e0801525005c6880062080cc001008024a1032d0c8026080074b02d3a0800ac56514000208ef4fb000028803a0667a4004a0801505343c00800a0803ba700078c83080800f0b02239c80f6a02a1001c20803a1304bc2c81b4077c7c002c081317b000db4804e3c3830000c02d7e80040,
  0x800f4f3513188020080224f004408824a08000890a2d1480ae37e8e8001803d66800980516580016080e37d0015b4803e10001191fe3e080068c9524001c29202c005a752958002408000fb29ac60820c080307d002428803cacd77000040b0e0800060801d1b00575480509f2aec0040080049d0437dc8060212094043808005c900b4cc800e27589000120576ac00360b3fc000460d953c00320f5fb00006080005904e41c8016793d8803c0b33988001a04ba9c000c46c454001e08032990140f08048080038b009f80803008007c3879a60800451f3a8009208000a3080033507f3dd005808000c508002ab0192b5005611ccd8002e0853c0b000294804408063e900794c807e1f0858006c025de0002495edc80028080095901459880200c596800cc2e48d0041e080069d14f0ac801a23c000001208030290357ac804e,
  0x80014b08001cd14751d000c6fc90c005609509ad000010802808200f9000900801a4ace34005e0812599000ed0803ed1c3ec0016080195100af688048203478002c082d81d00008080400432000024080194501342880c0080003b397c6880660801ebb000d2c81680653f401143cc4ec04800822b470004ec8102ccc0f0002ad8bbd4005c0c535c000a08005a7005b50803808198e9000c2080ae080545f0027348016019f0800084cbde80060080a243000178804278d75c007c0a64940020088948300008c8018080990d0002ec801e08029650da5a0800608000fb01642c80360800827027a78804e0266fc007e0801c4b001070802a080388f02411c8018080314b01544c802e2cd7b001c40801b310059088012087a221000104809664430800660a23440042080073710c80880040a9d40007e0822dc3000b3480060801e3d005ce883445e5d30002a0804b590080a48082,
  0x9ecbe00636080521b00ed6c80146297c400120800e8f12c5f8806a23a48c00303800003835ad4c02608085db001018806610b004004e0803d190026c0801208a541b00001c802a080df99000118801804aae800ea08c8035000044815a080061f003c30802c01bc680018080d5fb000f88800a085bcff0000e48008086a5cd0000dc800a080a793006f908062080269b024b74804c080020b01a9f4804e5abe980002080032b01b40c803a6683a00038093ee8100001081740e1b680040080043f013248801410ace0001c082b8f10002e8807e35232c050c2c2e8c028e080430f00d948801001e8e800900806d250193f8803608006790328a4800c08022390456b480540800065655d1c80600800ceb00236480120211c800de0942b40002858398000a03828c0014334b5c0016080203301ec008014095f480010080f9710062e8805c08004ff31070080300977200046,
  0x8002ab01683c81620808215000c1880080800a7b013388802a4810c400420800b232c989080360802a97000e3c82520802ea505a1a082d40800e4b001ed880960bfdfc0078080189b001cec818e080008b0800871021341001c091d58002018ff8800040a32c0002402eba800541d9a90001408cae8007cd81830000208dd1af000014804e08000c50528b0819c083c7a50000788084080cee3000330807a04d884008201bdf800bc081402f000d608132a111640324080f2db00022c800a047e200080088cc7d0000a08076080099b004cec80e0080543b002b2480e2080010f0e7b70802008002874dcbf080725125940022080086901b3a8803808009591e8f688004037350002a18908400fe033580007c081548d00145880f008037a303e868804808317c5000438800c080259d004200804408003f1008ae8803c0d5700003608002e30800647008d5d006c093af400e8080201d000e648006,
  0x8001b709d88c806c080451300b794802a08049b5004e708004080001d080013907b2b9006207db4c00121036a000221ae2fc009e01c460000a081df1b000324800607f8c0000c080a175004b788066080101f4b816c80425c72580110080930b000938800a37215c004808000a308001912b2d7500a2119550000608010fd03da7c800c0801741003c24809e0800d8d0dead080160b694c008008005db003304806442eab400480801fe100249c8110071fec002e01ca7000200a31d67000010805808a4800120d56fc005400252c0008a0801bd1105dec8002055828001008003f1103d288086082e84f000284801e08008c30041c0803c0813c8007008004fd0ade3880140e2fc000d603333c0024183564008c232edc001004fe840014080c71b0040c480763c738000a28942ac0050019ab40022370cc80026080026595e7d48058,
  0x7851c010e0802ba902a048802c30f1f0006a0818b270016a4800624ee50002408022090037c8800e08007c3086fd4801c08f9f5900005480026c22f0002e081090300477c814a0682e0020a08020a100951c8002080189b1063a88006080875b000b2c80c60800e2712ee308034080093552807880201370c80042077d7c00480621c40022080fd31001d708018080002f1c9680801408003350802a8806a080580300140481f40f2e0c028008871f1000024800e08004cd36b480803c06acb8002423ef4000280801537235d10803808000e308001512d7301000440e0d8001208000f108001af072da500500b614c0084080ad810015bc804e083e8150000d0800a080844004e0866a00008080015d01bb90804808161b3000140802a534a7c03160801e6d09d8c0806671d03c00420800b03002670800cdc08d80074083e41100007080060800bb70022348682082cc350001e080200800ae50a89e08012,
  0x8018d1152c0080520801b9d01e84c802404c56c0002081117900023081186455a0011c080078b264e3880643c56a0001a08013df00ace480540805f0900d99c80400ca02c002c0801127002f2480462d74a0008c08003d7080042500398901920800e870c6e84809c450c0401180b9514005c06cddc011e08021b5002ef880323ee28c032406bdf4003a080002508002d744c3e90048100ed8001e0388bc000209e078001802c2e8008e08002391ffb6c805a0819b970013388020080bcab004d38808408001e784239080288ffb80001808016150114f0800e0800883182084808e080a0ab0055388036080021d01d58c804808018070014648020080f25700018481f202541800180823f6f000068809c100004956da1083b808000e5014ee0801208046a9004074805c2cc80c002a0b52b0001003a4d000480c2940000608009a30016ec805004d554001608009ef291be88012,
  0x1c7c380042ac2d940012082172700008080343aaa480014080127d03e170805a253b04001668d810002614484400960a2788005408016eb010e7080122175f4002a08028f7000598809408002a504deb0803208068d70164d480c40800cf10050948054080874009805cd4400b425486400b20c93c004860800be91e5b2c802a081fb7f00072080240f064800140cea10005e01c4ac008a08011812194e080907cc200008c080055d124448803608002770af774806403803400500806bef0094dc80180643cc000608b6b80024080246b0f9530802468a4e8001c08006a163933080320804613002ca4802480d10c0022083fc6d00006080c80802159001250800c08000fb08001e700e6c900d00bc208015e043f3c035e0800137080017f08e62101203e0be0002a1d9a0c0002080566b0050088010080c133000378807208011590180848062,
  0x80bc7700328880120840cbb00003c800c01dea400508b58d400602d7c9400108b90bc0012080c437000288806e080af57000de483300b2d8c05f4281da40028080bc45000984805608011832c03188010514458000807281800309dbb38000a0801f5101fe3c800e0acfd8001c08023630432f0802608023f301825480646b655c001401d11400160e9118000608276f7000684805009a1b4b00001c80100809bbd0053dc802404a04c003203a430007618fe9400060804f8100307880427115c4002a26c340008a0800cc74e357c804e0800f4d3dc050800208198eb0017fc8022080496300b8f8800e0805ad30003f48016080177706720080660808dcb003aec802008284c0030080083f010abc8046022f080078086cdeb0001f8800c080144d03b70080e462b7e80222080080f2ccd5484b008008bf279ef481c808140570003b4805a080095f003bd08014,
  0x8005ab75346080a008007eb00a320813a9165d402e8cdb4f4029e080189b004b608006c4c9740036080022d055d88805461740000c8081458b0033d0803408001c1048798803c0c789000420802ea3000ec480200476fc0088080002b0db4a4800642fc30006c08039eb004518801208004ff00fec4800e022958000603677c007008001cf0c69fc802a08035bd0014b8810a0982f7d000014802a080224b062b90801e080030101d3cc80120803bcb0570d0800cd7c72800520802e5b03ca44804408064150013f4824a021d08043a080065b0266248022080018d08003590324010030080194900a4a0809e7d1f7c0058248d0c00860f5d580030080052f4be998803c080006108003770bb21100ac08068c50087d880020c839a300000480544ef7fc00422b75a8001e4328fc005808122e700107480c0080042702057480302860bc002a08002690306188044080044f0174a080c0080017f1e9f20801c,
  0x8007b50976588054039010003c08055d902319880122557b400121db69001240575b80002080080f01a8e4801c2259e400b006620c004c190d1c000e0803aa90028b8802a080204d013a2480180801a210030048042080fb2f00163080184923e00004080049d01657880c8049ec8015a080183504d034808c083c4d900007480dc0802bcd00051c810238afc0020408004a90c92b8836c0802239000a208072080279d057924803208131a10002d8807e02dc7c00060803fdd0009b08018080364f001ba080883619b00048100000d93054080141da6e8002421c3b00022080a3fd00893480620891dab00002880280820b69000438801e080207d000ce48014051e1400040803995073914807e103470005003b510000c084db5d000058804c080009707e9c081822c30a4001e08013af0072808006108c040084c67abc0012080112d1d6ca8801239b27c00a2,
  0x81e9cb000104807014e2e400741930cc003408005f39d9e3c800808039bb00d2f48016080006b354a8080140800b5d008638801e5543e4000408041150018fc808a030900002a0800a930333548030145a1c00320806731000968819208007c92f9aec821a0885bf7000030802a18adac00f61572f0002608006c5c5371480848cce7c002808023530009248156568e0000c80e63b0000c9f24e801f8081451f0000e880f408011c503078081221d7a940006cbbb7000481293a00004080472f005928801408181ab000590803a03c60c00300fbc34001e0800097cc65a0808c0801b55023078801808478cf00029880280801e890d4fe8800e08007d306d84c80340fede4000801f1cc00e81c751402ca080006d0800199072cf10012080a76f000954816e207390019223d804000e0b995000180800a931a1b608042081609f002cd480ee08001f762a0008134,
  0x83490100021c80c0080c18100015c83d403cbfc006a080015b01f218804a080383500259c80068ff0180004080026b7c1e508044080013338fc48808a01c51c00040930fc004203f828006609cc84002608014e70f08508034080c7f90035e8800808001bb080044501ef090022063dec002a08000ef05cca0803208062d70004b4803035b39c0028080148d00408c8014080854f00045480580800907030e9480440b7a1d9000004847e080045501a7f0802c08032e90017c8800c75d4c000060801f7b00341c8066080007102c27880820d0bfc001208000b5d500c080360953d2d00002480183881c4002c0205ac00300801e95000d84805e6f29100042129c9c008c08012af035df4808a0813e0d00040082bc1fdaa8002a08da2c002a0802273093ea0804e0801093002e2c8014080027709c78480c07c11ec00b425ba6c010c3247a4031856577c001229af18006e,
  0xbcff1f000004803c28cf0400a60800059031620803c06dde8000c08000f1080020b14c491008c65cbd8001e1933f400460800a21001b30800c0438a8006e080069d156f04804802ebec001c0802507000c8480d208f50d500003080980368600018082bdb100035080180c7c000118080990d00b2b086560801bef0012f48006080164f2179d880165563bc003243167800760802e0701737c80023bc0d8001c0800af303732080661d6b8c000806492400c6274cb8003408000b308002a10494d100121e6da4002408022e100c5dc806069648c00b4082d4e100030c806c08029e3024e94802a0800161080051b0109510086080a3b7000524804c09c6e40086080020b10c060806008022bd08192080820800493ac209c80200854d09000044802e0618c00050096a5af000020800a083b3570000cc801a0230a80030041548001617da1402060502c000a80800dcd00253081ae,
  0x3dddc009811b42c01180855aab0000fc801405f1ac0022080e0030030a8805c0a1a40001208001c1a02d0c809a082ff8003c04b8d000c610bc2400620802d1d0a4ae08024044fc8005e08145bd0002c4806808002f501904c815408030c7003894803c080056508006f70044dd01b8028d9c010e16b0a001c2082b9a5000124801cd56b64017405cf7c00380801d9f0015ec806a028b480092080c8e3005f8c80fa08013ff00366080120802cad000a2c802a08019fd0365888054080002908000830bbb01001808217000500810607000f70807808004193d06408070080f1af002760806201d35c008e083b800020080675b0028c0806a08009ad07f4ac804aabd658005a08022850d65a4806a08136f900171081100a1630041e0800eed025ac480187a99f4002407761c00080800acf0040b480060c3ca00042032b3c004c080d48d000e4c8096079068007a,
  0x803f65012c5080b40802b2700732881900815f4300016881f208739c0188080052901ad748016080700f01b2e88044080163921c280803099a4e0005403c628017412af90001e08005e708d08c802408004e10f6a048054089d2c005e7b6138002008008bf099908807c135bd000180800025080017f2730c1005a080031d0d74e480ae221130020a4e234c00443bffa4001e01ff78003c089943d00002080460800065080008b5e3c8d006e1ec24800c6080326b037604802a08004fd0c92a8803401b4b000080825cc70005e080940828c61000078807808001a50bb788804e76449c04261e546000d4242fc8006043bb48000c08009890b702080160ab672d00000c803001c2b400020b8b10002a04edb4003a080012501d118800808000954e72588018184108008808004a30f3b88808608005b301e194825e08ec39f00005080640816b1f000e8881380806689015138805a,
  0x800f43016808801c376b30014c0800a6f00375880340802e97017670824e080071f78bc4483e2080031306acb0824e0224140096083dea7000058800a0800fbb012e048024189864000604ce00004a08045f50413ec803c1603fc000668c8d8003404c980001e024ad4004e08003b300430880360803bb902238c803808001f70791e4809668e520004060c420005608004fd92f3ec8016080f08f001668809204e61c003608003b9019ef8809c0800aab5fe58080460801ebb02472c814408000c110d76c8132a663080066218e8c00ea08108c100037882ba0800a630e1fd4808885db5c00480dd16c008a1209c0019e080c07f0013a4801a0802a7309c790801e299d94004208008599a5a90801e0803095004c1c811808000fb080028d01f8850032096c400094080035b073d58802a097089300002480240cfbac002c0800047851f2c80060ad22800a208007db0080bc8012,
  0x802b6d00226880b44fb720000604bc54000e0800d01074cd880a22a4e7c00600800f7f065be4814a2fd6e002da080006102be6c83f00819c8700153c8092080108503f47880180858a99000038800c0800269092720800c019dc8004c0800d21013a70807408013d5005228810e08053f3013ef48040084178b00006c802c4a1184001617eb78000608019a30ec7848014085e6850000648022a00890005a0800011915d2c8008083ffe900034c80280803e77004914803c46a634005a080e1350006308092080290300227c801808a6c7900001c80460804d6b000930816408003ad013958808203566405d20804a8f01e260804623dc6c00480818c7f0000b4800e06c53801fe9179b400041f56fc00500806a7b0065fc804c080020b0070a480600907a40002057e08003c3eec30002801f920001e2950ec0008d9f2ec00280809a0f00387c8030a77174000e,
  0x8015370020b0802a08258c00400800611d1451c803288a398000a032dcc0012084f72d0001208060b6bda0001e4475ac002008083dd002a9480040a728c00561d303000ac5e91e800060811695001524800208007c362f4588052080025f04584c800c08018550683ac80e4524754007a06863000825e469407a60ef0c000700800565223920801a08160870016e4803a0803347004548801a0d300c003a0800161034c508002080ac37009194803a08021c1003a0880120800dcd0024cc8026080065501aed88066329bdc00826bc6280008110e880024080119b0d2f8080400800025079200800c3000003811938805a0231cc005c0819b2300137c800a0e6cb8003c0802405047af08008080403f0505a0804008001150218a080ba082f21b00030c802a0820969000eb8803c0e8ce0003e0801115001c9c8040080136d00a4648056080023932f548801206be840046,
  0x80c4730017bc80060810d9b001d3880ee08001cd012c6c80ba080046308004cd005fb9000e080821f001db4802e080153d0e3640803008007091be5208032080030503bf5480c437b9e401463050d800300a276050000088010785088000c08000c1065e50808616a4ec053817a9e401a60c0b0800300803f0b032488807208055fd0023ec80182861fc00040ab7ec0024080263b04560c80024081c0003a08406db00009c800c08004e1019e9c806e08009ad00bd38800c045940008a54f4340054088360f00007c803a080526d0143108060080083f874d1080140800ec3047948807c0ccff0006c080032b035598803e080018d548614802801c71c007e0803d0d0038708002080bd61000d0c808a080004f030938848c0806cf50017e083a80800a1303ff5080345ebd980012080059f066edc801e0802b9700ac38803cbca330007e8f3b8c004e1000067074da880200807c19000c28802408082df009d308030,
  0x800eb90082708024080006108001613cfa29001601b0cc00060bf4300018080470f003a8080120b2e6c000c05f724008a29cbb0007a2ec3840016080031d00c09080742c6ac8001e0802e9701313c800c624d3400be08002bd01225880aa08bb3d900002c800a080023908007130075f100480584a0001808003b9080043f00999100208365d000d085ac70014a08003df0074348138368b5c000c0ac7a1b00000c801a080673701a80080060800f3104cd54800a080069d061ce08032074aac00120824731000158806454ecd005a8d01240006c0503d8009a026694004808010a30a074c806e0d3e68000684385c00a80842e4004220c828004004ad180048080625f009768802c12c58000300803cf10006a08052080901700018c805a5ebb58001e1006ec0008080099b0022648076c04d10002a080f5fb0003cc8012080a94300016880c2,
  0x812c1d00117080420801b91000e1c800608016db017e80800e080083305d094808a10183000486394c003d202b054000a0800161063a0880120800a9716ca4c802a0800f173b8410804e0800c0b13095c800e082abe90000b880120c8362b000004800ad715a0001e095afc0062056ae00052080d4c5008724802a08121af0001c8805a02ac84001eaf57c8001201b6e40120080b5ff00021c80184581e4016e08001370df638826ca4cdb0000c2476a80064080014b02fe50804e07c2cc00140803d7302669c802201da18006e08000df6dcd3c8088080062b011ae4804a04afc8001c0801b25006930802608000951b32e480405b254c00260375e800dcaa9d0000b0080011b01e920802a200000742a66c802208010e7000e58801408043f900c520823ebf4fe4004a0803b23004c30807008022e5009210800808b2f4500002080d202813c022207ccd803e4,
  0x81692b00017c808296069000e408429770000a8826c2cd9b0014a0bd247f00000481ce01a900001e1f4d5c0046100004906db78808c08071150004608004080150507903880360a892400360809a610098408020080146b03ec0080541186d80028b58a080054080011b0f68a0800c2d7fc80050080db7300024880100801645050b68800c55b990000202c714004c0804955000a1482b4030f8c02fe3adeb001b008012bf000c30801e0800287124c7480260802669000e78809c098d100046080109118e39480180238a4000e0803b110006c8800c08009c70098e0801e159c14002208026cb0689a080840826fb7000078800e75acfc0058d8e274000c3013a4004208000171a7570802c649fb800a80e00f8001c084c3930002d0806808088f30002c0801c07e378000c080036d02f5b080a403821804d4a39d80004e080098902656c806a,
  0x8086ef00051080120a377c00200938cc5000034804c09315c0032302e100022063dd400301b9aec00ba08008150052c8800c080f2090003c08036043fa4002402bd7c00c80806db100143c80f4080586f00ddc4811408006cd00ae9c81946e8ff40022068b80000c08324d7000258801808000bf165c78802c080010d08002090111a100ba36396401a2080427d000408806e08054df00814480ee08007c900cd50800c417d38006e9b9c44004c19beac000208032c9008a208040079e60001a08f877700001480583e55fc021808000bf02effc8132080080500bc98814802f3b800060d3d64001e081739b0001b0801e01a7cc0078059d84006e3e6af8003a0804eaf00063c807e1a0d780048088068003608000fb087d2c801a4dbe5800404761d8001a080028100805c802a080df2b0003a0805a080402b001e1c80102dce64005c,
  0x8015830af44c802a01f90800141776b000340e46a8002686d0340058a96d3400aa080374501c2288028080005303031882a6673fbc025834b8dc00320800b2d0f44c8801608010c90d8b948068d0d494000607774000400261c0002c8decd8002a0802bcd01fd2480660594c8004c0800b5d001d708032394c4c005e16aa9000260f8f5c02f81b2a9c00440803cc701aeac802a354878003c08000f1b4aa00802a0cb6e47000004801c04365c00020dae10000608463c9000344801e0803373009748805408108f50009808028080e2af000210801494ae28000a063534001e080022d58a328800c0367200024032118006808004c100bc78805a0703cc027c080a355002c7480a80f60d403d82498bc002e01f380006061af4000260339a40006119c18004208d491700001c800a,
  0x8000e316fd28811608001e701055c808e08003d1035610800c0c32b8002008003dfb6a2188010080020906da888008084c60900012883b2c7b6fc002c8fb634005a31fc88014a08062fb004e048018027fdc0028080373f0082ec803e08038410061e8806a349be4008a0800cfb019f2081e201f52c0054381f5c001c08049450009b4802408ee6c002c6935ec00300c4874002808063c1000a14805a089330b00007880180803a67008f5881d606526c01980a0d740196688500025a0805e49010a2c800c08007cd003e3c80ac08059db00032480260809dc3001730800c96de88001c080467f039cc08006080040f02b08c803201a6f00004080244d00346880742e1de0007008000ef08001330ae601000e0802a5501e50c804c15552c00d21f54c8002c08001b703169080823c02f400388be5d4004ec5c3c0026e080a1ad00353481760800481004d3880a6,
  0x800737018b8480d684c8280080080099b01b7d884601d8a5800860834ea700013c808a08612730000888382080094905a12c80080800043080078b05c35d0010081714d0028748018081a885000c84809008003d70041ac803c085bcc00140338bc003a08000b3031a10801208005931bc48c80149c040c002a080010d331df08144034298001c08524ad00003080440e9ae8003401d58000080800ec304f6f080120becddd00000480b49df73c007c022d7c04885b088c003a1e22380054155940002c0817d110000b8802e080008908004ff01eedd000e0666500070080b659002490805408006d910c608803808174fb001748804003fb28000608ad58b00003c80205f746c00d2080a1530016d8809664ad8c01000803f3b03ee1481a6081a0050001908094080015d00c70880680802351001498801c0801b4f010c20801e08005f303fe1c800e0801d5309b0d880ba08002dd0306c480760803feb0058088048,
  0x80277700961080060804c57000a1c81aa0800305004ed0833a04239c00540802f090011ac8044077c840034036a5c000e2b3df800700800eb74f8a08800e0809287000374800608025e1003f2080d0d5a2c0000608bfa400180819379000714800e0a87fa5000008802ec6ea24002c0801e3d090914801622264800120872dc00800f85ac001c0800acf02eaac80320b3bfc900000880100800f0d524b98803c02e11004b00809cd90042f084b008000672bc0b0804e03a314006206bcb000180240a0001e29916400600800d3d39682c800a08096c1009e70800804e44000240802b3d000f58803c08002e37457008018034810006408071db011598803608015cd00825c801408020c50013e4805a08c378700004080120800b033c7bac803a20c98800740802cdb0275c0805a080076d0b74c4801e202cd0001c080036d1347a880060804a230267248014080742d000cc48078,
  0x804e17000674808a3bf5c0002e04bef4003806a96c00f60801c271398688022080157f039444824221be4002a63b077c00ae0805d6d004258801c66ebe0002a9caecc0024dabca4008c09fc04002a08016330468c8822e11d71c0016082187d00009080d80c9960003c271c680042080199902b68c805a025b900050023c900078025fa00054cf03980016080033597a2d480140197bc000a0800a3901c6b0805409d16f1000018807408001f75aa640801608137cf0006e48006087394300019880060638c400060800301035430801e08004c10e8224803c01ba44017423207400a80802db5001e3c80360806b7500ca3881401a48180004080930b000990807a080006708001c102650d004608000290c549080140466b8002a041a4400060800ddb0054588046080f517002a2480725f4438006027d9380270080024b53b2488104,
  0x81357f0018a887b891ba2800c408000bf018f60800c0800de51bd008801e0d7fc4000608001330ca8c0800e0802b7b000df4801c0804bad0026ac803e1c231001380803599004d00801c08005c901b9a88002080db250055ac801208005d501dae0800634c12400243195440076025aa00030080002f080007fce3101005008000c7080066502daa1003a080067f314d9c802a08000f1045b28806603b9f400260805beb000c8080120803e290265c480280800cb51d0e14802408001c91b6dd4802c0636a40106032fa000020804423000cd4840211af68027a064cec0012080a1ed0003c080187753500012080993d0087e4802658c0a0002208010a50056ac805a0801e4906f0d8809608008bd028ca4801808005d507c4f4801819416c005a0b97d8001408019c70dd8c08024066f38001008027ef00eb98804a035af4006001c1440082da0b8000da0802c09010f94801012767400ec,
  0x86cbf3000044800a02a2b800240beb90001808066cd0035a0805601b01c00400469440006080044f0212288002aad9a4009c483ddc003c080035b1aefcc802843bdec0018057234002a0805d4101a1608030994d4000145025b8002a0806fcd0098d4802208003f5095e80817c042a4800522b686c00c0a47564000c0813b950028a480540802b6f00276c80060803e1d0013f8800e0ecf8400220800313d8a5d880560b1df4007811a5fc000c0803f0d0157ac8076,
]

theorem S0 : RSFrame.seg 52065292000000 52065292998650 0x411441000111541515451555550451415451454451555555551540555455514555555515555415554515555455451555454555555115551554455555555555555555555515555555551455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555551555555555555555555554555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555455555555455551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555551555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065291991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065292000000 52065293000000 52065292998650 0x411441000111541515451555550451415451454451555555551540555455514555555515555415554515555455451555454555555115551554455555555555555555555515555555551455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555551555555555555555555554555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555455555555455551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555551555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065292 * 1000000 ≤ n → n < 52065293 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065292000000 52065291991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065292 <= b) (hhi : b < 52065293) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065292 52065293 RSData.cov b hb hlo hhi
