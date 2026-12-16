-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999730
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:55.216025+00:00
-- url     : https://prove2.me/submissions/24ce01f3-c5dc-4544-93ea-22fed6350266

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999730. Every even n in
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
  0x800119c107a0801208005810039cc808c42a094027002839400ba080078b10dd50801008011052c91f0800608002a500bbbc805008002d702df1480160802467017d488006080b9ef000dec800e092015700001080340815c410001088012080187106576c806e080a6b500968880fa2fc12400560800185b98bc8813641732400140530bc0016080e83d0028c8803c080187f17ccd0803008002e3020190811a08c569b00003c82660801ec716f5b082920802ec100105c81c4081544f0001b480060298d800540800de5007970803a09ffb40048066ccc001a195938002208079f3000264809662df4800380800233080025f00c699006c086a9cf0000408028100003508000df09525100142b341800040807183000240804e08007c90c600c803e080cce50004a880280804e3700100880442332f0001e028f64001c12ad6400140813ddb0027f4807814447c00180801849046d3c80300a0ad9700001480220917677000030963c,
  0x82296f00097c817a4a9c80001e0806539011ec4836c080006d4c10ec80040800119047e7480022e8620002e080d3210003fc804e0814099000b8880180800bfb3c5508801a0770bc0028083a5af0004a4800e3417880016080281f0ba51c80180803821006a14802a36cc48006608027530339cc825408272e100005c82f2080509f001350803c0800f290ccac8800c080085d0ed000801e08301e100096c801406dabc01188f33dc000608005bf0157208002051f44001608005d11c43d0802c2e728800461abf1400560800e090045e0809402bb18003e0808cb1007c5481f8080059502683480160207600048080004711b170800208006b9357e2c80181a602c00100800751006fe4803c08000bf047de4801e0305580030387a080024080690d0013e0805c112bc8014e0b1174000801ad5c013817cef4005402836c02686936fc0006082f9ad00016880b4,
  0x221f3c03be080021d014ee08150029c40006c7ff338000c1d5230001e0a76f40036031ff800200733e8004e0b07dc0040080076109d98c80260800035080016f07cd81000c0c33880042080025102ae6c8046c61b18002c03b50000060802a2f001fc48010905d3c0006080756b0014288032080035900440c802a0840a4b00013080de08030a3007f7c827c0812bad000d0c80e408093e50048f482b80435140004b1378c000c080006706444c804e73924800500a8d880004080026b1b27c080065826b40048080002f0794dc803c226dac008c08025d90296bc80b4080139d05ffb480ac0acb51100000c80440801df901633c800a08017bf015f1880b608000e908002570ae6ed0010acc5b400180815a43000d148024080f7bb003d74800e38a66801060803167052d0480ce083b7bb000370810c026ec801fa0764fc00280807441008cc4801209fff0003e,
  0x80009d52dac8802208001f700dbb4801e08093dd00b178803c0800fb3336780800e077cec002a08076b5000cd0801c080023b00862880200800d7901c5e880180873d0b000068804002c3280006396d5c00060469b000c0127350001a08000a30371148022051fa8000c4107c000502c7ee0000408000ad0312d880fc0355200026080496300468481120800a610241b080840246480440080552b000698803c0809ce30069b0803408a5e1b0000d8801a08140830002448034051aec00bc080a9c1000adc82800806da5003714812e08066f50209f8804ea2655c005e08012fd02e980801a080153d0010cc801601dee0002a0595d4008c22cd140018087b5c001001e80400360803d7b002ce8803c0801aad05658080140b906800161af9dc002a082f7ef0001c8808a0803139013ac4806c08001fd0d485c80ba10f96800245fded0002c1f8968007e,
  0x81795900067c800c7cbcdc0034080016f039f9c80ce0803659023668812c08001af008980802adb854c001c022434002602c36800780d205803180800a3d0221c880c06258c8005a080c7fd00826c800c0800241a04354803a08019cf0010f8801201bb34003694b4c800380864e430000c8853a080013708005cf0106cd001001a4540018080422300216c800e0841e3f0004e880060802be700385c801808009f7021f94802e080244d00363080960e84c400020808365013f6080345df018002008004e1006238801c20cac0001208002b3a2330c806c26496c000e0604a800ac01b930004e080024100f594803008095e300ae2481080804d2700350482a2047a800312025b44006a0800017080001da2d84900260a4d4c000408009e33cdb0c80420800de7044850803e081a80d00053c8190075ef401ca0802615011180800661de0c004c1f4d0c002c4c3fdc0006,
  0x800b5d04694c8022080229d00097880f608003d1068484808408044ad0010d48042c29280017c01cd08002808111fd0036a880740800c950031f080be080156701b36c803c08059db0023ac808a0809fb30058f884d008178510003f8807e080582b004024800c08001d301bf04808e0eb218004208001b108004b100e5ed000e1932e8003a01c7c400560800a2102da18802a4328e4000c09d2a4003a08004070e17088078065478003c080002506ff908014080120d002af8801cb75f10001a05a5e400402c78ac003208016f7000f388034080007104119081e00800647467a3084f8083f875000060800803881000300878300018044cc0003a080254f0024cc8002080131900ecd880880405a8004208227dd00011480120800049174ab0801a85abac00a60800139080014b090f910018bb6fe0001a87b6fc000a08031c7030078800e0d5b2c0046080162510ad90802a0804357026a848014,
  0x432b5000580800d0300162080cc10096801048b070000ee080224f001eb4808a08001e7366b1081380806e170196e08098080254b00079081c0080187104d2b082ca099367f00000c802c49b154002211d9c0003c2cb4b800f819cb9800a20804c01002f5c800a0800175080069d00b70100380800d8d011dd080040d5bb80020270db80018080d9330038a88022080018500aecc802603432800a8065a98002841533800386c738800d646668c021e08167f9000230815c08067450069088006080046309c13c8006080035b830a40800408003cb5d001880ba6768e400de09f0a801f4080017f01e5e083181b79f00006080044f00ee84802848d79400e416472400066be740001244c7cc0020081081700032c80120802141000778801c080031d23208080360800de5477c24806c1b18fc00204c141c002408013370094fc802a0803f6501ca608012,
  0x8001fd6913d8838e09027c006e08023d500d48081f82cf8f0003c4c433800120813a3f0000f4806c080043f0048bc803c08000b3032b5480220238e00018081eb6b00021080980806c5f001400810609f5dc001e080470f00a3c88012cb70b400440a9afc001e04de3000062a0c64003c069ae400460d02c000180802e97001fb080920800edb0023cc810896b0fc0052080128f00bb08800e0806ca90037ac80220831ddb000228806054b26800b005255800ca0800b7b0134f480780a71da100000c801268c31000320533cc003a06eaa8018cb2956001a008009ef00b86083960c7954011409169c001c0800e4b0813fc806e025f7800460252e4003c03a164000807d0b4001c08000c1080010f3b5af50074080059901aabc80040810fb50002dc801abe9dd800060e7784004e0825b9b0003a0801608004090ed15c8032,
  0x89678700002c801c10f554007808027af000a8c80080800167236654800c0805eb7002314807c0d2864003608018eb00b32880f2080060706db8c802a0741200034082f07d000738801a08035bf00599c821a242a3002e40bc0c800360800ae70ded4c801c15ec94001e089d780018084e3530001c88012088f6cb00009c80202008cc001845e54c00f6080a5c5000e18801208000c10224bc815608009890ed9588352d1d54c001a080024101bc10803a0e54f400180804d050165cc80300800653143c64800e2cf87001ae080dd890002f4808063aba400287bdb0c000646a748007a080062387a0b4806c32c6ec00f60800e4b00290080d02818e0002608000291e6e3c80349a131c01024bf9d8002a08ba64100008480020a51fe700001080180801d35009e6080180a6cf1d000010802e01b8ac0042164b500018067ce0010e0808ee700836481a6,
  0x80122b08fc00800c4727f8008404d860003c0d0fa8006a0803f37001a048030080275f0b8a0482d2080035f035a70800c052f18002a0800841012cd4803c879e3c00280801b31000cfc800e1934c0004804e430005e0800c618e728c80da082caef0007408088086c1001320800647009924813e08000b508000bf04d5b1017a080017501e0b480500800167b2e79c80465705d000260801813001924803c6b41fc00181fa18c00b242aab8023a0808ad1000294824c08018430030cc805a380b68002c20a4c00012723f9400040fd404001a1a6620006608072430005848028081f55b0006e48014031e7c00660800565198970800a081ed67000234809625ea50005008003cb08f0f0807e2be9f4001208187ab000710809ab6efbc0062081490f00048880280f5118007a43df2400f02fade4031c24747c01260ceaf00032,
  0x235df400061a9ec8062c080341900227080281beca0001e08000a70253a480020801c8d00082080340811d77001c08800c08000c5cd94a0800e080017f04567c802a095290000408062db00f0a8801e08005930ca6bc8042080016f059718804a18ec0c0004080052901c53c8020320dd4000a14df4800840941cd70000308044080962f005438804637986c00a808003730095f4801803d9ec003e0225a0000a0800151038424807e0801e2f01d5b0801e0800097080013d18b7e5002c0459dc019e027400002e1b1c2c003643b3a800b615271400fa0800c25004c68820a08040b1009b3482be13edf8009c08009a338c2508030082c13d0001b0807208006a3c0d3a4801e080050b0042f0803c080006d163788808c30fa00000c0807a0500243880400800b7b003708802408001cf187ce080440800283017de8811a0803dbb00111480b804a19c003e0800a139cbfa8802a1612240012,
  0x13306c006c2fa574016202df68014a3999d4024063bf9c006608000b3017318800c08001c1136a3080be08022db000c84803c05d9fc001a1f3bf80028080006d0800199022f69000c51234000f008042610005a080901dff40001803ed90000c080048b005028809608001c10174e4803631b7e000382fa85000be08021e50014648008080139d0057c480ac080030154d56c802a07ee88013808ae82d0000a8810a08a1bcd00008c80040802b7b005f4c801a08021c701ec58801c08008ef1ee1c0802c083673d0000f885bc080580f00a7d080c6081313b0008f480360e3a18000c08003f1007b608060080006b072ba0800e2e020400280800083ce31e4804a080055124aa20800467d898001410b3d0001e0801e4d006efc8070ced8c40062ddbbb000647874880020100092b001eb880220800a6f02b1f4803e080d27f0002f880de5a286c0132080004708001a503ec99018a,
  0x32368004608011d70064d4801e0804bf1000840806e08412f10001e480120812347003d408058080667d006570802c02dd18000c08019c700bf60800637436c0070080010d0610d48014173014001c0804c79000bf4802c07bc4400220800653003f18812808052e50070188136695cdc02100827c4006c08000bf01811480b60804a570062088070cf4ea8047a0800683014ba4802a4271d0006c408918006208000490f41e4805a1af2a0000608008ad00874480060861e790000c8803a0800f17001b2480200b42440168088b16f000064800a080014b01ce30806ca94658000208837fd00008c80042159f400500318dc00121c6348002a045dc400609b9024008a080ae59001420818c026e1800244685c0005804f890009c18000133c33a880440825e010000d08082080022313377c806e080994100251080522448cc0072907ff80002,
  0x8005cf0800641004041002402d3e800a208ead1500001c801c080281b018eac80aa312ba800ee08016d3002de4800219098804865b2e0c005e1c8d8000200802543003640802205c85c003e31448001b618db7c002a08006cd003340803a080689f005c04800c0802b9903a3a4801e021b88005a4bbd24001e914da8000e10000498da15480605b2c8c026a265ac800480801f1b030e0880340806e93007020805008030d7001e4080588227b000180800a61004f2080120809c670081fc80a20800e5d0012a8800e0ad9b4004ca06b54006c01af1c00a801a2d4049e08000bf0b562080d82beff0000c265ea8002cafa54000420800b2938174c8036080044f01891080540818ce30005a8809c080649300031081961aaaa40020080a9390004ac804e0283e8003008013430130e880064a5cdc000a080006b0213a88074080007135b60080fc,
  0x3470a8000604a534038a08006a14df378800a0808d29010fa48012080018d31ebd080480da8e0000223caf400280804dfb0039cc802664b40000520800be100d71c803c1140e400481582740054271cd4000c0800cc7006dec80200dda5c00b2152610012208001eb080023900c40500940801d7b00a944801a092c0bb000010801218b4dc001c0ad0ac00660800061080006b038ef9003e080507100d4ec804e0553f000ac0800cb34efbb8800e4cbeec00420b7b4800060800083080009502c075000a080123701141880bc080064d2ed7808034381a08000208234710000f4804e01aab803ca3b496c0108281db4007809a1f4017608030a3015b78800a08957d300002480780803095075504806601e9d8005c0852faf000110808e025a7c0044208d3c000608004cf012640805408002bd0bfc78803008004d502e8388046080008b4df6ac803608000fb04a7c08140,
  0x68332800080801f0f00afe8805208001cf0800209079c5d00143dfacc00340807525002154800808008590a4f2480a00885d8300003c800214b060004208070630002a4802a854b480046083c8f300012c800e852d60002402910800ea080018509afdc802e0800e710073c880da080229f011bdc87860848a250002388054056c00000c08012c1005488800c02b79000162cdc6c001839bf1c001a08000ef04b4c0804206a43c00460802867000690800c129168000808003b906c6888040095bf8007e080020b06a20c80020580a80012339f1400160802a2509a578802a08a0b4700005480620800b51001960803a02ae7c004e0819b9d0007b080021ed2640052071cb80030080083f0b11988012082af910009fc800c03daf4000c08000a37df46c804208005ad00a29080060800a1f0629dc8042080003d080062b069d21001408003a105c87880d208089b30074a4805e080302300ae188248,
  0x80006d51495080fc088ba800b408001150447f0802c06c6f8002808001e7603af8801a08005b3003f3480300de8fc009608002bd92ac38816cc5577002420802a1d001d748168446ac40004080064100ce9480f01e3b1c0026020498001e0802417045f8c800ad9a448006009f348003620a0b4018e4802b00130080222b0a06b08012022884002008007c9005a1c80360801cc900ff208054080285d000748811e0833fa10004bc80023486680028acba98001e3f0b4c002c0801cb50a9634801e15c0380028227f2800720801b23002f64804a08009f749c0308070d241d0004208013930023dc8026127e2000f408026c304eac88786080018501c17c809208010a303b15880640800493006000801408033eb00468880100801aad0016f8802608018c700235c800408009a90033848062080031d5505a08046080005914efec80f80817fd100077c800408000fb0572dc8012,
  0x8d948027808001cd3094888054d5d52000040844ec3000108807418d870003c3b79b80084029090001608008db00669c802002b394005808001910442ec80ec08010af01da64806608407e7000050800a0801b6b0010a4806c0a2515d00000c813a0859b250001f0807608006491ff194828a0800a750045b0801e1d2dec001c0801231000dec801e080008308004250443a1006809be737000010802808003fb094bc0809e080079f0020448004174e6400140816f9d0008ec804c0809ff500021c81380800a490486b481220800dcd60329880244d26c0004608012d102b3ec80069bd018001a08000890634ac803a79980002ea083a2470005fc804cb3d954009e51cc9800721ea4d40256080baa3001068808a0800ac1001bfc800ea561b8001608007e1010494804a0824ba7000bc88084314110004eb9b174005406e47c00162da260002c049cb8002208006ad0029c480ba,
  0x8069e301a4b8813c20c580003c08000d32b13b8807a0802abb05d7b4808a08046b10301008006080fde5000344806a080064d096960801e0803ba50004ec804470666c002a0802d4d001bf880120809073003cac8070047a54004e0801aab01cb1882b8812598004e080050300492c8096080229f00c45080380810e1d0011c0801008000c14665608056100964000a080002b08000970538e1000e08138ef0011fc806aa128900026023ccc0052100001ddd8b008300080178d0327008252080158f001a1c806cd1ed040054080052f009804801a08001513504f880180800bdd00a14880180800e5d0035a88024081f4ef000200801208000b390cdb4806008005e701c3848006ae6d1000300800cfb08f5f08010090243d00003080202030f0000cbd1d18000680d7640096080631700290080102fd72000247b32e8000807b578001808000c5022e68804804c6880018080023b0435c88096080028356a88c809a,
  0x82641f0000e08046240354010202d810020008027770130f082f8080b587003f608024080004908001b1077ad9002a03632400484c3fd4008c17ef84002e08003d11b3f0080300802a2f02aba08020080038f611660802208030c70005f4811604cbb0000616b784002a08ed52f000050803a0800607012c248020c4d54c002a0b2ef130000088058085dbc5000078808c080118100e74080be080002b080015d06bf95014c0801f9d00519483529ffa68000808016551575e8806405d39000443f18b8009a0800df3303b0481a6bb6b9800422d3dcc007c0800d0f001bb480783c0984001a2a43d8007c0ca0b000367b2bec00680bbd5c002a0800607007900800a0804e37000f6c8042080095f13be8880080f5db80048022768002843fff801b84a873800b2080011b175ecc82120b0d8000a0080224b006fc0803e0b2afc0040080035503945c8026,
  0x8009ef006c9c800c08006fd39e25c80da0802b31001670807e0801aab0c040c807c08003fda8f0cc801a44ca380004080832d000420804a7490bc003c08029a70009f480c035c584004012e60400180802b55009d2c8044091514001c08027530b4c3c803e080635f0012e880480815af3000148800c4cf9c001368bef54011c26141c0046243b100084100009d08f68880021d4c4400300801231090e5c821a020610054c08a40ed0000a88018050bf800660815ddb002f94803c080095900576c800c0be0d400020801d1b0083f88010029ce800320806401001acc800a01cc50001e0803bd1047ff4806e080030105b7988016080164f00a56c80140802e01003c9480780800ad916f04c80420472d0000a0800d01050bbc80140584fc009c08017e9000cec807e187360004808074dd01ac3080241dd998002a08016ed00b1bc80dc55cb8401580ba0c40096,
  0x9b0b1c001c03069c004a08c2c0001c08005a77848188078a1242800c0080247f03f88880181c7e980014081399f001b40801873c270003a09b2440002080094d00698880280800b8d00e508801408178a30001a080604b6320000c071638004e4dfce4006408001f30080948006080064d0e7d688006080147501f914805a0800d8739a788800808010bb000e988004080112d001f80807e08007130537cc81b208200dd0010a08058554f10036e0814e5d00055c813208091f9000470809c0c55a801680805189001388813e12efec004008002830182348050049f7c001008202bb0009fc8038b58944005408166db00031480820f87300042080006d048b4c803c08002a14b60fc801e0f93180006080b71d0092f480844fbc0c0026528578004005adc80104080025101fb1080760986dc015c69ec7c019802492402dc0800c9d00272480e4,
  0x2b108012a0288840260a93fdc005a080f8b30002b0802208302b100018c8002528f0800041d6ee00054081663700136880aa061f6401060804087041568806c080006708000c14eeac1001e080570700eebc801e02cd48000204524400be82d928001e080aa8d000204803c90bd6c001208004d500bfd080320801d5d1b4f248042080233500087880040805e13001500809e080228500628480a20811d4f003c80865a022334011a08028db00ec18801c08008e9d319a0802c05aa48002a080009708002f9029ce5009401a57400b40800125025df480300210840012080ee0001a0fcf7c000607882000720800089080055d03692d006403912c00120d4eb000020b99959000004802e08006179cbdf08012037cd4002a080033701add880a8080064902d3d8800c08014e7001b30801452b36800c608087f7001334818c0800d8b2d218c862202ab4000b0052760002a,
  0x3fae4c00060627c8007008001b75d05b8805608028bb001da480f403938400300801fb50a2e7c800e73f238002e080089f5cf79c800e08004fd03d610801e0808077005164803008000670342d4818c21520c005a08020c5020978816220d87400700b48c4021002576400b0024a2400d2080c93d006c8080040800e21001f98824e080157f002aa480d008000df0148d48032080103f004ad880040a5030003808008712711e08018080758b0006b08028080080f01836080380800445928790801c0802a5f025758804854b89800780801e13004998806e137a0400340801a8907da6c806008023ad0ceb14802c08009a300e24c80c604399001b608693b50001b4802210a0a000080801cb51b3550803c080148d00458880f023570800465bc674005429a4d40078080637100180c804208000a708001b708acf1013e8b8fb4000c1a04b4004aa473f800b805146800e0,
  0x9a0a8900000c80061d6be0000803233001a808007d3119ac0800c340938002c0a612c5000010800c0801a35035cc8800c11bee000581a3790003c546348000809bd8800420825987000254820208030df0004e081da1a112c00ce08011a100173080dc0812f2b0028f88296082b30700008c8082080cf79000d988050080df85000118808a08016550019f4805208413b90002d08020080026906bc308148080047f3acc80801801d310007402ec48000a19026c00029abfd0000a080004308000978e5c850020ba5774002808009c7004cec800e01c63000160800b8d24e7e4805a08111bf0002d0807a5fd7ac00be62a240000c08612730000488044080092b01ade081980830aeb0000508514082529b00007880da0801b83000c7480dc08100b70016ec80541a0bec00124f3530001408027b300c7d8805207a2a4001e30172800240800053080015b1422c1001401d3d800ba,
  0x8a69b50000e0850a0816b830015bc8034621b64001e08007610216d88048081d4af0007c8801e23d1bc001a0804a8700134880340800329005280801e04d364002a08038530529b0804408a57190000288022080df5500014480080801ca3002a1480126b16b00018706c40003c080205f001588802e04383c003608038cf0121808030080db550008a0803236ef74002808035ef002e14801e0807b01009630800c080e58b0020b880188d0a0800480800011080089b1308a900300800833124d88805008009850047a8800cdce7400070080026b1016a0801442875801ae080233500768c80120952680032c18eb4001c6786fc00ae080033d0c6b4080ba5561ac000608001d3008640801a0802627012034801808001af00ea5c80be512be002600812cf7000c20808e14660403082156ec00fc080e9d70008b48034080014b0197dc806e440768001c28e900000804c9f00022,
  0x21b680004084900007e04ee4c00480810dd10005dc80201daf8c002403067c0042081c9750001d880061bbb4c00180800c3159560c8006067ca0000a0d076400480268bc00080813a9900042480780376cc0052107208002696620c00400801c8d01dfdc80420801183075468802608044c900f8b48006080011b015730856a10000d301aaa4819e0806341001d20811813527000080800a3900aae0804c047f2800020801ff3000a6481c6089c845000018803602a6540018080010f01317c802a08000b502b308800608047390008ac806c083dfaf0005ac80420d956000240f81d8000c08033cb006f00803e09377f500002c804208000ad04ba0080a06eeec0003e08015c10db49c80b409250c002a080078b0bfb2880040800c2f002b80803e0daffc0048080204702b66c80060809b8d00053880040801d7d084de0805a0801bef0746f4827e0800a3100cad08288,
  0x80183b00dd4480040800bf50daf94814cc01214016001dc3402100a4f4c003e08268490002508052752334002c69cd9c008808cb35300005480549527940420080021d009f548012080e2af0064f8801411a110004608027370177548060a258a4000e08029e90063f8803c080217d0196f0801c0802b3100a4888008511d08003c287110002473cc78004e08046e5000ac480300800b6f00baf480481d78b401ba08080c90117a880420bfd24000802285c016864a2fc00667529980118064ed8009624fb94002007b1b40006078970004222c13c001c24da3400084303b400280e586c007a1db120005813d67000fc3400980044059fb0000a3bcbbc00e402a624028448113c00162a546000f608009eb0024cc82ee08002d7053958818e05f1ec005a,
  0x80013900b704804e081bf29001318805a08008690119b48010750bf4001e080c7f9008148809c06df20004208001cf0885cc801208002879d55888020080735700d408802218533400720814227002370800c08000a30dda1880320803e3300044c807008002a508003df00e37d006e046c18002832c0e8002a07037400c208011d70019d0800c01bff8013844205800820817e7f0000e48296022558002e2e9c440036105390000608013270a4ed4806c55f9a402180fa09401d408016d9009e8c813608069a3000d38801252c77c001808010871bec04803808033ad00427c806408163db002c4c800e075160001c088d7510000a88048080035b01edf8806c080035f09d68080e60800c5b0307e4800c137f84000a29eea8002cc05830001002f8b0002c06d4f800166823ec0072080038b04141880360583d400320807dbd005648802408033c104073080d2,
  0x800617002b3080640ecc2800bc1990100066080177b001cdc802a0800aab0097f0801c08000c7080013708a52900980875d8000408007db1b0660800e090b5b300002c80345ef9bc0062082425d001228813e38255c00700a8cb6700000c8012080071f0a85e880fe02f99c003c188654002208030fd082b6080b4080475d01d0e880380778d8002208006494c701c806e080082140df48802a470824006c0803bd10008e4811e080051700cb408026080067f05d94c81b608001cf0398788342080198124f53c800a044a3000180801a6900da40804808000a708002a50964b10050085c4b9000230807c0805045026b68807208008831068fc814009857c00ac0c885c019a09e138002a061c6c004208048cd00fd10800a080707500062480240542ac003208025970176f0801c080028d6c8e38804208009c700291c81800808e5100426c84ca0854f35000040800401af28000208081df0007dc803608000bf4b36988042,
  0x267fdc000c0801723003c74806c08001910786a48096031970003c080003b0948b8808a085ce40046032718001e0801f1b003eac80d40841eb100035c801608006f7080f28801e08011830d23e4801a080082305c4f8802e0800bb700285c817a0812c010001f88014029f0000ac05e818024e04346c019864e034040e0800cfb09934080160809feb0066cc800608003970044b88042061eb4002c0800347103ec4801e080017f00b0b0800a80cbbc001e080023b8d2fa0800e080814300040c800a0800095080082702199100482ed16000861fc90c00820ab8d00024080085f1cadd880360603cc000e026a8000600fe140008e08581c500003c800808006a320fa74801008005cf04b2dc8014081413700180480420812b3f000118828008169330001688018179a48001208231670001bc801e0800611037878803c29de40013206702c02ae080009701b20081cc2b6e1800bc,
  0x8002410611e080660800dd50d4a7c810c08230b100018c84040524cc03905c9d3400883c9fe4001879c4f400320800e1d4d02f080580657c000020800425005404804e452c2000220943c3500000c80440800fb550668c800a0800d79002ac08020080a40f00218080040807dbf00f228811008baac30000288066422134001008001bb00d5b480380800a3d04ced48022160608000c080033d004ce080620801aa702389c8034146c34002c057694001808042d3004d14805e2e227000300805341008bb080366ef1b40012080114501ddc0806c050e3800540800709084540808c080694f0012688046081bdf70004d4830c78ecc40014080681700095c80a00800101080019910be65001820dc2402dc0803d7501836c83000823bd500009c802063a894005808024050038dc80380802f4500061c80a8c02224000610331800100b2c08002c0807c8b015f80800a02cfdc0020,
  0x8181db001fe0809008084ef01014080d2080056503b544815c0813df9002004800808011454d7e848046dc8048003c08000591059f0819808000e3080017f0e3be1000e0805cd100029c802a08082d5000250800402cc8800380fbeb8001e0847ef10000448010080007f06507c805a0803ba7000438801408001a363b000802a8b6c64000c45eb64001e0bf21800640805a0d00efd0829008003f10070d081ea080404500af14803008921400060b4ab000380865fc900014080a20bb1599000004813e2d050004ae0800241029db480140851625000044802408013870bc98c801808353ff0003a480220812aaf0000c0805ca681b8001e28b74c00040802abb00b1fc803220f96000467fcd4c001808083690037a480260803119016468800408059ed0216f0806e0442ac00640a89cc00064ff560001e08015910077c480900802011000a74804408000710b1164803c08021f50007ac80c0080314300f4f48012,
  0x80141b2ef728800210361c0012080e37500148080529be7940042161598002a08016eb088b9c807e0801bd7010b18802a0800e0901a25c801e0800097019848c08601ac2c0022080ab5b005a48816a0688e4014808059ff002b44803608a519d0000188014080085977d070801c08006d30074b88002080041b08486c802a01d2a0001c03d8a8009c0801a21087ed0832a0801acf002bec813808287b30000b4800c040fd4000208001eb02bc1080420801837000f8c8070080095901067480aa08012af388a08808e080004321798c80425368f8000e0807c49000484801e01e2200010080562302b980800851f790007808f6800016283f5c000e0805a010075b8803a74fafc014c0801db300c8fc804e0801b4702d8b0800a08004bd00fda4800c02013c004a08000ad0cf110804208008db0bc99c80cc08002930800295044d7500c0940b4c01240800b1b0015fc80e627e4a002b808080bd0003b080e8,
  0x9137c00100800eef008dcc80c007cf44002a0ad748002c73bf20004626be9c005002927c002808ce4400680813a6b00091c801c080124102097c8086024fd0006a292c8c00bc08033d300205480a00800443526be4800208057af01f900804e0c9933d00000481120800f7f266ac083620805bb10002a48024083a42f0004e4809c06acfc003c1b1ad4005a120f7000cc0823a8013008021e9041bf880565c008c008208028970034688006020cc4005add5f68008668da24001c09384c0030455484000c08262c900084c80aa0805ea5000f58805227cef40056d67f68019005d6d8024e0801eef004114816c02634c002c0b19ec002e0800139080058f024fc100120803805010524802a08005d5012588803c0800fa306c5d0804a084154900028c80364f7ff0015c080025900773880e4028250029408d3a650000888040,
  0x3cd6ac00049bbf8c00180802221078da4800c08017950009b4801e025140004208002ef08002f50073150012266c8800600800f31009c78804e087165f0000248008919a74000c02b76c00ca08001f300a080807206e96400980d27e400160806a4b0228c080b00800709077320803c08004eb9ad678803c0806e8901267081240800071080026b022b79005c01d890042602b3fc01c60709c800860800d8d0015ec801e115450006a08197b1001d3480926fab38026201bb4c00300956c130000248012058c5000260810dff000734800408060f501b1bc8006099ff00048084ac110001e08044080009d08000a72073690174080071f017cf0802a080d5590028548030080015158567480182c400400460803e570011408102080154102241c82d0080149900ac7482c60ba5b00024c09c3800101d2d2800429d830c003c0806c3500021c80a208008e900970880328c117c000c,
  0x809b51003024807e0800649008be0803e169874000a080002508002411679710020266f3000340f42d8000e08251c30006ec805e0af0b00080080045d228cb0803a0969bc700000c80060802ecd0072f080440801ad70110988082587634001a08016af00c8b0802e01d16c003668281805221bedb4007420cbcc0004485034006608007131ef288802c080062b0029b080540aa9017000008801e25b7f4025e08010a500551080100800a7f1b2c108008080046300ae20804c080094f01e9188006080e07b003a4480740abe8c018a08001eb0252c080145fb23800402c3a180042080006b4fd0ac801a08023f305e420801208ccce900002c801003bc940006065310004809018000080803b45011cb0805808004d5026f4080f6080af1300924c81ca065d400442095210d00000c818808558fb000344802409f67030000148004433b9c005a08092ab000198803c08006b940aaf08032,
  0x38374c018608001f3026d58801c080015b080070900e011000c08008291aad688002d6e4dc00300c09e29000004801c08011a73cfbf480120800805087cd8801e04e33c0018080032b01565480205f863c009608005cb00c4c0811e16506c02a2347140036008038dd003280802403e438002e081495f0001a4806e0800ae500eb00802828497000182b758000080802cb70041308010085e2cd000030805008555c50000b0802e080114700356480420bcbb00072080029501f26c8050034f04004e08002810508f0807e86943400f609e59b9000008802e0521340050080389901717480160800f170028e08014080056501a308801c08020c316e540804e01df7c003e08016d30e2838800408000c72e7d6080e4080010702ab5880660babc403660801d6301134080ba08001b72e6a1c81a645e900024040508000d6c8556c013408f28c700001480c014aeb4000c13889c001c,
  0x22845c002403f5ac0030029dcc00560804bdd00081880220802be701ad6c80740580cc004c52edec0002080030504b2908034080025901dfb8801a0801c4b003b74812408014e321642c804e070710005c0837679000548805a08003f11032ac8148080668b0022ec82c478de24012e08113950005f081240ea8b8012c01f35000b00803bff01a7b08130020550005c08049df0057b8805e19a3c40018067bcc003e08005d5002950803605b384006a080038f01fa7080aa083344004608003fd070470806e080052f01c3dc8046081f7bf0015d8803801f478000a080927500d05c806e0805c870175e880480800e9b072f08804211e9f404e6080230b0039b881fe247fdc00160800cf700d0e080502cae000046080546b00a3bc80141493ec00d60802e93007920802a08027950007bc808c080c55f000d848022dc9ad0003cc262680006085117300003c805c,
  0x80098903a430802a08013f9001b2c8060080015100b60c803408009771686cc802a08005d11ee280802026a04000640801fe1000918824c04abe0015e0ca8e25000004805a026150017a080b82d00224c801c0801693138204800c080a87d000564804e0817e2500129080ae083669d0001ec80141c86ac001203b5d800184a65180112ad5b84005a085962f000060800e3a32ec000a080055101f470809808002f9014980805808000650800067a75bf1026008013691eff50801608033470012b481e0021594004407eff4003626a8b00010080201100861080320b0aa400220de3d8006e08000df4d954c8364080349700059480665e2648002c080013908a5e08018180f5000b212b9ac003e35f170000c497b2801cc35352000aa7f6c8400dc08024bb01ae7480444c24ac008408b5f0f00007c80640808f5900051c8008196744003c08731f30000948034,
  0x80008322d1f081d6080025708002ab04b64d0030712fb401060800599058218813e080120d15228c802c1baf64001c080007117a4ec800608000e308001cf02a241003ea6df7400220800425009f008008080082100457080300807ba90057d08016103b9c001208000110ff3c08008025f9000964c024400040800e4b009ad4801e2694c0007408dcb5300005880160800d2d0175d480620b0218016e080010793bcfc81189555cc02c00803d7503e8cc80460800283009690807402ee38016204bebc02e00803b71002a84803608009c700d1e8800c080008b62cbe08048080ab0700153080320800281015e0c802e0809883002610801aacab6c00100a4934000c0802cb3014cc4801410c054006ac8f4a8003e05f17c000a450c18002a01b41400620801b3700578080b209777c00960877ef30000308098085725f00014080767cb2c4036c08187ab002064800e085fa6d0002208048,
  0x80003d0fb5e0802634378c00780800167307f54804c0800419162ffc80120800de5001f38806608148e70000e48104076f24005e08000950800199070ab90018081b97f0005b88066081dd0500024c8252035ec8063c0806295004c80801a045fec005a080011b080012501f2e90018065df8006001a8d8001608009ad752afc80022b06480030080006b080061f056909002808391130004f8800c01da30004a01c93c000424e544001e07b588000819e35800766d0e2400900800bcb0029c4803208004d5005288802408012730d1e10801e08212a1000094803c0801e2f0007648018dc0e34001241a75800ca0806c9b00a7dc80ce058d48001e080c88d0001dc80040816949000ef480080803cd10051f4803669bde800063ad7d4001c0b187c0060296574004a08044bd019480822c0a1a48015274aca402f8080411502ff04802664d278003608001991e24148076,
  0x8000a308000e906bf85000a081bbf90011a0800809425003c00806f7901649081a808030ef01d400813eb1398403d403a7ec000abaa2180026033874000a0802f830018d88018081bf910010f880085f72f800060801cb7091da480640806ef30002f48038084274900055c8030093734002864cfa4000201ca50000408032ad000d0880240800949c0d0e0801e34e69c001a8d44b0000a080266900227480d4080044f030fc4806036e46400180800a3139683c816e43dba8027008002ef080060d007089000a08379190004148548080092300554c80060917f8001e13a614003412ffcc007a08000c50121c080ba085038300008c805ea275f0000e05a07c0004080092b3ba93c806c08010c100272480308aaaf4000c01b95400120800821ae2688805c38144000040804e0b02239880c22b81c4002a08000491d3da0800a0800ab5019dac802a084dc75000048806c,
  0x8000530e9028802a08003f10334a4803c04e684001808008710b712c800c080098915cb4c80025800002c30ccec0840800bf5002ab88060081fab7000398801c08173f300060080180884c350001508014021ed8000a192504000808004eb0a7ef480824ce78000140800be17ff2388016022104005a080f2a70038e8800c1737600038080d495002d5080e8a91d60002a080ab710053dc810e0800593003b70834208005d5004f4483de0807525001bf080fc080028d00ca08803c03de00002a04dbbc000208006550215d8801e0800377082574801206b7680048080085f0039388094081f4c900015080141795d8001c0810b8b0002d08020093ef0500001080420801fbb0f8554802a0812c950011a8800a0e26bc0032084da00048650bf0000667b34c001e059698001861d0d8005227fe7c002c32a8540018427964001208e8c99000028801e2d01cc000c,
  0x801d89047e8080060802f29000bf4800e4e15c801a208037c904cfbc804e080563f0007f8810e08017631944fc80480800bf50187d48066334200002605d3ec009c1e446c0006080015b00c650803027f5f0007e08d53d300007c803c11bfe4006a0800ab5011598813ec1226403c264cf880004080179f005ac080140814ebb000ef8800c08009f703368080cacec39400380edd6c00240809cbf0010848028a0f95c004e08001750113e88014024560002e0941fdf00000c802a080092b0267f0802c024fe8006c01bac0016e3bf4dc0024080048b01099c806a085ce1900025880140800d8b7599a08016028e540014080ff0700046482640b4b9c05ee427a3800480816a15000268805e0a0729b00000c80020800b9332c3c8804009473a700001880360a2aa40024086253f00015c8036080fd510011e88020080cf5f000578800496f63000063d5c0c0066,
  0x1880d00102080236b007cd480020b1788008a057ba400240805dc1005d2c80780811abf0000f4809609923000e20800eb7001a04800c0800eb1001bcc8048080c69100048c80140851d6d000194807608013670bbbf0820405059800b602ad3c000a01c72800020800fd30016c4804e0faa7802880aaeb81000008824015474801440820c63000070807c01c12800920e5154002aa0ce40001601ae5c00480807489010d6480420801a35000f00804e36c2f401860838c410006d880aa0802b970022548024cebf3c001cc58e0c00480837d81000054801408ca09300003480a60801d3f064c8080300809589001f2080780802359039f90820c0818b270005488010913cf8002c0800083141f20801008005cb0583808020080026b05b0408022080013d019644805a080232906c1f88224080048100340081d808001f302685080ce08013df0208b48012a4b390004208024d900077c8046,
  0x801db3000f4c81c8114dfc00ba0800043080010f1643b10364080076d032fe880900800137112848801448f2e000760801885222234803e5f3008001601b23400082ca02c004c080c32500045c800c080107b001eb48008080008b08003f5037ad500160826423000a50806208d104012c0855d4b00029c802a0800f0705aaa080340803b59007d588006080067f005a24800c0801093003714804e3c2fb8006e0800233015fc480348445cc003208cf5002082b2f00011c0803d21000f08804e077e1c001c09011403e018209c0078080075516c9e4804207f9c00070080071f137d6080540b26c800cc080267b0061e080900ee3800056532eac000c081a24500008c8012082c6110005f8804209e3b4007c6791dc001a034c7800880809b3500b838801211b044003c082494000c148aac00aa69253000280800125046c80804e08021c7003c9c82fa,
  0x565a400180f57fc00720800f43023220817c04cc28007e080110502b72480d8080109118374c80c0095b24000a08012b500b9e88060080125f022bd8802a08000ef34121480440287cc00a20807e01006d88806c61687005ce11ad74008a0806b23002c40801e0802063001cbc802a080123100baf08044080025f0086c88028080036d7017d8803e87d51400280800a9f007adc8018080011b080013d015e1d01aa698f2800380800c95061e68805408001393fc590802e07443c005a4ed4a0003608009c70d152c80145314c4002e08011390011d080080ac2e000520852f6d00003c8008080599f004154801625e180003208006471d671c800c0805e690004948024084d9c001008004a30135e480260803463017210801c01a1a8000e081fe1d000904806a01e168002a01fb84002a46f980003826cff000460801f39003b4c811c079204006409b07f300000c8248,
  0x80b10500a83c80320e3a10001e08130eb000164803008065e300033480a2080c197000fd080d8aa20c000700800f5304e66086f87262b0000a08115cf000e1c80065640f0004a2cc74c00120801ac9003838807008105f100073880140800e87003830815c0bc378000a7284fc001a6bbc900010080052f04d31080123257ac001e080004708002513a4b5100080801ec5001180803a08040eb0007748024080098500afa480063ec8f800020801eef004354804e0808b09005168803a0801537004fbc80ae080d1030042d88014080013903c220804e0800e5d00d99480b234dca00254080188f00bd68806c26bd6001d4080003508003010756e900ca5c8bb404e007af94003c1d81ac001208098c3003d088018080e8690001c88020109e0800300b68b8005201cca40038942eec005e2d937800123c91d40014082790b0001ac8066952970001e08012970d4f0c8010,
  0x487d400242140d400660800c7700d54880800cf838003c08080e10065c081001515c0009e08052a500032c801c080075100468c80660800ad9022980804e04e804001408096ef004b14800c03ef0c001c079fa4006c09c834008601ff2800165e81a4008c0800c7327feec80100be53c000c7aa354009c05f784043408005770109ac80060800641039da080180800a57012010806a02169c001404a9fc002a080141b0031a08016061c1400120822e19000150806c0800c0709a4e8801205ec44003e08019c70012e88172080074f007314820608005292396f882d0080bf5f0007788006053614002e0807267007620809e01db54000608073c10021b880042ffbb00018080006b03786080240895117000018805c08001a560b4e0801c08259e1000198802a0fe754008a0807415009c0080d22bfbb4001808001cd009c9c80266112a00016,
  0xe907c004404f3e40022087f90001a0283fc000c04143400100800b7b00b994803212f380008408002ef006518817408013f30bc05081f26a7264005a080004f08000c704e869017e0801a170d3944802608001cf04e4d08012429b3c002202ae880092080016f00db94801e02b618004620154c000c0733d4006223fd80003c0522b800dc0800955008970802408033cb007cc8808c0803d370006108058080012537df4080d80809c67000f3080660800bf56a61ac800e2e35f8000a08d82ad00002480e4080046905460c801a08045f7000b38807e02b88c001003a3a4001208807a90000d88066dc878c04400838a8900013c8066658c400030479c60002e0686c40078080c181003024806224c010001c02e6f8003208045770017d481080820fdb000164819e080102100b52880be3510fc000e08003e5955e508066080856f00b2c4801c,
  0x938f8001008017b3001518801215792c0036b5f578006e080d9810014fc811802c6f402ae08067ab00a2e0801004dac00054090b077000018801a0808baf00137c802805651400060612d8004e7c899c00e00800161080019903358500c008016c3028204805e1b5a90003208002f500f40480040800293028704800877d6d400700826d2500027c80440800607020b0c8190080094d0021fc81d008482c009a08c01fd000048804a9119440046080022d55c45880080822c15000208807c080c95f000210805408001f3033df8800ca89990004808002a10091e0804e6147fc00260803b81001598805a0812dcf0001e480bacd78d001980a676003cc0800373008008804643e24c001207edc80026080028325a4f4802a0805e45001eb880c6080049d0120ac800c04b8e400340268ec00ba08000ad16c9988102040b540282080010d733a70800c0800305009048801e,
  0x1364c0007e080006d04399c80124b0b20006c807a2800340a086000420801ecb00bb14800c0807a27000b04800808000c1084d94801e0e757800de0801349009c2c82460800347063850802a18fecc004c1e972c0098080574700b6a480107d802c005608045050279b8802e67a3f4003608019b500138080180802467005c1081d60801ca300c05c838a08003130a9af0801c0804c1500724880240d8930004208125d10001748008af70fc002a021518005e0a2d2c00720802c090425e8800201b6ec003608024790038488028024288001e5c16fc00020f1a680034097920007a0819c1b000724802e080006d0cbbb080780800335161160801e0803e65003804804a379a500130b5e15000240802077102af88090022878000c080a5d90002d0800205e33c005a0557780160080385300d758802ca91020022c07957800c8,
  0x814ae90000b4804a03c9700012a3c4840006288860001008003370fd500801e08001859efbd480aa2be4d000641df3b800620802a97088834803c046094004c08a96e5000024820413512c018021831c0342a0cde80030273a08000808007e10066988052a69f1400140805bd500d64c80360816c2d0007a08024029248014808dd515000018808c08007270a33f080c016b4d0008401e0e800be081399700195c80320802507001118802a080955700307c801208012410b74f080120fef240082080098f06907880324ec15400a00802a6d0141cc804e06499800aa097e5a900001c801808014e7005054810c080002f1338b4810e080041b7080f08174191f8801ec0807eb900021083060bc31c0066079518004408006df4af230801e080069d02f21c80882b1a54000808001df08003df01208d001e0803167001f88802a08008f5013c3c805419cedc001e,
  0x803b03013bd4803008002950618ec800a08000590ba930806202ca74001c080268f020e5c80360ac6c8007408000b503c7c0801e080529300286c80a627109800563cf4c4000a9aacb80252080036d0c8b8c80860800eef005968816e080941300032c81a808008c31ceedc800603e730003c0f5ce8009c081281500186080080814b19000e9080429b9fd400300802b5500a9cc80c608000294ac4a080123154e4001e04d900005e658f2c02120801543005da0808a236edc001e080127100929080586f276000062e58f4007e1ab0f80048080ac9d005da8802008001c900d65880122e333c00460800565002fb881820802c2f0022ac84b002cf8c001610a0b8009651a0a4001208010c101708880060801b4f023ea4806c92af24001408ca5c005808000c7080010720fb5d011a2259a800bc0824f5f00055080f4080094f004ed8802c0f0e500016,
  0x80023b6176f48018092d2a900000c806808051b90011b4806057b074050402ff5401960830631000450816e01a8a4008c080fe40004080076d8707d4801801b0b4000808005cb004b6480763ec9b8000e0800e9b00e3cc80e8080065b0033b480061bdf50003608001397efcb480800802f09002b94803c0805297006134801c084b6730000b48008081f5fd000254807e080059503cfe88094a51440003008003d1042ea080120802b6900318c80f008019970065dc804204afe8001e088074001e082b7170000608024080135d380dd8801e08002b3063dbc802c0800c250207dc805409c46c036a9fcc1802ae034e1c00706f9a8c004e027750001a1ec49400363916d0010044f91000720611f40018080013302f0c480140800061cac054800a0b37c0006208423950002bc807cbee234001a082154b0007d080cc063208000a080069d07ca048050,
  0x1f2ec002e080003b196cb080546a2d3800140803373000fe0800408021fb00cd0880420359c4002a0800445160440806e0800595031574806418b244004a080260b0038c88010080016141f3e880120968d0900000c80780814f5300050480ae08004d50043c880d41aa110000a080dd690004448036084d07d0000308072c06e6401a62a9be00040087faed00006080aa26372c00a208030710068d8800408004cf013e008024034968008c080088301dba080280800b1b00717082000800551007630801206681405d02363fc00060805ba30005808040080792500cc00806008417ef0000c080440fa6d8007004cfc800380800047080007f0cec99007c08914110000308036083ca030000cc805a080af8b0034b080f0080025f0ae210801a64cb94001208077030016d8803c080061f116960800a847fd4000c080022d08002e30101350042080001714a2d0802a0800b5d020cac808c1f0174000c2897b40064,
  0x80765500102c801ec3e0880026235a74005a08463b50000888040080316d011c28800c083802f000240801e08000bf078bac801a089716900005080f44f87c8031a081520b000134803428530c002614b480000424ca38006608bfa7900005480e4080024102e7f480da0815fa1000410834808004e11e56e0801c16ec780032064edc0018080078d045f14803a794fa000082ad390004601b714002c05d824004607fce0005008003590464c0803c10dc98001e57258400160801051389a60801e4e9cb4001408011f51dbbec80c6333b9002e20800b9927220c801e080894d000730800c0801d5d0a6778801c3f58e000b4080392f0009d880180800d13162a08800602664c00a2080013d96ba48801408124cf0002908082097c37b000024804e042db0000208adf7d00003483c00800133080024b0ea43d006408025e10041c4804e12a458006808065ad000c288036,
  0x8039eb015ce8805408001af60efe080b408078790005d880ee080040f99158481160803f0b0023f080c052b6d0003c22f048005a080364f00199c805808358f1000294806c0814cd10000cc807202d018004e080158f001cd481b0036fe402ea08005932a264881d2080017502b61480240804b85004ac480120258a8002a081b74b0008ac803c12e364001442c6ec00703e5f1400ba11f37000b608001374013d48012dda620004cb5f72800629b54e401200800dff11f83c80520800a810044a080980880d00078080065511d58080420800eef0011e480a00805dfd00030c800840bd1c000a1da0a8002a58cf8c029608003fb011c08830c0812adf00400080100208e000c0097c2000de8ae0f4001a080327b00a3d0801e025b94002290aef000bc08000b501dd5880b870ab68001208007c3009e4c801a0803109035210800615acc40088,
  0x804be9000d2c80060af69800b086e86800163ae2dc00b002eccc0036cb7880006c1a09c803108f4e2802540c382000ac0f2bc800502ed5e800460820207000c2480020a058800c40800755415d70826c0801f39030fe8800410065000080808e8d0088a0802405f698002e0800c730e42348018080928d0017dc802008050470356ec800c48b47400e20a887001a6080026b10e17c814408000a70375948094046d0400060801f0d01a778804a08008e91f051c80160801025110ad8802c0f5dd000180800329018f2080820a941c010208001af0285788072080043f95ae1c828e54b8f80162327c84000c13326c001201e4980008080052917b628804e0c4f0c001e080456100e9b08054be9988002a04e9340004085e2f7000084800251fec8003c08006230070d0806c837c68003628f9940012,
  0x803d21043684801e08fbd8003a1ca2a4008cb1a78c00280904ec04a60843a6b0002b081c802d4a00042087690f0000dc801e0334a0002a080841300868c806a08008bd0a135880060bf18400540630b400b49c5cc4000208029230c7178807c071220001a9b8dcc00821b93d8001808085d500256880a8080046374e068800c21b430002c08007db0153b8801e080adf9000274800a02eb1801640831c850009208042ab101c001e08009590dc820808e0801f4b0e8c14821008006c5002274806c08000833bf1fc823402b74c000222bb20000a3e38bc01800802e0301ee1c80ea08015970df2a88062024e14002a08012bf0019608064080d0a30004688020343b380042083de3d0002e48012578330000ac235a400c8080033500a4548024080055d0653bc800609ee5800a2080009704c804802a0800c5b037ba0803c0801da50d9ef88022,
  0x805a1f01a9148004b1c69c001a03e6c00022080916700d19480360c20d0007a0800c6d3ff73c80040805cd10072cc803246fd30000ac6a2cc000e24d48000220801d3900cc8480bc667a74005208023290250208320081ea390003e080ca95e70400ba061698005a059664003e0800371111e7880123e38ac000465e1dc00060bed70002c1b07b8006034b2c80012080930b002bf4803c788d8c0006acb4f0004c08000a719b6a8820c080051703a100826239861c02720edf5800220812bd10009e4803808034c90009748040080219514304c810a08000ad01c930800404f6980042080025fa6a1e480b408012b500a10480d2cb2de8001e0800551008b74803008069d300153c805c08b0a8300008c801c16cb0c001e0800a99004710802c0800f4f1944c8804263f3f4006634efb80036131e840018080008902c0bc800c,
  0x8038c9020a10804c13b8580146158c54015408017c900164480080800f25001f84802806510c00ba1cd430002c09836800189e2be80396080283f00df8480180800ffd002914802e400a100030097f50003e543ae40018049bd4001c0800125b8ca1c80800801cf901c2dc8012525c5800420806fbb00c5848028080003b248a84806c08012b91fd82c8048080028716668c814a0800f0d0113b8815832d06801000806fd70040c883021e3b6c00220248a0000208001f3018394801cc2e3ec003e0800281009cb880280811cff000258805c0800709021c20801c080120d06763880140800ffb11ddc0801e0800c9533395c805208bba8300006080120b2944019e080007f0bbb00812845bf50019201a264003c12ed5c00fc08216490011cc80040809a61009414801409514f500002c806a08004eb38bc9880500a5896d000008804621d68c0036080008b02e98083c2,
  0x8dee4b00001880920808f8300050c800a08bb19900009080324f9dec00303e2f0400120444f8004e0800185025784802a123ab80030080041902ff7880fc08003ad004d808138080470f0012d0847422f3480120082c69900011880040801d7b01b9608042080023b0156e4800208c65bd000068800c08012cd112340802e08010e7007bfc800c08168df002c1c801e081f900048034500003c080031d01e828800801a4680028080a9bb0002888024080010f00ed60812603decc001e35410800bc080202d00cee0801e0802c9301133c800408399cb0004bc80145e19b4006408003dfb51fdc8036081b5650006c08042080006d0ee95c805a06b4a800181000a3902350880540800095018870801a0858ff90000348010a2261c0030019f5c0060095b7070000248002051e78005a02bfac003a0800233007f5080840800083bd5bc880cc080065b03f3f0806e080027708006490089a500580828dd500006c81fa,
  0x43f37801f808032c9015aa88604233fa0006c08000951a87e8812c0800815002550801276e4a4008c0800097080041b04d2c5000a01c7a00002081c14d0012ec804808004c700ae14801008002512355b48002080d3eb001dc8800a08009ad4643f4801e13f7580098099ad800280800e2f1d23988038172708001c08007cf054930800e080013900d0cc805a0802597009be0804c1de0f800d4080008b504e208046080015d080021d06a555002003c7540048573a7c008a080793f0099d080be080325d001a1c805ad05780005008000b5b15920816008001c901902086320ddaf40066061d30000a028b0c002a080c8810002888044080030100a400803a0801c4f02e5cc800e0801a0500095080a6080d4e700648c8008089acaf0000a4801677bcf8008a07242c00180800595014f0480622341a0002808000c501e4b080c224487c003a080ee190003d88080087672f000118802a085594002e,
  0x8b4440132080028161f510811e0807361000b04815c08042890006b4825a4937480022080028d5a4bcc8030db756c0048d59ffc0032080018d0123b0807e233a5c0040080aaef00261c804a080195104e920801e080129701abcc80de080e8ed0013d881f208062fb00211c800a048ed000726b59bc00080883c40082d451e8001e0d14fc002a08e44ed00001880980800b23002728805437a81000420254b403c04eef7402ca327128001608051c1000dd4804803e7cc001e080003d048240800208022e10006948042083c3b900011880288c06b80008082c0f90003f8802807c5780006305b14000608003b900af5080320cfa1c00f4080266f0007d4801271e50000380d2a9000040802fe7003d98801203710400300800a5700da7c80a20800107025bc080540803c11004398804a0803d370005d481140803a6d003af4802837cdf4001a,
  0x80c0d70003fc80a40802be7000584800608234b3000d48801e0805df10028dc8052080002508f478812e080bd3500052c801c0800f67443de4808004a7a4002a08003df1c5b00800c10ec2800360945040196080071f134eb08012080259306a404801408055270064ac8102804d0000541bcd1800780a334800220800d7900483c801a090f80d000010800408154d90000a8800e0803d0d00e6e48028028c74025a13f8e8007202d65c02160889b800661fb754018601bca00028210d500026099dc4009408016eb014fdc805a08030ef0008e880080801df9001828800a31ba7400600800edb00cdbc80060800ce502faa8800c034860001a03e03c0054362bcc00342749ec005a092328001816c2d8015e08001f31ae23480a60851b2d000090806e792e14000a241ec00060080007f080010129bf81000c04066800c87cad680042,
  0x7e8dc8004c08005e7002970801e223d94002c45f38c00346fafa4004802e79400bc0845b75000424810e217870005802ad80025a6405dc019e08002a505fe9080400800427bf1450816408003b3056f48801008002953e5b4880140802e93000a0080a05c1fc0000809bfa4f000010802426532800c61a1fa4003c087e24100003481f208000c75c5a80805246cb3c003c3d0a94000c0802f29059cdc804208074fb0007088048141d68002a083fcb500009c80600b6904003c080031301bfe4808c025b340136d6f1280090184008004208004e1009114802a08009070215d08116048f9400ae01c6a800180805b4b0002988064080094d001dd08032085c3e700005c802e06e3d000d20800b031d082c824008306e90000b480fc0da2bc00320801079461b10808a08000e51d4034803002791400180c8ef4004c0801843003bf4800c,
  0x800f9510fc088072200d54009808018d9096f1483ba0806f2f000ce08162082af4d0005d4802e1092000012080156b006b7c8026080132d0d223080700801f51050f70803c080565d0031f880260801afb00a49c8028080490d00030c8030111fe4003e08049e102ddc0805e0311f400240800755164874802c08211f700082480180808eaf000724801608003c700cbe8805a080073705c6ac802a7128000030a17a20000c0817b87000fa88044080060d2e9f00824c0808821000a4883c608025f7003bd48064085986d00015c801a080026b099f2080229fe634004487d6f400468c1fa8003e0800c1101481c804c11583c001e0800d2b0029b8804408015b507f6908064080348b006d68800c0b289000120801ea102f43c80fc174d8c003e0d2b0801b40dfdd0008c1061a80028328008002408004bd0d54e08032082f45300013480589dc98c00060d8300005c454c780030,
  0x151f68003c14a9f0002c08002ab009e38801c083189b0003c0800c03f85800740800c911594c0800abd8fc4003e080014b0ae010807808043e1046640806c0804325000d788006044b64001c0211d4004410becc00c60801c5509ee90805408028030005a8801c01ac70003c0800655014988808a0dd76c000c03a0d4004a0444b804a40801139000d90827c0843ef50000b88096080a00100367c800a0805a1f0014b8800c08006ad08f1608096080d951000564802a0c3a20002a49fb3c0044a7761c02f44d64a400160800065a53ed08012081ba19000b648002082a7990001b8800a0407f400500d735c00549e47f400120307e80010080b839000e28803c080078d0c44708068ce9c60002833669000201b2f50002e030444002a2abe200030081c3b50003c08002060dac005208031d5000b88801208028bb008cc48066,
  0x8e299900005880ac3d1b2000f8080ec69000170803c0b6cdcf00000880f6080128f0313b48522083285500032880720804ce100fd4c801064f98c003c08002570d7bd48018082254900042c802a8dd2480074111ca00048080040f0108d080e408001b1080069d00b51900280800fbb082a28802a08003773f098480260806467012d18801c0800a9f106b608096096744f00000c802008005c90a486c801e0809665001108801c0803551022440802a394eb4001e08029ed0006908014a5b9c8007008008db7749d880b6097f640088174e7c00180c270c0060213cfc001875ab3c0068080586f0004ac8052080026bc83e08804e081d61d000b4c800c08000ef2a87e4802a8fadb000de087054300005480e0b2496c002232457001040804243001e68802e08311cb00014480ce0f5150000a0800b2d002fac84d6050dd0002811c7c0001a08011c3415a2c8004240b7c01d60dabb80088,
  0x803b9b000460810208039830031ac80600c03d1100000480a8080357100136c8136379260044a1783ec01ce080121d001290808c043c78001c0800f250104a08048080064101c77080c808056ff0068808070208c2000060a196400122cc61000020816df30003ac801e30c550001c080f44b00211880484b4218003208003cb293e84802a08003d17ae970802e081d98d00033c801a0b9ba001080801d5d001030811a04e7b400b4082d14900008c805a035840001c887dd80018080042d003c18807407e370006a080008908000d321909d00065433f00020139c9001ce8a766c04d8080082901a6c48024080b5e70005dc802a47e158008c08006230d5290804c1869a8004808000e522486880083741e80034610cb0008605ae8c004608028810022f8803008012b3038d78802a08012fd041b5c807208003a10c9a8080920c3cd1d000004801c080167500cdec8056,
  0x812323000410807c0806f65000798800e610b6400960913d67000010800689339c003014554c004e0865d8001c73d310000608040a90006848056267b1800122f38dc00281ef9cc00660800c890063d880081081b8021609019d700001c810078144c0072080004311e2d8800803fa48002a09ac93b00001c800609b948005408446000168aacd400140565dc00120807d7500077880be080028715a29c83200803037015334819008000ad08000b3b9dfb500060e0f40003208002dd010744800c080416b03046c80280802ce1013e8481e084bafc02120800be900131080360808a770007ac80a008001fd01218c804e01da480024087c41700018080020840a3b000244800c0809283001d44805273c1400026031bc4003c0806f0d000ae4801602d9300068521300001608005d10035ac801e0806d39000f78810408002ef689570805808030950499208020,
  0x8014e3163f38803c08003d70042f0802a080249b0bcc648018080063d00ed9c8078083c41300027c80b036301c00d6040ef0002c0801517086be880400835743000318805a1a7a44004208004552c760080060800377007644806c0800d6932fea481e8081eab10010f48336057460012c0803eb9001468807e034ff4005403d4e4002e08017410c6ac8800c121bf0008c19dae8001c080386f00a260802a187af40014082c9150001cc8004289f4400180707f400066c83a0006201b854001cc8b914000c0ebe6c00200801795000fd4801c08016a90017c48060034d1c00240800313a318a4812208082490035c8805a9a5134007808004a300b00c804c080222b00ec048078080044301101c8300884b8c00cc0801591004d3480620801ab102080080ee3576b40048080161b0d76f481bc3932ac029a10f608002608000b52a57d48006b58c700060,
  0x8006bb0091cc8144080060700bbf4806a08079b1015eb880480800ed1001518800e08000c7042cf480281f119c00380801297005adc801c1e95f40038088fe2d00002c800419131c0006080013931d1f0800e08018c7006fec80163d8948003c08fd900014097a0a300002880d60258cc00d2080017f08001cf03046901280814dc70002a8801c14ed1000360810d23004b248030c6cb7c034208000ef4d8a408018080739f00141081682b4c4001f80932f7300003080260829f2f00067c80121d68a000041aa1380056486974006023ac140012326ca8001e6b6254004608037a9002100806008000c169c240800c01beb8006e24168400640848ec500003c80620f6bc001e008000a307820083180800377010db081740389f80048080015b04c89880284358b8000e0866e7d000074807e0800287021ad0801e0dc784004608010b11ba2a8808a085661b0001148006,
  0x8011ef00891c80140801549002ef4800a08001b10a3ae8806e080060d00d87c8072827818000408016e5028f208056080024b039e3c800a08010e70167a0800e08009ef4303948034080224b023dfc807a08024a105729880d8080253105780884380804d0500042880d80800871021ff8809467e330000608009c700368480604331ac00060800df30d7d48801e080011932184c801e080046306d1a0809808000350c9a7081d20634ec0050080614b0002a4800c49a3a40034236214000608017f51871a08014cc0fc8003418a290000c080044f2ecb488002d8271c000a0815d2b000660803c080006504a32880060800bb70cb19c805408008410b3d0c803608009050123a88086041984000c4d7c6400220801ee3000a208042080259d01122c8078573324028e08008f516df708048080d6430003c0807801bd5001701d851002ca081041b003bcc811408006b99eac1c803c081e67d0007ac804808015cd012f34806c,
  0x8336c70003208040081040b000360805a08014e71ce7d48008080c06d001024803a0800de701fd88801208017b90728dc802c080022d01bb6c8010083525b0000fc805408009a300ec94801a0801369346850800408026270014b8800ccfa83000c8086ea4f0000408046080c3cb00896480fe0800aa900f1a8817e0829dd10003fc801408001fd03ce9c8028189da40138d2216c06e0149284000c3cad740006237fd0000c2509880052080229101c3d4800601a56800c27954cc0064080017500e154808a0408d8000c140070001808027c5000600800215f89c006613be50008a1398f4001811d47c001c03a9a4002a03852000240800a21005e388032080013763077c803c14b9640070080444502f0dc8038082dcf50005ec802a08003cb01934882be01ca5400e80802cdb00708c80b40823af10000848014083bc1100007c800608e80d3000050800a16425c003c,
  0x8259bb00064c80f608046d5004d90800682214c001804acd4002208004558c3fd0803c080276b002a48808c080d8a1000b208034080062300301880300806943007f98807e0807dbd0003548032030c9800280404b800181301580062034d1400b22204d00078302d6000a408000bf1ee8b881fe069bbc04600805a7f0022d4806602d810001e08019db1ca8448018080735b00024c80380800fa300b344803a08005fb014e80802416a3e800aa0800c07171d248016360a380012270a8c009c03c63c003063915c008c088354000a0800fd31d93d0803e0bb52c00be021588000e0813feb00086c803c080134507ec64805a083959b000110804804060000be0a6a7c004e080002b342a08807a0507940096134f4801e00800883020dc886fc082238b00017080340809f7d00acf8801e74b40400c601b720000e70b2e40012,
  0x80153d056f9080040edc4800420800c5b512e448030081fc490005048086086a0870000f8801208003e500ebb480ca080115f0505808014082f0b90001a8801c080076d0baae0814add5d4c01800800be9017724810e18b3d004986f66c00108080002f08ea708054036198000c08007c3001ef0801e08021c7026a84803e080bfb90018f8800603f1e40028080b91d00042c805008004c700f28c80280803eb900087c801a3ea4e8001208036af031e2c800608016070033e8805a1a6b9c0010031b8400e03c68cc002a3741a00046080020b00d14c800e293638006008005e70085e8801e080d03d002774801208005fb0025b8807e08bae8900002c805a081ba01000388809c1dd67003ea461e7c000c0806ef30005ec804c084bac001808000ad0765cc80140800e17000ff48006080134f07b368800417178000187bff90006608008330d283481e80831ce700011c81b408019150112a480f8,
  0x1d9d0008019dcf0011808001b17364a083660f3714000c0803e57000aa4800c370f44000e080179b002728801009c438006c082d5890003308008082daf300014080ae08003d7007144801c2886cc0024081f16f000bc4805c0800a75020c7480123e991800289147780036082863d0009848006a22f40007a0800f53015004805416468c001e5b4e5800427f88fc00520af740005c0b6458018408000a704968080b008002f9005b60847802955000b008fe9001920804bf10153748016049380003008029f3007da0803c0801499003e5880620800c2f8892ec806608000f101295880465392ec008a08085d30002b88020d81fa800360811ae500050c80100802f7d03f69c8018080543702601c80b42c06c4003cdc8684006e2d19c00064023178005002739800300801c3d0036c880460803bb7018a5c803276a5a8006c,
  0x10000593c89b48114b8648c004c1c17e4001808044f9000c2480420dcc5000060806d9901d84480780800a6f01683c804e08003f15d4a2880067b875400063447c0003c6ef6b80078080341b06d4e8801801db68003c304fb0002c4e7588005208000e592994c8090062e740068080134900603482fa086a0ff000050802808001f34dee00800e2f42bc000a03b3700050080ab9d000170802e82debc00300378b40216080056508a2588024080001f0800419107401000208053b90047a480120713380016dbc144000e0806bff001210806a08001cf21e3dc80bc080fe6900070c827c080463d0007dc833408052ab0011f4800e080177b010ef88004080080569bc408008081dd05000190806408001390124f8801e080cbc30004ec806e08028d9020d508012080990d00feb4809008067450006d4800612e78000280805381006330802a27b0dc0030b0efec000e08d4a7d0000208028,
  0x221dc008c848a6400700802dd3005d9c801a0508b8004810475800941271100066080146f0ec2d48054080251308a4a48026089a603000070805202433c004a08006cd5a033880f008182c50011d88006b9782404f208168d10001b8801609456c00080de094002808002b305b02c804e080016118e6a080240808b570082088042080025103672c816808033c101cf5c81d60c591800520a37040038081a94000a0767d0000c3a090800121bd7dc005aadc70000380f157000128d60d40016080028d00e94080540800139045348807202733c001a080068301058080de0800955018254839c08004a902407480c6c43400000a0801c8d0145d480260869ddb0000a0814453f608004e0bb174f000004804c01e96c002a0802fdd012cf0800208008e900f6dc802ece47500014081ee1b001828800a039f840066080020b0082c881e2,
  0x1b8dcc00f009b024500000c80540800269141bac800806b4a40012080025f0800655007f41000a080185501e7ec801808018770da67c808408000e308001b1028f750042080269b000c30800c0d8a38002a080ac39000864804a080025103a0d081c6589c14008a2ac1500008094e4000fa0847b1300006c803c080152900a11c80140802327001844800408068bd0127d4801e080577d005688802a080ae13000324800808371c500020c8030095c5f5000014802a080335f03dff0804608e17c02cc049e74039a080729b00205880c68331e4001406336400224414800008080074b00217080340bc658005c0800557463f90800608045110087648028129774002a0803a87002220804408007ed0184e880de080089b009694808209fac8016836a608009e1ce9f4000408000c104dc348062080c80001c08000710407b8802c5f5930007609a522b00000c80920807b550007a080cc0867157000058830a,
  0xccf0c005a08003cb009b70805a080011900cd44806008007b50141e481521e0c8800a80812e41003188801845b2e8023e08003550049ec803801a3d400540250c40016082f501000258805c08008bf00310080a8080062b00ee70801c08007eb8b1628811a080bcff00065480e008a08ad00005c82a41d9c6402600439fc00040800083024fe4803c10536c003c02411400142b3c9c003c03161c00166f4c6800740801387005230801801b2e00058080089f2e50f080560b463400400814035000a2c807a11c8f00162533a5c0064083fce30000e480020802333003ac0800a080004f030e9480c8080015d089e04801e081eb0b0003208034052f68000c089a60002669ac9c000a080048b008b8080240804223003528800c080184900456080482cd090009e0e441c0360b9e28c02b80803e1100044c80480802fb30073848010026934003c,
  0x85e12f0001e481540800af1035a9c800888da74008a0801cc9006718802e082044006208000bf988cb8811a0b3e7c0492080a9850045e081f20801393001ae480ac0802f4b000b34800608031670073c8801807f638002408019310e15a080260408ac00280d056c00185529e4002a2b5240000e136f6c003c59fc3c000a06b688000646f854000e0804135007b508016080074f08ae948156020fe8000c08066c500c7808072080052909bcdc805c080873500062c8030a4ba0c002808000fb04281c80380800713001f9c805a02ba5000901558f0001e086b1c009a13698001ac0896cb300002883520804e3d00279c819a3e05300040080cf07000e70802608000df080924801002160c003833fb1400300801cb703d55c8150080074b004f1c8010035064001403952400580801c1303471c801e080049d0b2a40800c080f1d50055988072,
  0x1d560000c3481a8003a02afe400261e8ac801e64483fc00300ce5779000004814208013f302170884a6bd4d3c001025c2cc0048071c94000819288c00a008003a104572c803e1f21d0002401d64800425cd8ec0060080316d016bac803008b13b300002c80400821fa1000f6c801282dac0000e1547840022080062b273ae0c0420523a400d8313404004e080228500345080b008118e50026f080d2515adc01fc08018070877148458080157d0014a480e20800dcd00ae608002080f75100223c80de08002330800805009861004e0613f4006a3168900002602b9c000c1d5c94001006ede4002c02e8ac00103827940018a4b5fc00422853180084080109d160f80802a080b01500015c80a29d9398001e080035f049a4c801a08128cf0000c8808201f02c000208015c5012a9080dc0800295023ce880aa,
  0x80f8ff00147880ac0800b517583a083a409226e300003880b22c9f9403ea080b3f900042080260531ac002e0855193000048800e99f284002a0802755005338805a080254b008284800642ab080004173a00001408386110000b880541029100024d70c1800180e3df80064080378d016ef080960802e07020dfc80500814ec70018bc801e39ca180006180001357e3fcc028080033b0076ec804224aab8003e15d864005a49f3780148080157f0acd2881263d974c02c4080025f5ba3dc83ea080007f080037702e32100600852a2d0001e0804a08012cd0030f4800608133c7000140804001d7c0001a02b174001e08000c7080035b04dad1000c2f0ae800e20800905009a2c801a080097701eac08022080036d00cd748056080336b0006d0800408000a7080017b03f16900021547e4001e08009070cd078801608394850000fc801a0800713450398801e0bd6040048085c5f90000648012c04028000c,
  0x805efd012bbc820804cf44030e080051b012080803c1c9b880012080549d01b2d480100800b650160d4804a08018670475f080160803b9f00162c805616dc0800fc0587e000dc08018f50066d8800c08000c5133dd0808a245db400561d8090002e0801fff005d3c801871bb84001408010c10cba4c800608095810004308012088089300004480f0235a44003a080082309d2d880180e13d8007e0818d6d00012c808c1de30406ba0800943004be0808812ed90003e0802bcd0033a4802a1e9d0000840801613000fb880044f3a100002080130d00134c8004080232900978c807e0273a800141c0340003641bdb4003a0809995001aa0813208001eb4b3a448002239d080028468138002a081a4dd00149480140800a390035748010080aefd00035480380ce480d000004802803f7a4000801ab3c00640e5194005a08366c70000c080420805fe70062c48002,
  0x80010108002a503a2b500260802e85009fb880cc080db170004d0812408018b9000918840208000531983cc8120080243d013b0c800208000a36ebb80801c0800137051708800e0567c4002408430550001648052084c5a70003c08048080008b1be370802408046c904b048800e50e1e400c407e0fc0066100001dc3967880c00805297000c7880840800de50273908114080d29d000438806201dad4000c080026b0619548018022bec00788c90fc0054081eabb000f7480240f4ce400720802fdd003ec880ac08007ed00d7a080264db114025e3dbc980316082595b00009c80120800455006318801408113dd0002e0802e027d2c01280714f40006adbad80118081507f0002588014213310004048c690007e14715c002a049ec000840b9088002408499000080800d870060a0803608003472601a4804e080062f21162880780814395000668806408007bb114720803c0a4178003e,
  0x694e00038496f30007808051e3000340826232e4dc008c08150c10005cc802e08006f10254b8813408216af000d60801812b1d0002e2ba9340054098bf5300000c809841ed14003a1ed9380026055e4c007604c230007871e3e0002c2a126800a6080207d095eec80660801ff3021570806c0c529800027df03c00580803d75003e3480a208001bb3c3de0803c320c5800361d994c0026080832100139080d037eab00486030dbc001a080bbf700049080360800aed0016c48066080041b25c0d8802a02beec0006764a680052080033d005dfc803201a9f00048080038b41f8a080661705cc00760511c800f00818cc5000858806c01f9500026c20014007203a58000100802b3101236080684522f0005a02b70c01d4083b01b000064800c0800bc305c17480161db530001408395e3000518806a,
  0x6f49c03ea031f30016c080007120644880500805d47000ff8801008e0981000048802c08016ed041b60803607ce1c000a08000c702c3a080a808005ad01563080322f33fc008407c58c015417eb9c01a6ad9270006a080050b41aa8c803c082354500065480023a9de0004c934f38003e08057b501a57c801e29801000be08004690fddf4803c0868e6900003c80c008006fd004044804e01d4c0003c081f0a3000078801208036bb06159c8020080a05b00058c803a080647501f5f0803e162e5c002a08752001f608003fb29cf94813404279c012a080017b050988803608020b900eab480ec0807f3d009614803c12e1d40090af4b7c0006082b853000b90802a0a4e7c003a0802149048918830e5dbc6c00120800b1500a2f88052080443b000c54800608005db004548810808092c3005e088026080152b00c6ac807208005270191d880585a8f880006097269d000024801e,
  0x3de0e8001c080004f03795080080837cab0000a08040080098902802080363917940002080006d1588d080120804dcf009acc800408000c7031374803e817898003a080002f08003370c7e3d403808054110004b4802a0de710005408028bb0008f880060800ae70399a480342c0afc001e080011b0f94688008080094301560880040800d210011a080780800eb7050b508030097110002a0c37d4002c080051101e8bc8022a2ca200062077d9400ae0284c00432b9ea2c00280243b4001e08009fd2410b0801a037214002e0800ad9001a40804a0b00e4006cc1e19c0030080aa1500067c802850d354004ea4f6e800a208005ab07f134808c081d8010008d4833408148d30004ec801808023ad000aa480b008096a900330480d06c90cc00180e3cdc0006183078003e07ed2400660800dc901dff0801c08002b307ba9880120252fc00240884ff70001448044,
  0x3cc6f80018080739f018a288084079780010c0cb8380044080091d0988a0801c0800b9b001728800c2eb7b0000e08073ab000ac4800a08001b1570360801205c49c00da01a9c8003c0804f8101a6308018095b60001c0279180042ce682c00e054fc140046ad44c80776085c0b300007c801e08009ef03c3d0800a080bdef000c0c80206f805c000a083a2170001c8805408005d56841e0802a08021e500be14800208056ad00c5688016080071f0c21fc810408007bb01ba34803c08000d30262548046034dd0002408000a3042c488002503434002808001912211fc80780257dc000c0cbbbc0024100001108000473c4f75002a08c388100003080381879600028080033505697080200800029abd8d08064d2f5280020081317b000d78806c0807a7d000370801203590c000a08003df08004c100bfe900b00800b89002588802218c27c006608088a500232884d608011ab01907c847a,
  0x869054000c046f240076082308d000b70804e080254f0013ec8014080605f0002e48018080240504ce7c801c0804205008ed48012db4b6000200800293011560805808001a508004490098d1004e08009490041c480060800071071388805a0801b230372b480540ba3cc0144080296f007e8481be9b928802446b9fa0000e11b744000a0801229012bd0803e29b33400720df030001679424400e6080747b0002f8802205d5640054080316d02baf480e6080098500a7e080a005a7e001b8080035f009d70802402e3b8002e0800de711664c80180801dd7000e04800808005db004004802a1815f800220f252c007e08a2cc50000d880422e028400500806bdb005dac8048080006565206481840806c29009f248176080634f00e81083762db9dc001456a9dc007008000ef0dfc74819a0309b8000a2103e40024207bac002a0223f8002c0a08a00054,
  0x3ec8400e8088b5e30000b4811008089d1000a34803a2ac1c8002c0811fa5000490802808008bfb07e4080300824a870004e08006213654000e0800551004b68800c08179590000e0809acb13cc000e04b7f000580800509153060806e08003771cfafc81ec0459140444083580700065c80460828697000be8802402a210002c08007570024f880a001bc180026080646700037c803a08001f33bfbc8800c2d7ce000320804859000be4802a0bb1d80042082b97f0006a482200800c250168fc80800803ba5000a04806c0a2937b000014803408002691a7bf48030085f1bb00003c8002080003d2d3c80807e08007c9004e8c800408063f5005cf480300800133031d94800208009e300cdb8804623ac84001e0d0b30003208026ad00df3c803408009c70bf9c4800817f5b40046080139d001c0880145e3fc0001e08ba8400c40806085001ecc806e73bee00478089b3590000308104423f08005a,
  0x800fd9243bb8807a08006231e4394802208000d3080051b010e310074085958006604a8f4003c02d05c00240812b110000d4803c0800209034a5c801608020b10e28d8801e187554003648b1300008080b06900b02080100800097702000800c08002f508004cf00967900d402bcc0004208032f3000704814e080002b08005270b98e1004411442803e806eb6804264c2f54004808073c100dfec804416b0f4003c080119b03ce8480121732480018218438000408000e9d592708024094608004208001df08001eb01d6dd004453129c00480800d5500373c80460801c4b1667a0803653fbd4006e1441180018080227502076880240800d010a9ea080060fbe640082082e3ed0004b08012024e4c003608004bd00a5c0801a08001a51c3f0c82f801bdec002c0800509115f54808250ea4002d80800bfb00235080a808052b10007c080c40804eb501f66880bc080137b008b40806a080017b0df92c8050,
  0x68e84800f802942800700801d39000c188012071afc000849fb440036088958005a08005170036448006161c080010426c7800680201c800460804783020fac811a081f349000168800c1800011b0e6b080380bf2000052080012501278c800208018b9001528802a1c265c029a07a3f003540f89780066080038f02bcfc80ba1b8848008408022850007a080ca0800abd00cfcc801815a7dc00240806ac9000414804227e7f0000e083343f00013c8060080df55004c0480d00800647004a348024080a7ab000abc800603d680002c08001df080049d00fd89002e08151c3000fb4805a0800da3005118801e080144d019794801e080006105136080661758840038444854000c3a19840052080007108000ef183799012c0800925069b1084b02fb95000087864a000300842ae700008080161082f4003208007c90505f080523b99ac002030e79402f2,
  0x8069710046e0802c09b7380406080319905865c80d80802cb700b40c80600a3f5c0098beca8c0058d3458c002606c9e0007004c2c000840800d2134504881d60578d401540802669002c04806608005cb045e58800608002d7a585d4808024475c001e0995da9000010802a16358c003a08001c91453088068080c905007778801208004cf005c6c802a080095f774ec080a83f76900052080063d06996c806e0802bcd0482f0835a0800f0d004aec8046080018d00b130811095bfd001561a10ac002208001370d2ba0803808013911e75b0801c3dfb18000808013d91149c88004079620001a1b252400221a332800380804f6d00c788805e08009350592ec801808002a1005b14813808001c902f88c808c08001190b5d7480160800b6f0014b8801e0804ccd000954801408016d3014eb4806409281402224382b8023a08484a3000414814c8b4d7c00b42a830c0106,
  0x3f1268004608000a3080017b0c3a8d000805cca40010080033503b3f480360800bf5001b00811008003ad012b6080466fe8d400260809f91003ad880484f4db800e8085398006c08000590fe010824c08dba6d000018802008007e11c8e7880a2073a9c006482359c007e03fe10000e08096a1001e7480240800095073934802a0274e800040807dcb001f50805008003292d4db080b408026f5000d2880d00800f95044b98807408004a31d3f60846c08454bd000078804a081bc55000844800a08000b3080011b044821001e08000e510f2248062080ea89001420803c0801039006aa8804c02e290004a084179d00055c803c080073700c2bc807e02990801ec080008b06a9f080a2064b34002808ef99500006c80020800cfb0d3378807e08006c50f12348028080007103096c801208000e508003b304d569005c0802221050f508022157434000803c644002e0800029069fc0806e10fb140040185e44004e0d3d880054,
  0x8025bd0070408030045da000940390a800260c9f940258081147f000134859208075fb003c1881281dff38002a08005291a4b0c80c44501ec001e077490004a10b3ac0028147e34003008000e908001332e0d4d003e08039a70188b0804e0802fdd00404c80783b2bbc005208008590192c080740804d9b00f718804c11ed40001a080517100062c801e0800f170baef08028080016115f90081740fc07806c010ed9800200800ae766c4d8801e559c24000a080015d08002ab00b8090002bd9eec002208014d5014c40805a0801475000c9c809808003b9003d54801e1b8320000c0f9a5800100800e17018438806e070154003c928fe4002a027ec0002803bd30005a080018d08004fd00db250080080152900aad48018a730e4003c0802afb001954805a0f9e60004c080049d004ab88098081fc87001798816c080351d0222c082841c5e18001808289030000588030,
  0x802287001f14807208bc7650000188024334e00003c081053d00022880360802eeb0060248042080268f018b5880660810c1900189c805a08009050bd948807808011a702dbb8802c31ee90001008014bd206bb080304a8a10007e0800805a3b054802c0803cf10211e480fc086233f00024480a01e9c54006c080066502c1cc8002bf41180018081f1d70000988022070884003606f7c8016e3aef0c01ce0800a9f2cb230828257de84022e080009d043ad08044321fc8003c080079d003d1080360801f7b001864805a08428450001f0810e08000fb08006b900ecbd001008018d90bc57480020800b5d00d430806c02e738009c0cadc000ae9ddaa4000c068bb40052086e1470000a880aa274f54001c080c7cf0051cc800e08630000406caf8000020433dc005408011f50665a480220813c9100027080480800f59000f00805a080001db68884800201ba18006c080017556ff908018,
  0x8007cd003b10808c7938f8036a080739f0001ec800630a368004808019ab004e18807e085e67500005484104510540022080024b02df488024824640001ebce4dc001a5fbed0000a085cd950000fc80120803d85022428815233af7c000aa91820000c080025902b6f88012562f5c00020806c2900022080660800469011264803a2088600030080206300078080480800cb50208b08014178028000c8140d0001e08018710225ac803cbf3b54001e08016af010fc0809408013070045a8800807bf980034080d5b50076e0802a0800f6b028b848116b0696000280802db30010b08002087067900016c80c61cae40018604071400580803d9d04d814808c0e38b4023a080242907ab48842c08003b302812080063d975400720806917000f70801008002f90c3cf0800601c41c000e08030cb087ef880300802d71007df8801c080010d59d030800e0800dbd27079c8004,
  0x810189000a5480a09e46e4002c9a29bc0040080560b0079bc800c092c6d3000024801e0801dc50088808026080803f016f4c8082070f50006e08035330534d480580800c838cef748044080cf8900013480b45b951c006408002c516a064803c252e64016e289bd8018c080a795001680809e08320470004b48042080161b0b8ac080ba28a44c01060801db7000cc0817a08a7e1900003c81c449acbc013202d7a00060098e60005a08002f50c2ddc800a080006d96e98880904365180024084f3ed00003080063ebb9c004a080205f002e10806c08266f9000c38807e08e873b00004c810001a9f40176a9a8f000340704b8004803bc28000208000fb08002b3068dad00400800fe904d8d480ae80c478000208021af0128b480180801b2300086c81380960039000014808a01b98000a608483b500039c80060800dbd384f7880e41ebe20001e080178d06021c808c126bfc008e,
  0x8001cd0d5760802a08047b100a63480ba21536800be0800ad90477fc81920800dd303715881dc080123727a0c080420800517005464801008003df03f4bc8014080dde7000154804608008db03fd6881fe08002416117b4835c028744003a1551c0001a080878f007eec800a0802ec3028c6880681795780088080030100fa08800e634724004c08078770059dc8038081c117000eec8016154cc800022d1a0c00ba8a3c70001c24c82802d05f68c800b60801bbf04fc54808402682400340802f4d001404808a3638e8006656d93c002c08008c3009be480280800283009c6c801ec955f80006081f9f70000cc8008033334000c051244006c08010c1006044802e08514bd0003908032232e34009013f184004c080490d00051c807e2c60e8014002cf6802f408002cf00aeb0801804edc0003a0865a400960815ddb00036080800800025080003506aea101da,
  0x8004070062a48024725b3c0064080028100de6c800844e4d4007c3731dc000809b3af100001480963d2ac001f208440d500010c81fe08000970333a0814e692afc008a08008ef0197d0803e081a9030002b4807820b20401b001b944004c047bbc0026056480004808001f7094570806c08003cb016e08806a0800a3974ada48006139188001267287c00061ff4b8000e189d1c002a0809cc10087288034080addb003210803c0668b8008a08014210308f48062081b6a100052080f40801ff30485e887ee11ce2400161950900032278d940064089fb990000548042db9840009608001eb04d88c806e1e5bb8000c0c52a0000c0801edd1502d8804c08013eb131af08018083aa8f0000c0804208014d503c8348002266978000c2e24a000360845f0d0000448042022690001c0801ecb0526c88020288cf80004082498b0003f08068,
  0x33d9b80058040d880294080035b00e520835408000a30425288026552b2c00480b75bc001037d034003c08046e500927c80983b95cc00c00d28bc006a0801b05099840806e080d1170045c48022084f5d700006080f8080023b080029300c4d100b2080187702d4ec804e4a1bd00002cc487c00301277ec007008001e708002dd01629d002608515e70000e0800a19dacc00181aaf84003205ea68009602a04c004e678d1000180803f7d003b80801008000b50367e0805c931f8800ba08073f30002148018025cb400460800a9f4ed218802a0800641003b7c817608138803c40801085096cf0802a08c3b8d00008480563dfbd00078080906d002bc0808e087b64001a080012501d2d080365d808c01004631ac010e0802cef00490881940379c0000a08000df080010d039da50012080ef950057a880b4b337600020054e60003408011450099a88032,
  0x1d2b6c0008191c44006622e16000a04cde2000442923a8004c080bd17002340802c08003b9006b78827608183970000ac824008155f30000c481b6affb10006a08032cb06f90c80560806e7b010b50804603aa1c001a0de670009408002f5038d7880061a2cec00300ba03c001e0800c61143d0080261be5f4000a8b6aa000140802975000fc88028085b417000078800c0800923031f508066080d069000abc81b81970fc0312080e027000190802808003d7054ba0807205dd5c004e0edd200066291744005a080017f080023b034e61002c080033700a1c881e4080062f029640804e08004196cca1480080318dc006054221c0076081392d0001c881640800c8900d9608004081224d000498804403b0b00066080694f018b54806c08005ad002fbc804808007cd089aec803a080632f001248801808003478a1098803c0803aa902334080600800025158880800e0800f25006db48096,
  0x800a9900c1f0801c0801a2309e778800c0e9f40003802b03004a8080035509ee8083746fd258000a5948dc0014d6447c000aa2f0180018866f580036432dd40042442728004a0bd72400160800be1001b18801a1fb814006412294c0014080118d005f8c80160804253039d98805c03cda00028080463d002430812008026050006f08024080082900b2f88038080017500a978802408011c302d5f08016080006d06482480d40808fc900e4a481c009aa1c004809f0ed900000c8096100018d01b3c080bc0221a80046080048100447c80620800517792f98804008003373d0de8809c0802629010a4081f40804549000a78807091d628005693238c000613c940004208007f7002d148018223c6c00124c959800dc04017000ba05244c003c054a8c000e080b501001a38804c086083b000030805665d8ec017208006ad234c008042,
  0x81a4790003f4800a10cf800038995d100124080004f08000530750a9000830486804da07c3e4001e0b8ad80094080337f00132080660800f6b09ea0c800c039294005a0469f800da08000ad080011b01dc2d000c0800a6701bbb481ec1d734400120801bd70049408010324ae0000c08003fd05a168800c080a459000930805a08008bd3d44cc8024080006b06722480720b8ad000481cb48000060af9ec004a08000350800043090521004c01ff6800b47b6420003602390400120ae75000060800209018dd48068d70df40070082222500006c807e080010d045b2880260315940070080002908253c803608009f500180080087eb3b000521d139c002c080378d06a6cc8016081af5f001d88804a080802100494c801c0804a6b00312c800604071000503ac81000ae207a6c00100804445006174802c080006112bc84816605e83000e052dcb00030,
  0x80049d007920802006df600034074e68001419e850007e08007cd007bc480e210fdd001a0454bb0000a04248c04223f528800e808003712f8398803c080268100ad70803208004199269a4801e0803e0500253080760809b9f000f84803208000c5b512008054bf21c8008208065ff00fb3480480802a8b0005ac80269f38f80060080005908001af028eb9001808000471fd5e8c0ac08002a50c939080361205dc0006080585d0008288036533b5c000c08032350542f4811c08028db0190f482d608000890a13b084da496034003a0804c57027fd8802c0ae2f0000449c5d8000c027150000c051ca80020080074f1514388022080cea70005ac801403667c0042080020b0a86c8800a08003053252cc8012080004f080008b262111003c196398001e08004a300c27c802a080ddf5000198800608520f900030c804e08000a702838080960f609c003208063ef005e708024087c9210000b8808a,
  0x803f4100232080ca69f774001e299310000e0803d2d000674801e0c97a8001808098b9008888801608097a50024fc80180805b9700159c803808038e1005f5c800adcb9a800060801aad01cee480b4080250101548c80360800265080045d017aa9001208cb5c0042080050b2377e080540803aeb004a2880b60806ccb00075481360800a9f981960801208037f30077ac803c0e0f640084080146f00144c804a1fb6b802341c8bc004ba08029e900912c8038080191b012e248060080044f017824800410002f500b274801a3da5a00018080aaab0016f0803c08002831caee8801008023f301753880780809037000378812008012c104fde880300801a4d14f2f8800c02dab000086ebea000280800065327210802a0800071080023b081d7500200801ec705984c807c08014a106eb5c800203db8001cc0800871916ab881a60e6efc00348b7274003208004cf3757f0801e038ac40004383a6c002408022f700f6b48072,
  0x801e3d006b9880c4081bacd00105080f60807967002d3c80084d8a54001e0822319000ab880820800fb3009654802c0800f4703e95c80583029c400cc08001af40c2e482300802d7100ba1c848c080890b00727c80a0038e2c00020800053080074503bd0900460819a930001a4803e1b1630000a18ef94001a1b11c8005e639384001208008590f08e8802c08006bbb9d970802806e6a00038080049d00dcf0800a25506c00aa08000d3060248801e0800e0900143c803608003d704de608012082b4150001b48046080411102043080120809f910003fc80b408005276dc554803001ed74008408b614011608e69c300007083ca244bb4002478e6f4005608003e5004948801201ea0c002208008bf01a46080086edf700424461fb8006c15f390000e787a9c002a08003df03e5c08064d0e4c800c67660a400440495340016080042d036cd88014a842700078,
  0x1350f8002e025e0c000c06f5f4003008000df04080c800608002d70a8eb8806c0804d2f010200800c080055100ef5880c208008db053bac8234c42f4c00d801a3a402a40821dbb0014c480560812faf004358809a0807c190017c4810a83fd1001fe080018d08001c90fd5ad0004080003b0e0364801208033d3073908801401d3c0005a08a4fa700002c809408086f500198c804e9863e8003608f82fd0000248050080043f06b86c803a01d538001808ac8a9000048800602574c0066080640005c08006ad0086f8811e03591c00b62286e000ba08035b7000b2480220800eb700b358800808002230800313033b09003008024190024c8801057fdf800248c4ab000a2080556700050482c608000951012008358b5fa70007a0920cc007601f71000060801a2f00bed4801a080169f0046f0803a08030c7001d04802c0812d5100021480b2080002f4f4700803c047298006208012291719948096,
  0xd477800060825ef700093c804e08007570060f080140800fa11e8ee880120f7594013608027c1001518803208045f5020b0c801e08022bd0512488046224124004a49eb180018080221b02a118800c0801da7055eb0804e0868d7700007c800a08002e708002f5019681001e08002e304d70c8068cff9dc00820800bcf22e63083861073d400043cfe6400ea08e9975000018801459456000100fc540001a084743d0000bc809008021e50007dc820e589d1000da080048b03b3fc81c2080176301d1088034d2e55000084987600030080b93b000dc0805208000a30800469046c5d00c019c824004a1af638008e2201dc002608016d304cbe08016080049d004fec80080801e2f00febc800aabb8b00048080103f094d40808a04748400427d71f8001861d9e800b40800d1328e87082de2fecf400240320bc004808002cf08004b100d35500161001700080080d489000190800c,
  0x8054c5001564803030cf6400e820cd9c003208005575a5e488012081741900062c8030284044005e0fc438000608004491eaa94804808055c00661b77d0000208004c103185c806402706c007408003c700427c802a0808f65004a48805238867400320399a0001211d10c005808001f70800685012355017c082c5a500049c80ae080491f004778835a05bfac047a15b830004c0801d3500e2f8801a0800be1006734803029e39400160801bbf0029b8801e08008db1687bc80120454f8002036a1c80004080049d0cabf080620801bef07b0bc801004b2ac00066ae660001408014330041088040080181305b5d880240801115003b7080120800ad901793480e608021b300f10080ac071dd800420807de9004c2c806e26ca28005a01a0cc00400800ceb00b22c8096044bc8000e0804ded019e8c80a008000611bf324858e08019ab03543080500800409007490801c,
  0x5ef8000960800aa91b897c802a080009d0800241029a0101262e0aac002a08013ed009f60803c080005908000c7038299003273d5340030088fdb9000074802208367e70000608006161f9400d8099060d00000c812c1db7c405b205f3b8001e08001c9009f54821ed90c9000040804bbb017748800e11198c006c0383ec000c08061570032a4801c144f240002080083f2653a0807e0801a8901beb4803408c2def00003c80c634911000060bdd2c008608ba18002a087390900008c803017de44007ccc86c4001408008bd06bce480ac083262100005480060f18600020080855d0009e0804e0d66dc001c080038f01590c801e73fc50008408001af028c0880080ec0a80052080150b002cc48032080085d103330804808002a502bb2084380f94f0022ed2a38401840800d0300273c801e08e5f0000628fddc007e08017bf0025f880140814cc9001ae0811a,
  0x2fe6000e4026a28001c0457e0002a080222112d59c805a958428006608008a515906c8006080003d125e80803c0800bb701fd88803203fdcc007008002690968dc818e07e8380028080007f080045506a06900261acf44000474583c000c195cb401340802273002f0c8028080ffc7005bd48002085fe3f00013080060783d4006404374c010808084e30023348014041bc4002e2035c800300801db70bc1188092080a5d300081480a01103040008080297508693c807608001b70163c8802a083db4034a080605f00496081d40262a8001c0800e8f261240806e08001f700c47c80480804b3b0190fc82820805dd700233080186d92e000164b62ac001432b25c00820801471004c688072080db230003b48012080019191c140806e22813c0058080166f001eb4806c082f16d00039c802a08138010009d88026081c5ad0011a4804c0345540008080399b038714800a,
  0x8027170e9d7c80be080003d08caf080680242e0014a02aefc026a0801cb700392881ae0a26dd500000c804e080154900ca80800c1a22d8002608098c90010f480220732d800360811bdf00048c801a5968d8007e080716901d9fc801c081a3530002c4805c09c941700001482340821a8b0007c4800a038f1000567f10d400120fbb000018021350010e02b0b4006c082dba70004c4801e08008bd5fa6e0800a0800d810743c4801e0801433003ed0803c08008cb01d44880e4257c7000740849537000088825e13b71c032a080033b202fd8801c26dde0001e13ffbc000c0806bbf01f19480780803fd3000fb480848534c400240801223002c3480381bc944000408008c301fa64802a08003971f6f808008081c2a3000950805a92233c001666f3f00078080002b05ad20800808012cd008fb08004100004f1fb79880306babe800020800359014ad4845c037bbc0006,
  0x8042cb008acc802a081880500088880360893581000114806608032cb009240800808001330a6ed0802e08028810006e480180807603014fc480200a625c00480804b0700064c804e080a4ff00020880940800119238770802a08003e579db8c80480800f3109ffcc80081942cc00b81cfb0c023a14aeb800e60892cfb000044805e133b30000e0bc1ac003c080062f111f7c80a808003970b561c808a2a54c804d4080018508001fd0133f100122bd6d4003401fd7c003688c758000c0801ca30322808012108a44006002685c00300802dc500438c8020192e74001c0800c919144b4802608005c9006ec882aa0802fdb08d7ec80b6070358004e294f94004c081b2570000e4800e01bd48006a08003a141aad48054082a76d000ad48066087934b00006080602ac7e0001e080c8ef00030c80180800083080010705eaf5001e02bab8006e0a6d14008208007f701a868800e032bb40048,
  0xa24cdb000008801008077e100184880180803ae100fa988296093237100001c802208008830781f88068080013d1398c8802a0802ed3001814801015804c005408005173d72a480c209ff061000008801609557400440206bc005a08033410037708034609348005008013eb030098812a08019b509362482b40801499004a2481360801eef07cb0080480810769000450803cba919800060824d6900015c801a08016e1000c3880ea0818f370021dc8052436d4000260801d71016b748154080055701308c80860800f59003f40806622bc3401e60800a93001ec88036041714005408006410581e4815a4d8b600018029910003602dc0c00440800ffb00620c806608186430000b080160801ec50013148014063dac000a10d2c80024080018d0e04c0801208001cd0441fc81e20644d80160080061f025668805603c20c034e08002cf00887082ec01dce8002a0800b3f0eeb3c8062030da0000a,
  0x84fea30000d0800402daf8002a3d07f4001e089a83100004880560801ecb003304802808001850219e4804e082425d001140800c2677f800329b7db400d00a07b6f00000c807e080bc83007638801205811c0078080004908001e708b1ad001a1ddf20017e08008bd0033cc806e080103d020be8800c080356f001970806a146244019e08196430002a08116090672100001480780801567005a64801608108c70004988084080035f004890801805586000781f8cf00090d5bf70003e0800167030c74819602c8f800b60802e5b03c164802a333ed801cc0204f000180801a2300bfa0801e0bfc9400b0080621d002564818408001f30b6f4c8012080b8c1002f588008080019900d9e8801e65f924005a8245e8002a1528f400b4442ec403ae080a74d0040c080aca2b8f80116148a44003a324c18010248a76400c00806b57000474801826157c0026,
  0x800a7f0024bc801e0a33e8002a080939700083c80220800c6d0b5b0080240801d710094c88014019f10000672446c001c5eb27c001a0af49800281736b8002c7217f0000608b360900002c80120800259080032b02aec1000a6c12240008080358f0178cc801c08012730f6e4c803e087f28001808001a50348e880a80800c25009058803c0814a1d001df080de0802e970136e481840808a6d00135c800c4fa4cc00149fdd24002402b73c001e080265901614880960805827001b448096021bb000b2080101f004b9c803c080a2470027e48066080550d000618813808000fb0d07b880e608061f100267480701e071401b8080139303fc4480284fdc0402b2080fc37000498803c080062300aef0800e08002590b587c804c080b22d0059dc800e7985e000f408003fb00e9888042084c92500014480840800233381c9c802c080003d080005347c5c5013e0804a0f0009c880a24d198c00220800e950095708050,
  0x31af40074082239100008c80840801d630d619c800a126048007861db38005c1099c0005e03840c013208005930ff7e0806807b1f001c6361eb400260803ee700f4d8802a08049030003f48082111960005a08004490051fc80a208022390653b88014080279d0ee4008220080043f5d2ac080fc080079f009a3881100800cbb005f0880b208001a51568648008080417704408c80ba041840007602c784001a0b25a0013c30b7a800ec0801d53009dd082e2080044f08004cf00380d002a052058001c080013d0f6300801808007c300345080320800e6b6251a4801e08000890784d08048a505e0001c0800b9900bef8808406b9a000742211b8001c080300d057fc08078b5ac100038080e5750002e0803003b08000300899c0d0000a08096081eef9000424810c080058f1d79e481b06b27f4010e08005cb013ce08258080028d01761084a42d220800060800fd900537c8044,
  0x8c98000060a68ac0040134a6c000e9cf39800060800fb301abac800c027844001c053c7c002c08021fb004e2c8070080c18d0097148146112358011a474e0c014a08030cb002f5081209fdf3000a807be60000a08003590155c4809001ddcc00320800527004be882d01fd25800821c1f1c0012080413300690080300800029080010f067fe1001a02d274002208666e50001088048071e0800140800b11002210802208004090242dc80925f1928002ad08334000a01f9e0001a080036d0060bc80d808642bb0000348010080586d0005dc802a7be448009c0808c9900039080420803a79001c14847c63fba4001e1a2b58000608556610002cc80220801c3d015648801a080024b02068c8034080008908001d3020ae500120803ed7009648800c021ed000b4080055d004a88818e081da6100023c82860819acf0003608050759b000006080031308006070066bd0004,
  0x33f6140066c0a918007208032c900f0ac81bc5cd4dc050a026768001e02390c00a04f13640014060e540034914a9c000e08001b700a330801c035da8004808000d30138d8807201bedc000608053ef001fc880120808939014bbc800608000970202c8802a09c6e40096042e28003c01f3b0000c0a216800480800dc70872888006080420500a4c4803c08072b300029480788f5f5c002a0b4600001221096c00180800067080026902b6d50038083dd3b00033480345d432c002689a5a800d0061bd8002008009852471d880de1d01a400520802b97077118802c080112d11f65080de133fe4031608005290282a88168164bf800440bcf90016c08000b30cc2288114080024b0167d080846dd7d800267a4b840022081c6c7000e28805c08001bb080029506956100d6351ec4006002b7f40030080178d07f524810a,
  0x9c456c00200800427004edc81e6aca0a8022632402400440808d850082e481f0080006508001517a2885017c080382101e304814e0893595000030800e080763d00384480d87983a4003c080343701e124800a1409b8000608006fb8493cc807e01c890004801b4200078080a4230011708024089720b00004880180800eb9009f1880121f41cc00c005a534003c080043f00422480500801c8d002e9c802a0800abd0038488054080082105a100803c838fe800062280d40072080195101ad68820a02353c00540804eb50026e482ec08004b1902c94833603778800ea1a871c00360298c8003c080bb4b008ee08008080d14100361080363f42040006080130700ad98803a080062f07b954805c0800d2b00510480d007e90c001e0273f0001e4206b4000e96992800340731d0002c4db26800161d6064000e08013d90028d0800608018df00224c8198,
  0x80010f61eef080660808c8f001774801608d1d29000048803c08000ef991980807ecd8f84012e075338031e05468c01740809185002df48204080269f000f2c81ea02dd38004808002c50117d8800c0811ccb00018080202e804000180803dab0016708040b93970003c080019906bd48808a02bdf4002c0807ce5000284802806510c00060800f0d001590801e08001cd8b4994800c080067f004adc806208000df0747e88048401db8000a0800f1700b33480620816c7b000d7080049ce298036c08003df70f8f0816808000a32495a0807208008f900ffe4801a1b4b5800c0081aec10000e8822c04947001bc118518001a0806ee9000c3480060808e790007d8803651ac04002a5d5db8000c13eee0000c0800fd11b4f58801818177800a208012c103247480041bbf1c00320fe428003a0800f0715135c806608006650044288014080280300f1c08006047fa400e8,
  0x3b9b00054032b8800dc08000ef665f1083f80803c8900b8a0800608b5723000014800c01a74c001e080037305ec008076b26efc00120341d00090080cbc30002108006080095501c704801a08070f9000590804c08000ad08000e306e119000207007c003a080008b14988080181d571000420802a9701fd4c80080801093001a3c80163f6510003e04c774002a0800e1700224080420808b9100026c80040803ea1000dec80080814ce70005cc801c35bca4001e0a5a50003c08005d5087708808a08034e1000bdc803e0800e09008cc880661186ac04ea59cdd802f6590c0c013075eebc000203f92800763bbddc00962f71e0000608000c7080018503ad35003e18c0b8001e5f44fc00a80800a61035ce4804c1c599c003c0830df700026480261165d0001c08004eba709b8800c0841d9100042080924e784c00040802ddf000e1c8056080da59001988800c,
  0x801e6d00256480c408029210136ec80320815f9b000a488010039f18001208159b3002b448092080d73f0066e080220815340032080028339b2888028108cd80006087116700002480aadbc14800de08001d3080083f00940d0048080ee4f003e5480640cc594003015e49c000c080aa1700a64480c03621cc003c17c9dc003c080363b00381c8038d726840072049888028e0553c400362fdad000be09bd64b00000c80fc0851aaf0002c48006080224f024f90809e0803d330006ac809a08002bd02a54083e408055390003d8800e0803581007714801608005992b7e50807808099af00264080080800233038890801c08039af0055c8804a080089f15dcdc8046106248001808001e700c0d8805a3d30d40014b25fec00d80801c8b020944801208d635500006880a2085b631000134809608005e75b9378802e080be790025bc80f81595d4002e080150505a66082ba03b6fc00a20800175032198c03c,
  0x800c25005b7c800c0b632401540807a1b00044480381ed93400c43dd514003c05b4ac004e0396f000202a0830001202bc7c002402714c0022080064737ba2080200874da3000020801c080b7d10019688008080d4050012e8800a16b80400121d3d60002c08026150086788052080134300659481ac080036d0786c480d2035c68049c0810d930023d08060100002b080004938ca910072d628340042080033531801880ae0800239021bac8002a891d800240803af3040420813608f28c01262bf6c8004e08005d105ae1c8080080224b0011448066715280000c08157e5000188801856fb7800169768b4005c2a8b240120080396b001004800470bf9c004e686970004e08005fb0800869002d3d001408096e50001cc8198083a2e30003c48178047d5400061e3480004a0c980c007c0800b3f05ab9481d60a8c38027a0656040050,
  0x801f75001a748016080d58b0001e08090080010796ea008078080070903c6f080080803899001700801602604c002408004090614f4801802661c002c03022c007c3cff5400262b534000543390980094108e10043454c8c8001603d82400180b63ac001a08792af00011880040ba57000620a2c7c022c0802239011d2482a2080bdd10009d0800c0804409003f38805a08019930af20480582ad32c002abc0640000608beff900003c800e08017b901afa8801e081110b002254801e08012c1037e2080040479b8008401d010002659e76c001e08000ad2133f880661b907c0076083d6790000908014528ec800726733040096417c58038a07ee4400040806401000d748006080ff4d001f50804a082520d0001e4802e71298000ec710b58031608025270026dc804208001e701baf8801408016e106df10803401ba680026,
  0x80c7190007e4837c6167ac003e1c70d8004004eee800180ca998000c01a2b004520355ac000408001913353dc80da04f9d000062ede4c00220800e7100408080300815a4b0010e0800e09c5fc002808075b50112a48038080da7d003ee480840803341000574800a075ca800080835b9f0000c8801c89aae000540800043113fb8803c080002908001f32eb2410002db115c00040a08eef00000c800e0807219006e1880581d05380018080136d0269b880e415e6700120081962b000870805c0a62b49000008806a08017bf0031a48140a3faec0010094308d00000c80242e854c004a0690b8004019d4480048080179b001068802a08490bd000054802a08001153a767080929dd08c005a614c4802e801df480198083b6bf000128803acea6e4008aacfe30000c0807703000348806c08014591d4d20803e0801a690b7f5c805208000650d3f80801a,
  0xae7d2c00040800d8b009dd4803c06b28c002c08000bf0303ac802e081e8bd000588801e1ea0a4005608082930034f080880300c000300800fd96173a0800c08000ef5cc8f880201cc1a8007008076db0002888078c5c5680030080a6cd001548800208eed9300005c801c0cd914009608086a70027908002093b6c00d80295cc009608068ef0063b0875c0803a2b0079d8801202a7dc000c080002b080085f0649f50018086194b00005c80ac08003774e9684801e04be880018019f6800140641000022b3ec7400ae585d20001a022ff40010cc00e4000e02e0f000100de1b00012025254004809faa7f00000c802408d54d900003c803c01dc04004e0801f7b000840806e080049300e1ac8034080534b008f3480e40800097029f34806008c05bf00005480e40800ceb0064d4808c080222b000f2c80160c0f4800c29450dc0042030fe000ba,
  0x800bcf036d5880d206fb44000a6e00a0000e080e197001c248012082320100022080425a914c002a0802329020fa88012080153d0071e48028035cac00020807b8b00f5f0801c080ab4d000d68802c9385c0003a08001a30800239009025000c0488f400240802b2700cc3c800208001f31baa08801e0274ac002a0800be91a0b1880960808d7900065c812413abd402de1332c8029e0819309000d74803c0c6a7400021e73f0005a0807a59005884804008012b94277ac80140815233000f7c814a10000ad03f2808088080036d013fb08036082e68d000054809208017cb0019a0801c08010c1000e5880ae096fb2b00000c803c3055740044080dcf900238c801e131a500012077584007c1cd88c001e0310f800440802e07034f3080a808003c70048e085b00802f810ad8808056080e1e5000884804e08001df56af88804c062220004a0f067400be08101f50001b080380803095000860805a,
  0x81001b000560809c0801bf7001798808a082d60d0000d4804028e1a4004808000670d9d04803008e0a4000c3bf9c4001a08000a308003f1028bb900ac08000e3178ec0803c080410900a2d88030080403f0025088012080120d0013bc807a56e870001208000530699dc806a18ce880074080025102aa3081740800e2120af88801604cdf40008050a4c003408030c704404c80380800c6101569480940d4f0402a809dba4047a0802bf9000b48800608112a90006f4803a030ca800184affe8000c080146f0672c08024080038f0127c88014050050004808007c301b040801e12dd540046b7c6a800080800e170018888016c5202c00d208044d7002598804208002ef01cbb4804208000d387f450804e08028d900185481740adcac0078092956f00000c801823ec140032534b68003c08006ad02155081ea08008ad03c5ac828e05e86002d208002d715cc74811e033cc00014,
  0x80f9cd0040ec805cdaa92c005208000e308001c1133051000e13ea5400340815faf0001a4801208001bb040968800205cecc001824382c00940800c9504224c80140800cb3001afc801686eba8000e046d6c002e039180005047e8a0002207d5a400422a436800562d3f5c00663185600010080003b12d080800c5d4a5800320801a5104a2cc80400b204400260800aab3afe9881fc17b740005c01f59805f2380e44001449cdb400540a91e40004082090f0009cc8008adcb04006459cf040032080337900721080040bc8c8000e6084940004080cf890011ac800c080d52300069c806c080102100965480080800f31129d3c80a20802773041060803c1325a80034081bd45000540801208071e10184748050080efdb0008a48240083f4f900004480d6080bd8f002c70804208007c332ae94800c080562300747c802a0800f952627a08020,
  0x800071080022d02a4e1004428000072e1c988088080aaab0006488012080004f6eeee48062025760005a7487a4005e074eb00008223ba000240d50f8001609c234006e0705d000120800e5900104c8066408760003408006d30c4188803e13228c00040809fa3000174805002f0ec00340804b77007bfc82965a0440053a0802821036ed482280806f3d003b44802408018370022ac80100e3c340074068984002273519800860bd43c003c136dbc00040800067080033d05bd050002080022308002a500eb5900400800a9900748880242f2950003808054b3000320800a05049c002601b5c00016080f7d300030c800c08008270287dc8060c8b0d4000c083018b0000b48008084a04000606cff8001c0e22f000600800aed3dda9080540800b9b091cc880a229a81c009c2d04ec0066080059f00daa084a602599c03720251f000e2,
  0x2e4180060089879d000088800608013ff20455c805847a9cc015608c10000da23de5c061e080013909901080600a04ccd000010805a088006500011c8094a896e40038080085100c6dc802410f3dc0006080004f0d0d90804003fdb00008080033d0855e0801c0800be9003b88800869f2d80040086d3d90000a8802008084ef00206880ee08005151869e4801e08002090800239065a010012080276d000b04802a0e1be8000214192c00280b85e4009205447000360aaa1c00280ccfb4001a044b6000be10f3ec003203994000764da75c00562dd418005808433330002e881140800f17011370888808004935976c080060754bc0068082be73000cc48006471da8000609f6d4006a0803c35004c68802a08006f10028ec80028788a0003c080009508006d901a8a900100800455055cf880620b961ff0000048022080474d006000802008005650052408010,
  0x8000e5018504801e0807f31000ea0812e08013df0a72c48154080015b018aec80020800a8b00ddc8805a36f9bc006608000a706210880400800529012ee882de0803b03003ecc805208000f1080026901087900140800a1300b710c04008007bb05e410800e0805fb30135a480102e55ac005c089b0c037228d1580048080089f0033c8806a080004308001b70655a5005409ad34000e080a7d10001f080344202e8003206449c002a0801aa7112450802e03aac4000e08ffa800100838f80024080b08d0056d0801408003ad165908800a08001330242f4804e080543700c70880ba70779c00920800ed500cfe086fa1cf3a40026080079f3b13a0803c0802ccb000718802a0800e21054c0480767ed0c80048080048100f168801e01eb7c0120080033b017eec803c15aefc000e0800125a86838802402e6c0004c0802ddf01d2c8800614b2fc000e08033ad00880080066c3b440048080036d009dc4801e,
  0x92781d00003083bc0805dfd0006f8800a080386f02e524802037f03c0012dca840002e02fcf4002408855d700003c800201a828004c179280005a1d1bdc0020086208300026c802a08035e7013c48802808003b300a21880e60828da100011c8148082cca5000294800e080031300ee1080460547d400800229c400c0080a2c5002e1c800a0802821054a508042139e6c008006a5ec047a08195bb000158810e770264002808001af08002f5016e0d004201c8180080a3d57800283c21a80068617dc8004c08005fb00edf0800c28efd8002a8c976c004264b3c000420a4d47d00000c801e080a11b000d80801a03d66c0096055be000480dea9000b2100057700558c815803efcc000a0808f4b00c588804408169df00016080280805d4f002a908012080125f019bcc8002080026500d3a880a208941c003a116df000b4080032b038aa880f6,
  0x34eb30002a4d7dac001002049c001e0800d2101a0a080180a28100026203794001c08004b1007d1c80960808f5900060081ce08000f108002f50251ad006808024f700559c803a2155e0004233867c00200800853079fcc802a08006df02f90880344214a00006031074000c0545940110b5ca3c0006080a7d70016d08022c4ce3c0006080002b3183008002069b24004808005cb0eb574801e1424f0013c08001b71d75b885b40979f00138d71260003405f47800b40800335368f1080bc328e88003405e9500044c29708006408001cf6bf160808ab14a7c002a0804ec1005d1880028d9f4c000a1990e00078dc9d100026080010104b8b4800a3074d0002008002a10227b080040818abb000318801a080de9d001ad480b401f3f4003a4f5eb800260835ff300017c808e0800b510314d0817003bc900160,
  0x8009f7032df0804e01a70c002a08f5b39000060806208db355000014803406b6940032080955f0084708010080033b0419d08086081acdd00088c80e8100013d0762fc81f408389f30000d480dc084085b0003cc831ed3b8e801ca0806fb5000e74803c08000a7033dc4803c363c74007808030fd00067c803408000b329397c8066080f2ef001f508054080027727c0488036084483f00048c800cd7073c00267014880012b5de34002a1b22a0000a48a8540032031138001e06a0dc00520800aed008748804e03965400080800b5701ddbc8022080c9530001c880380808fc9009e48803009d33ad00000880a208006f1019834835a0802c77088af08016039d8c001808002390078548026080039705a8f8802ebb63bc00b401d28c009c080c98f005e1482d8080163d0017748264038aec002408002c59b026c80040489e400720800f0d008940801808001f3080021d00fbd1003c0804d290230588044,
  0x80017f69d680802a0935c4300000c80867b6e600064080031d027e888494080bb3d0095b081442db31801d408002a1017e008028080b893000db0800891b220001c06b29800140802cb30903408042086496700023c806a0a92180020081b2ed0001d881d802f5c80044d1e790003408000ad080040f01d299003002ef9800240800b0300ca20801e08012fd007f14800eb52d28000a082ad5d0000e4800805d41c000a32b59000080800fb314264080be460b6c0036480498008a06462c01bc080047f08007ed004795049a0803cd1007718804e0800be10091dc801608000ef53eef0800212905c00420800a9f0042688082080694700f3fc8116080011b041c688156058bec0012080120d001dc8804672e694001408ef25d00005c803401c50c000e03b2f000062df104003408000c507cbfc80060801a1100bdf0800e169db4004ec4ffb8002a76d8f400fa,
  0x325b8800d01985b802c40c25b0002a02c73c00240800871008c048006021df80068080263b0153c8802e035ea40006080a9bb0004b0804a0918e1900004c807849ad14006a08019310a97b880680800b6f008dc8801e0813951003db48018080cce900362c809c08025930042ac801009c9b4000808007ed04c56480a62b00c8001415c74004663b6c1c00140fe2f4000408009f500a68c80680805eb700172c800c8249fc008208147830009d882a20229b4021008042e3008044801e01db58005a169dbc0012080268f109460801c44d6d800420804451008094800608008a50155b8805a080078b00cf6c801452790c001e08009ad022600800408007eb1af988801a01a144005208002abd37ee0803008108430003c0800c0837cf9000768800c3008d0001e080340100171c803c080035b0396b480f6080002b155a9080c872b6e000400cc1200030,
  0x81cce70005f48002862a18001c080033d0714f0801e45b31c001e1349880074080a4cb0019708094080024b056808806208834c008408a1335000044800608069a301efd080820800283dd90c4800c15aaf4000216e9100058041be000320d33240036278b90013c0800ed100115880ae2d9d5c01b20a8a880196080da59007adc804e080058f002eb08042080063d6aa49c803602f6a000068c598c000e040d380006080059312d95480280801b5500912c81e604a190000808022b700428080e4088bf800180800d1f2995e8806c080049302d970802a07d554002208002e308007610056e9000c0800095a6ef0080505e2c20004e1eb26c01860b0c5090000088342084b4c7000034804608023f3001398803e02bf3c00122abe4800660802cad0028c4800410a40c002a080003b1474e080c20802beb0054f480280801c0900110480780800425c8d2348032,
  0xd63a88001a08001f7123584801808011594234e4806608701dd00014880ba804c4c005a0206c00048080ca5b000310807608015412f673c8138081ac0f0004bc807e080177700d5188038080060d02cdc8801005a618006e08088d30060a48112a546980378b73228007e080746b00060c80a417ebec000655625800360ca38400586884f400260802fcf00cb60801e01c3dc0010080133700a46480ce2a62c80018952528004608007131b73d4800e080a2b3007c708006105c04002e08519fd0000788066080016100bb2c80080866d2700008c80c6316880000a1c2bac000208004814d63188012081193f004da48016058f9801940801d8700eed084740800be101a1e880580802329046a5880b025dfa8003408001610fa0508404082334b0003c880180342c800241419b00022727aac0008080351d000cbc80167b49b0003008000e502e7708012,
  0x398100018081937b0004e0806608056ff00120c80725018700012080008b02daa480920806ff1005e58806a3d097400240802fc301b95480140800df311dcbc80840af6340084080bfd50052ac8010080022300803480260801c99000808807c080032b020130803802d80000b418426800e208000430c6e7c83aa080827b00ea8083cc525908000a0856be10001ec80240800dd301be048026369740004c08033730018788032080028d2db494803c082a05f0005a480584b23ac00381e9644002e0808717000390800608003e50076d4801208000250afb60801818fff0005cddc428001c080011b038d0080260800a6f07450480520800293106d10803e082d2ef0004cc807208122270049d0805a080085900d12c806a0800d010100f8804208113650006548054080850d00027c80ea096b58002c7b81b00060c92bd00160080260f00b130800c0801fbb17bdb8803e085b11b00002c815a08000c5072a388138,
  0x8fbe31000044809c063d5400249d72cc01080e7704003a59eb90010201e8ac00029fa5b800340dfe00003811c29000308cd050004808071050137e0806c0818c7f00050880600802af101062880102800003080006758e37900120e18dc00840800527431f34801e0800a21001680805a080017b02943c80e00800d031eddec850a71b2f8014808c87af00001880020a561c00540800e3500d95480040cf174007a080f5630001c0817208167ad000114805a080c5c300046880080419f800240802cff012e508022d36914006008001370800167016f150042c3da28001a20bffc00040808c53001e6c80ce063a1000700e8950008c10ee680058080135d00232880500889647000028817e0800971002b8c81d6d9108003cc84962800120800b1b0b10048070196adc002601b90800ac080007f08002a50f0fc1000608000c5080019921da0500440805aa3004994802e,
  0x27b4c001408015290143e4800a08001153a96e0803e0643ac00d0220494003e080015d01cc28806608002c501bc04800a080028309b71880020753f400460803347001cf880ce0801051090574801c080047f08007eb00381d00681956ac004c0802c1703b51480b01a833c02ec03489c01acacf3640124080221b00867c805a13cf50000216c0cc004046d454004a0802c39040fe88024080283f026d108022badb6c007a5a9e780024080dca90036b0808204aa9c0050080043f006644802a080091d0833c880606228b8002e0808c27000e9481c808004a30bfd24807adcaa8800a208009056da3b4805e08014d50031c8807e08000970ab06c8024080067f0095c4800e0863980076080941300392481020802c2300f43880260629540010080031d102fe483e60801ead0fdd30815a0800a3902dc0c806003cfe4005608010af02cfb080520b9cf400d2080061f006dc8801a,
  0x80946300eb3c8078d0ad2c000a08016091c395080540803857000738806c0806b9500027080486c7b6000380800ffd00a2d0866c0b75713000008801e0323bc000a0de8b80036080ef9b000d748002246aa800b2080baa300546c802a665760000808002f95a06508040081116d000150804808016550051c0806c6732d80020118af80010bcb9980030080017f1a56688048049bd8003008b6e61000018801a23c9bc006a08005cb002fd0800876d420004008152f3000360805a080009541d4ec801e37f8f00024080004731c27880060854f7100006c80ae08001df041580801e080550700039c80140802a9d01f78c805a0800f170e84f880460905f4013208051a1033dc886860800409080055d00c8ed001830317c005495f644002a08ac9d5000040801808025f7009f50802203c2f400320804045010988801c057030002a6f9324003008349550000b4801e01f2c00012,
  0x8003290800509004be90064093e81700003080080800fa106b9c08006083e7670002b4800a08000c5015060805402a0d8001a080166d000e5c80820800af30059408018cf7ad0001418def8000a080ba550042e4803c061974002008045af005af480360c6a3000a2d4112400661d2ca000420801f9100093480280801f0f1523ac80320823cfb0001a88016080013308001e7026a0d00140803f7d03f0d4800a080044f01a400835408049730022088014080af330085f081a20800305019104842c0800757021b648032127570002a08030fb000fdc805a13cc480030081f1450001d88006085e25f00004c8022095b2b700001880060800eb90130bc804401d3cc001c141dec0002080321d01d63880460800d850069cc80380801e2507eea48124c185f4001208019b50d0bc08002080017b05990c801c0806e95001494800e0801a69004568800c04a27000220e3d9c00d27397e8005c66e950019e08019810042448060,
  0x70eb100006191f7c002a080306700381080b60805e73015b24805e3d2438002c0800481009910802424fff8004c08017e1019d10805009aca310000108004046ae8025e0b4eac02841a9864035e08002f500dbd8807a0801da50493dc801008031db000c3c80569e58c8009a71826c003e08001910222688034080026b06b190806c08005ab012d68800c042a20002608016550012d4803605fc9800545c488000160805cd70003fc800208000b308003710565310052080892d00114c808c080748d0020148010080038b026dcc802a0800ab53766e08048143af0000e02f104007208030ef003d70806408073bd018378805a1c1dcc00c69ab7f8014019395807d20802ee70006b4802a081b66d0014d0803603081c00068e8a68002408005fb3e8d7080080800053037c40802808680f90001b0800e3aab0400a60805f33002568800e03ded4001208a87b70000288018,
  0x438a5000200800c910012d0800a080001d08139c80569da47000100873a770001508018403200004a091678b00001c8118081908b0005948060091a9406e41f9d1c00026b87f0001e080775d01628c8018082753f0005fc8036081e00b00029880a2080268f00126480300800b112cf714804608010a30992e8801208531610001a4805a0800f2902157080ea7e09e4006008009ef7569e480029cd828000c0800773693e20802e0800281251c648014080013d00f6f48022080089f0a6d28802c24290000480804c55001bd080220800581002c7c802408000e50cd53c8140080cf3b00026c802808018a70021fc805c41b10c01ae080006708000c503bd01065c080009701fb088058871908006608a681900003c8002080292100abc8800c02a290001e3ca9cc002408022630e40348018084a273000094805408209a500029c805e0809f8f00058880504b1e08000c5671a000040806113005298801e080d5b5003fcc8006,
  0x6b123c00d2a12cf0002808011e7116340802c08a795100006881960800737003174801e36e70000a208252df00044484740800935002c34802008060cd0014448042086c8e10000508016099c9c01020801e2f009f608138080050b0362d0800208010c901ff9480460801271072660801408000c508000e501e249000a167c4c00140250c4004e08003372c6560803008077e9005c80803c080184d000b18800408007cd00e70080f80805297000ad0800a04e21c0026039fd0001e16772c000a7a95e0014408006550267a881580800dab11c25881e00802ce9003f3882bc8772f000507146b00048071840007c08353bf0003a880560a34bc014a0823e09000a2881800808dd3003508801c08004eb00597080204b88700010728a30004e0800e1d0077ac800619a8380008080962f00059880821000107065c04809e0403a800de080acf100955c800a080214908cce88042080a1c5000cfc802a,
  0x80b2f90009d4818608005fb0408108018080037107d480800a080e32700108c801848d1340024080062f0b6f048042ccad10001808001a300e9408020625c00003408007d3347e3880800f99e800460800a6f01854c802c08003290247dc81a808079ff0068f4809008006f7005e2c828a08006a30180d0812c08092cb009d1880060804115001ae4801608294bf0001e08078080a6930091508036080ad5d00020481f41f4ee40012d3edd8000a08004d511c42480380800493007f3480340816ab10008ac80720956e80038065ab80046080088302cf4c803c021d2c00500800233011d648052b80770001e080181301794c80620faa50001e080009702371c8064026f34013441a904000a0911b7b000030803e,
]

theorem S0 : RSFrame.seg 52999730000000 52999730998370 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510014555454055555554555454515511551555455555555555555451515555515555555555555550555550554551555555550555555515555555555555555555555515555555555555555555555555455555555515555551555555454555555555555555555455555555555555555555515555555555555551555555455415555555555555555555555555455555551555555555555555551555555515555555555555555555554555551555555555555455555555555555555555555555551555515555555555551555551555555515555555455555555555555554555555555555554555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999729991808 0x0 D0 7585 = true := by decide +kernel

theorem F : RSFrame.finOK 52999730000000 52999731000000 52999730998370 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510014555454055555554555454515511551555455555555555555451515555515555555555555550555550554551555555550555555515555555555555555555555515555555555555555555555555455555555515555551555555454555555555555555555455555555555555555555515555555555555551555555455415555555555555555555555555455555551555555555555555551555555515555555555555555555554555551555555555555455555555555555555555555555551555515555555555551555551555555515555555455555555555555554555555555555554555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999730 * 1000000 ≤ n → n < 52999731 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999730000000 52999729991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999730 <= b) (hhi : b < 52999731) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999730 52999731 RSData.cov b hb hlo hhi
