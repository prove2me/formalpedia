-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999675
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:54.894146+00:00
-- url     : https://prove2.me/submissions/459e8042-25b9-48f2-9cf2-7fb69ca06331

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999675. Every even n in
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
  0x800107080010d00e49900461e4e84000e225410001e315dac003c08001b7026924806a08002ab00796881b8080419300be7881020801d410063ac81f808083ff000cc4808e080143b0505988114080006159e5c08054082c68f000af880bc1825a000240802a9d00b348801e08007f7009f348006805f300010dc8390004401aea8003408001e7009d808122090544500001480cc0842ea100029c8076030888004208bf81900008480965b8d6801c2080138105cff483f265f6e000c008017e90047e0803c1e908800040801615006960801208001cf163df4816a41bdc8005808002a508005650119e9006c08003a93449a080020802be70878cc806008528610000348010082d8db0000548026080450500175080101cbd500020028730001602e56c000604f4b8002408008e1023f708024080032b03f31880cc0804d1b037e30803006bf70004e2669ac0012080017b0120f080320e4794161a,
  0x8005ad004dd480060b58681000008804c0809b9f0002d081c4144968002408000b508001c902ae0100520800b1b00218481ac54f7b402fa080a5970037f0801c747fd8002a080577703069c8068080739f00091c80761609980114022e6000f20800edb004664801608032a7000ab080060804e0b001a34800208345bf0002808012080220300097c80161d7db0006c0801b9d0c9288808c080f5b1000d408040088d40005a02f3940044b482b40256080051700a368815015d2a800124411ec000202ae50006008006471c66f0802a0804b850332ec806c080032b06160c80300801bbf0013f483c00362240130360fb4004210c1a00006094c7400b40802b6f0a1c0480a8080b71d000b4c803c4eb91c002a0812947001e30801408910d9000098804608008ef0a9dc4800610a130004a08005170288dc8028413de4001a0801c550a9178807c0207000050046d600024,
  0x8ff64000e0800e59004f58801046c308003003eda8001e1c878c00bc08014590541b4800a0803daf05901085fc0800a670045288012080395b001f7c80c00803659000ebc80700800c2500eebc8006047bf8004e20c46c01400804115009784808e08005650458d08014cebb98002208045c7001cec8008126c44002eacd23800740807b4f00db5080361761bc0072092562300002080a20800fa30fb3a4801cd1916c003c036c0c0002c1d1980022080474b024984801a080832900c050827a0804c0100381c80ded9cec00102d76dfc02b809f9cc012c37cfec00a404159400524d7498001808016e1003498802408042d3055f50800e038da400547a5d44001810000474f3e1c806624a690005a0bb19d7000004811e0a7ee0006e080a74d00071c8130728e8c011c0800a9f6778c48010100a6400180e24040014,
  0x818a9100114c807408020a11650d480069c960800940231f00006908c1c0066080007108000830b5ab9000c080004904c20081e808029a100073083e2080cf7900428480da0a31b15000008800a8bf3ec000c0803d2d003f5480120800b3f0074e88002080240b0013dc8030080826f00091c8244080bd1d0008f48006080023935211081262dc8ac002a0f2f10000608001f3008f34804e0bf448001e06d98c001a0370480022080152b0177548032145df000661b0454003c0d9094001e0812fe90007d080543f5df8001c031e900146086371500004484bc019e74020808357d30000b481100800115017edc803a1c84c8002608040b70007dc802a080718300228880042800003080009d54f5e1001a0802e6f0137a4804e493070006a07e594004a064678000a0800d1f005e2c80420804c5502c55080240855e6b000168808408243050000c080e62a97dc00660800685011888800a,
  0x27ea4003c3ff4cc008a04e8b000580800b57001c20824608025270e889c803808000bf03920c800c08074fb0006a480f008004a90079f48546cac6a0000c05745800421a38ac00640801a2100d194801a25b5a80004080016f015f0080020800251080052700b4dd001c01a54400b00d87cc001802da0c004208002a52ac8508058200400000208128d5001d8c80c60df6d0000a0461c4003e0813129001120801003444000480805fa10250b08030082cd3b0002d0800e080008306b504807c08003fb06f2dc8042080012500d3988078938e68006e08005e70285ec801008012c1000ec4826608083e900058082707cc76000245331b8001c080360500cf6080302484c0000c08068bd01d1188006080e97b00060c80f606de900132080164f03fd2c81c405be04001608032f3019f6880380803c5b000e38801204beb400422a2680001008008a5233520802a,
  0x1a94c00ce0800059046dc880420bb27400dc080088305dad4800e080a0b5003050809a080085d010b5480a23d19b800f008479db000078801803b568026601bc04041a080007108000bf12821901ba0801c0900a79480d4a4b4440012080389904f9e8800a0a5fb400120806467005bb0802014a730000c080015d01bec88046cddc4c001e08001af142a10800c08007cd355488800e056fbc00540805f7700092c8084d116bc00f612e080003a06d1f400421552c8006806eee80018adcaf80006080189d030c7481f008002f5029d848090155e2c00ea0838c330000d883e4080226700a620822a0800ceb00fe3c802813dbec008a0800eb7003f48804a0becdc002893d2240042080392f004ec0805a07c0ec0078080060d02c664802043c61c000604af900004080335f0005e8802601b10c006608002e718877080280819f250020a08002,
  0x9aa9a70000188062038234004011133c00360c985802a82b50880006080f277003724805e08000ef091d40809c0c1b78016e23e0ec024c09e49c00de0800d69007ff880540805d31014c10802c9a6b98003c1128e0001808008c346be908064087f493000138801409f7c0004213715c000408003f51ed044807a08120830002c08006098c19300001480300877f45000074802a08001cf2f0f808016034944002018cc2c003a244c2000f621c5ac035c088564003604a0f0015c080098902055883482adb6800186d7ee8002208000df0c5a9c8018aebb74001a02b6300070080080f001d1080120804bf70027b480de0801f9d003ed0808627be940058488de4001242d4700002081512700031c808208073e700c4f8806c0820a4d0000f080020800f7f0267d480600800c3104d824801008009ad00426c80060800047043800804e,
  0xa363dc005808bf74005a08007c9003de0803c080fb8f000258800e95f7bc005a080325d000928807e521f5c008e0888c0035c11ddb8000608009710193648036081019f0019d0802a080847700091480640800b1101ee04805602271800182065780006c1f4bc000a0703c800320800b7b2df8d4801208a6ee3000070805a080305900b8b4803615b15000d02b22d000e40775f8001407f040004808008e9004c9080580a6c80002a088b9ff00003c81bc1d1eac0060080002b07029c83784a8fa40002080075100b900801294fdfc007008004c7003a5c80ae080023b05b02080b4080c133002bf880bc0801e0b17e3c081b00807e430003a0806c0801a2f045698801e0809b450013b4801c08030fb00495c80180802fc30006b4802c080047f08004a3008325003608058df0089e080248e913800180819b170000e8806a089fd1f00008480205fb144000c08077f3004e8c80fa,
  0x802635019fe4802205886000380934bd50000108012bedc54005a0444b800520deb7c00f8094291f00001c807e0cde28001e08113dd0004f480602366b40058080009d0800139016ac5002a08076730021a88284052640001008f762b00006080242db1a8000292de440028080c4f100116480840800c9103bea48536080ed11006cd080ea080d03300019c80120802bcd0013d880be11b5fc00480800df3078b94803091f26c00022026e8005213a21400320803feb049760800a2b5a14008c08008710106348040080005356c01c8038080143b16cebc800ad25a30000e8d4e1c005e0803f0b00a5d8812208002e7008fa480f608173f30000b8809a114594008a083bdb50001e080aa023e4c02e6080003b08001250ec8810012041424001469116c001c04bc84000e0805aa10014e0809c2cc698004697c0a4014a08006add93788801e08000d308005e701a06500a4,
  0x8156bf0000cc80300801433032064800c080099b02249480260800a7b00e740805408428450002488064080010f1463d0815203ef2c002442e084000408ca01f000054802a080040f00d00880600800b8d00bdd8800808019a30e29a8806a0800115a9a30480800800a5765b8a4813e08055510020f886123ec4a40022080a80b001c80804280205c000606b2b0004a04286c006a8a6fd800800800c0b003f888004af5a80005a387f540012172de80200546a880012292d2c0016279df80008020918000cd38730001612471c00060804a87008b388036a8f30c0008080392f002c44800a080bd71003258806c0800233080038f007351003608004691a0544802c080041b3fd26480280801949001fd48144096149700000c808a081c23b000d2082e833aa70000e08425e90004848388080024b006bc481281fbfa4001e08017e1014d2880040c97b000a808093dd001e00800e,
  0x1d00740252029048003a080022d148074800c08e7a0d00002480bc080134f0e0e64801c9427440018080904f00054c800e116ea0000a082c5d900015c80380813c3900014c800a724c980074021b6000340aadd801700800e9500273880cc071c8001fe08009ef0028fc8010baf144000c6690fc013409bce40028082c31b000834808406360c000c08418f300027c803008052c700183c80120815edd00069080840860c8b00013880060800dff04d994800e08085ff009440801004122000062ea64c0042080046902dff0800e09f2e4019e08003a1071c9880d2478e1c00be080026b08004cd006049032a02c55c002c04783c00280803a130005ac802405994c003c08061130036cc801408a2ee700004c8016080006d08000b5294259002a08004e141081480260800dc901bd78800a080068302c2a48012082f065000090815e8e90ac00342a7614000c5af2040078,
  0x1575fc00300d84740056063940008a033b8c006c097a2c022e08062e900063880be07effc0002080172300ca58803a0804ea10005ac801e0803eef007458805a0b387400149ef4ec0016d22940002a0f345c0002450988001c08026cb03f270803e2ecbd401b40800257053afc80689915bc0010661c14001408128e100010480be082e6cf00034880e4088c44f0000308176b63ee400484c55740012245c50006c114d8801ea0826beb000fb4815e08008f5001ec8803408005110e8680802a04e09c00320821d5b0013b88028080007108000fb0268c9005a0e0b5c008c084fddd00037c804608008ef1c032080300c05400026080011b2ce804801c080bc9900018c830212f98801f6c55a9400f808055f300de8c808408041f9009bb4801e36c928003a0802abb0010448074082d3010008e480541925a4003c0800dc708d4348048,
  0x80002f080045505229103f207570c0022085752d000048802cb00c300012080217d0274348136080794b000f0080e018b4400012082d27d00052c801c03c7bc00120800191009840802a08027c500189c803002223c003e080160712f4d080ee080265900093c80b411d81c003e08007d30054b080b808930a7000120801e0806f0d007b248012448800008c0801b31000a88806caedb7000ccc2abd8022c68dc60004e0801b23137a6c803208686003c648d2140012027a300034080b9e70059588036082745d00023480660803469006270800e1728740010167e5c000c0ab81c0050084e6df00019c801c08005770633e480320802d1f0be3c080160c414c009807c8dc0010080042704572c81944320d402624a2818010a0804e79010d74801608007ed004458801408009430020b0806c0800dcd00cc88800a0800233080023b044bed004805262c01820804ded00f5b08052,
  0x3a71a8000208005d5002c7482a08fe85c00340800883005e2c808a6294d80006080a2af00132c801e08001f308006d900b1c1000c1325b8005c080233507cb10803a0866dc007a0800df300824881c00c12780224142840003601e6c40046080c691006df8801e049b840062cf6db800b80e81b800b40800185031110801a08095890010cc8016080a09900bd9080ce089843700001c804c2674440018080170f256d348060086f41f000054802c08ebddd000044814208018b31f29308230080004720bed0808208001f70161ac806608001af0b2c20807a08058bd02755c80ae0801f7b008f90811a086daed00008c82bc08000e308001df0125ad002cdc0bec0004080d5490023ac800c750fe4002c0802ec107864c80123019d000249d3c4800180800c5f009b1880640804061045b10806c080048b054858800c08009d901974080380825aa50000d080100825417000630801e0801a2d001fd4810a31196001a8,
  0x800ffd0017fc800c08232c700018480160854e1700004880860800ffb081c1c80fa080ebfd00013880d8adb698026c6bad3000040804a89005bf8802481be800024080023949702881d0083bbfd00065883a64dfd540072090012d000048807e031d340014080002910fa8c801e0800d5504002880160204cc006830b30c00300bcd963000004800c07a35c0004083235d00039c802c080056500a31c80520800e3501c230810802a780000c760188002608000fb015b5c802ac99d4800040800a7f2affc0809213702c001c0801edd0ebfec808c8a922c024a08002b3013668806008013df016b48815e01b5e40288087384f00005c82b8126ebc0028ae97d4001208116fb0040f8801401cd60002e27473400420805d5501e6c080440811813000d2880160800d790087cc80240806817000564800808053f3000bec80420802d1d0065308012080227500d0cc80ac08020a1000e7c8036,
  0x80efe9001ad880960802ed3010c4c807e0801ec101f25080bac3fc04003a08050290003d88260082301b000c58801e080011908001510131b5002208aa501000018811408008830021c0806c0602280006080031d01308c8042081a5c30009d8802a0800f4d181fa4802a083561100015080d208000899c40bc838a23ae8800181cbaf800e6d56fbc000413380c000e4ee03800160801c4f000dec80b0080292300535c803a89b788005a08017f50b76fc800c01e56400024b7c78001e0800ef900b14c806c081c09f000cbc8172080b3ed00465080a220b3d400320811fcf0007b88030169838003c080572300181080120823773000be48006c1b2200270a44b0002aa08316f1000834824e080026b018a10800a43a274000e08006bbd2e6e080948014680050302a68002e066a14001a08000a3032e58807605901c000803e29c005a0800821002a588004088410001a,
  0x804729043a4c80603bdbc4020a08002dd017a48812c0a51e00002186364000c0849f810000a4802233fc00002c02eeb800fc0800d3f2228f081b408002b3006f1880c07b45780242080b939001c0c8096084514f0001b8801c08005a7092460801e1d53a400ce080013921656880300800ddb0045e880d8080004365cb58800407b990005006b2f0000608005c9005d448016670548007203c7a40062053dd0023a09a3b400ca0470580128044ae800180b0a08001c08000ef06bb50800620cb7400060801d35020bc88012080df8500228c80debd61c804e20800469039ee480540876c8b00003480341be8ec002a08000a308001df01dc7100064ef3b40078151554000c08152330017ac800e08018a701a3e080120802c2f000cf4800c0800d2b0044cc80040800b2d03f6fc812208ad21500003880540800191015a1080100811d31003450800c0565680020,
  0x8001750336f882820b02dc038205edd0005a0800f5300e2a4803008016e1002b748054058bfc03b6087504d0001a88016371fc4001828000030800083bce21d0006101b8000360800ddb189edc801402a934003c080035f2288fc803c20255c0004080062b026004805a3eb2c000320804c730003648006080427d00283080d808165130003a0803c035ac80010030d68002a03a47c00ce0f99b80010051d9800a40803f6500907081600cd7d0008a0800bfb046e0c803623445000060822487000144827803b984016c0800aed30a5b4808623d55000b877a1e0003831f73000c0080071301dbf0801c08015490022f8803852355800ee43e9fc011408b314000edb4918003c08010b1002570801c0650b8002a0802dc7043e0c802008000c5080017502872d00a00803daf0082bc800e221f18002e7e6324001202da68001e,
  0x11c14001eab80b8403663479a000a2080634f000384806e07fd000018081449d00013080129db6f4002a0801d950426b8804208001bb027a4c8022080042700def080081437800042081f55b0002ec80e20800e1d00c1c8806008001eb08002e70219a9001203d4f400326722b0000a08024d9001b0c803e036920001608003470800871005d55004208003c7004410804212d38c0050080266f0096448060080188f00b39c81300802d4d02403c80b008034bb000c948276360e20012c2479a8002a0801ead03e45c8448754c14005a72e010002c0802e2d000f388006c5521c001604db2000840801c55003438806c02a6c00068072190004608028210b798480060a4538004e08027370a4ba480749f8a5c003a08056ad02cfa080d408010790059c8802e080d36900012c801e0801981009ba080800800f0d036da080040801db30231d8801e081569500171c802608024dd0009b0803c,
  0x800fd94796908030a681700028512e20003603495c0150080416b04916480206ee8bc00160817deb001a8880380802c9f00d768800a030c840054095c2dd0000248050080067912c38c800c0807957001f6482b2081aad3002020801c080285d019d28802a080736100e8d480068b2a68002608060d900a4cc8034080035f20538c80a40802669040214826a0813f990003b8850a26cc9c003408006170940a480140801b3b0026bc800a080139f00c780801808212f90007b080060800239008064801e07510800081d5018000cade2e0004619905c003208224b90001708010080125304ecf0806201efbc0088080fb1b00017480560800269d84eb08028080146f001e00804e0802a1301aeec8024080044500fb1c801a0800c9102f378802a61ac4400240823f1500010c802251ded8007a054f6400be066c180030080dd5f005718801e0804973008cc4801e080028709a5c080c60842d2100003c82ba,
  0x80fd31005714800628af9800c60815b4002a025e2800280fe98800a815cbe8006608004d50189b4807206ded80014035950004803aa20002a0498640046080019906bdc080b6086c19d00003480ee08024df092d788098156098015408003290080a0800e0801279015efc802a0cc1f0006c0806fa30004e8824609fef1700001480b808049e700e61c806e080387d07180081da087c10b000074807c1b7df400600bd0b4006808001af469c34801e08032d10134788016085a6d300005480060805f470192308050128ef0000a0800959074f048008260a8c006608001918eef40803c080004708003a116f05900640805fe300ca808066695acc007e080c6410004f881ce082cef9000a14800c08003ad00609c801a080076d6b9ab0800c080120d0c140880c60800d0f109894804809e53400520804d8d0146e8835408000890800425044a91006008016ed015270804a081eb7500010c80ba1ee038003c,
  0x80006d0f0bb8812e02485400100eb0a40006053be0004e08068ef0230c480025928800226051f0c01e00cf66c033e08007eb1bf6288154027390000608001bb0ba324800e01f088001808bede9000098800a0a2f63900000c800e4cf3780058080d42f001608806e0864e3b000064800a08030b9007ff8810208005b302df6c80200802353006914802a025af0001258747400d0082eff3000264800e0800be100a1b0804e100000d08000a3cf7935004e0803ee70213c8806616088c00a202d5a8000636278c0072305848000a0803d730011f48002020920002408013d9006ab88078080970f0097b88082080028112800480120800f67001500810a2386dc013e0445300094479d48030008003e5004518803c669570005008238330000d0801e0835ebb00005c800c0f10cc002808001eb158d6c808408013f901c5e4802608002b333b698800c0800e1d0019608006,
  0x80059901a760801e08010a302a0fc80380807edf00127c806408000530c5d548036080f763002f40801401f318004c1b2b80000c0808341000ca8801e080051b7c7c3480a8080e84f001fec806e0837db9000200802489a028002208007bb00b19c801e08004e1089988808608032170008b48024081967b000c5c87260800dab0059a880468d3474002008016e510ad74800a0801cf900124880300264780066080ad81000294800e08044ad013ff0804c1bfbe80072d7cd6c004208004cf005910805a0802e0d078f3c802008092bf000e2c802e08090b9000ae08006091044700002480781f5bf4003829359c00ea095976f0000208040080f5fb0002a0800208003f1080048101230500124e902800040804ab1018d5080080582a0005e082bc570000548072d35480001e759ef4004208cc40003608003df2c2ca4800603d75800500818a430008188082a1934c005a0800335080069d007fb1001e0800c1100204c8006,
  0x8df18000e0080009d0b254083c008036cd000c4080fa09de54900000c80fe055c70002e0812f170018b480c210c03000a2080085f0036ec804e08001377f0130801808001010216a08082080061f0097bc801e01b9600006328b5400a208000fb15fbd0801204784400240801ba70caf2c80420802a89021a2080263200fc0024071fcc001e080d415000670811229661c009801c28c0022025a2805888486b80158035398002e0804423001824800208e8f8002a080280d0013e4804608066e300262880440800e87001330803008002590318d08034c2d1c80024080040f0c16e08036a8554400380800b9309a00c80640397140054da475c0066080068504ee88801a0892d4300006481e4080096b005184801e0807993018ed0804a308ad4002e080012513d8208254082ec5b000118820808019c7031f3881b208021a101fd148036060cf8002e1b30fc004e,
  0x3d210c001e01f96000120b8924004e3047600018889310006a08354130005648026080010d080013d054231009c0801307004bb8805e1bf72c001a0803b39007448800408008e1055260800208001251ac2648016080aced000c90803e3be9f400245c4b4400160800089080037303be8100081ef37000a028401000aa084315f0000dc802808037a9001b6c822e080016f00a290802a83769c04866ffc90001a08045bb000c4c801e08010f100112080b808000c50a1af0800e0800eed0cfb2480700802fdd01149c800e04205800180800923003f688064080014b0800337032e21001e4d6b1400ec080f4c3003d6480d60acb600008030070005a080028300c3dc80c6956930001801d7a0003a0804d0500cc2480204283a4016605ffa000e608006ad0ae614807008001910800305033f3d004456020c007005a0fc00600917ac000c080009d2aee8c80440904f40016,
  0x800a1f03bac080500806b890012e0802e0666e4000e08001b7289508806608002e7012bd4812007a44c001e250d60004c463f6800242feb00007e0800025913b2480980cf7f400160cd96800300800c6d006498804208002d700e94c801a0801ead000e908028cab2400038080206907f2b0804e05ece4006a1661a00036094f74002c081d3f50001fc810c0763a405ee13900800060800035063a8c813410442c005a0800737010280806a0800f7f00467480b013a73400060206c00052080302900066c80300800683002bd4805c080768b01789c80060882dfb000068802408012310f0dd08076c17c04000c08006f10d278c80560801b31008480806c537ae8004808003739e15d880224335cc007e08012d105cf58803c080006b3dcf2080e02e0a600046335f34038408004a907481482e2080a2290004f881ce1020e4008008037c900658c8048,
  0x3aa894000421ba6c00380803cf70294c4800a161fd0006205a2ec006008024dd00077c802a0468e8000408002ab08ab70802608216f7000344801006819c001e05de28003c0806ae1003ab0803808000357ac90080cc04b23800a208190210000dc802a08009e3179410802e54d28400420f23700018c9c240003203188c002a0800043193318803008b8ac50000b8843e07c964047ec651f0004e080156500687c8012ccfe70001201f3140002099368004e0cd1b400d608002390ed90080440d8d88000408114eb0003308018112d40004a0be1b4002a113cc8003a080159700108c80600bf8d4002008001c90bafa4800c532d9c001002c91c006e08002770a4030805408000fb013468804c2cda500066950c04003c08010a5015edc844c8cdaac0162048790004e080bacb0005ec800a,
  0x80a8fd000d5480100800f3136cd74804e041088004214a8c4009657916800a808006650a2a98801404474000e208008270061a480380ddb4c0024081b2530003d4801814c5f4002e0800c2f0bfbf880262d62bc004c4a6cac008a029ac0009eb74d3c001c08007cf004c4482a80646e4025e16bec00166080013d00bc4c82180800419036f7c8046075978000e3d574c001c0803631037adc800c250704009c08001850ea0e48042080025714d63080ce034ef40034070fd40026083e02f0001408048080153d007e70801e8753ec004e08246130007588054080050b0501108118080a4ff000c0080800800c9d04c100802e08627290000cc800c04ac04001208001d3c0b928803208000e908002e7049bf500160403f8000e2ccfb400180c4a47900000485a42556cc02c40800059080037103366d003021c93c00060806c8f00033080680878bff0000808042,
  0x80038b1f9338805683044c001e0802e79000ca0800ac3282c0054080161b08100c8048021e3400aa080007f080023901d0c1004c11ef680032b593340058acee3400cc01f08c00a2085800d0000d8807e080136700102c8228080009d08000fb0622d500323c305800120809715000514800c0f3844001e08006832a1c30854c1e1828012ca274e00004468018007e9d31ac002a55e948001405e7e0005208012b9011a84803cb2595400d40800d2d011b0480120822661000068801c276f00002c0803f3d0345c880220800c416613ec805c08002bd0090748040080098514b41c807e08008c3011df0808c080023b011ff8816c1107c0008c089ac1b00005882ca08076b700555484e435099400020876c2b000038804601e69c0030080d96f001a7c80082f96840010334d040032080018d00e378802208002cf614fac8056080035f0044c8800608054190003348054,
  0x8006f102a6f0805c08207df0000c88022416424000801db9c005a07009000247b6878003c081c4330003b0807c0800a3102fb38802008074dd00e6088010080004908003b3034e19012606815400240800e710ee32c803e0801c19017248803c0800959013a30804608003cb0109d480d410000431d14048286021390000201c7bc01c0080a8550015cc804a02ae78013c0805761000d2080960844ca10000b4802a080f115003360802408000970263e8802c0800b8d022dc080300800649004420801c08001e7118998800e0810f3f0006c480f06b4b7400060800407003b2080c4126d98004403989000c008045c7009d108064080033508003a100547900b40807f5b0002a0801408733f300012880286267a800560800cf1029be480cc0800a39ce155c8028063d5c00c208009a919435080fc08009ad928178804e080080f0b1b5480464877d00108080037111022083aa041a6400de0800fe901f79080420266b40022,
  0x4c3ec00e408003df013794829a0800125144e88805008005150031a8801801cdd8000652c01c006c080d6d90019c4801c085f4f500003c803608000a710f6b0802c0801871002b7881080800281005998802e550194000621f780000808015830a5670809606db2c009c3b170c006001b6c40006080e7e9000140803608004cf261a64812c01a38c03dc08000c104203c80420801a7b0050408038068450005e23f52c000608004b16238f8807201c47c000c21294c004ac8aab8010c3a18e0011a0800139080017f032afd02c40800fd3001fd4801a0803a2702d850800c08037d500cff8801e08001c900e68c80a808c358f00002c801e084d94b00007080540805383000658803a080094f0065f48008083727f0000ec800a0800c950049b08024080247f060d688014087aa1d000020800a0800c770080dc8060c333cc01701ac92c0214080085f001e3c80de0800b1b00f04880321139b4006a,
  0x801a35010d9c805e08251c30005108026080f47f0021c4800c08ac65500005c802202ba28001e98675400c8080085d0458b48016080264b0011d08020083ac5d0005b0803c0825d650000e88046075444009207bf38021c25ff70000608026dd004c0c84d4080079fcf342480a880110c0028713574000c080998500021c804e080025900b898800e9d6654001605fac0005a035cf40014080197900da8c800408d253b00005480360380d0003c0800de5005fe8800208001af00af6c800608297370002f8801c080042d080045d007111005c0801b05000848803a08002f5151374802424da94001e0b8c800074104c08001804e9b8006a2f1804012008002230149ac802482a0f401320800065080015d0cf7390168080233303b08880e4022ad0011a08006112f2efc814004773400162c29b0003e4b5aa400220df290001a0dbf94001e01ac00002e,
  0x4ba5d800200800c9d00cfb8803608009490102048006101840004e080080f0048f4801c08000c544073c80300808cc500153c8024080022d241854818c1c578c017c080684b0004c481080803db500235c821c05e864019e250250006a0800f47028f44806208003f52411a8816806a07800f00802bf908f10880760811c1d001fa4805a080087104df58804839a2a8002408ce15f00009080240800f17017028802c080f4af0013f0809a0800c31041d6c80622a5cd8004024a098001202b7f4008a0800b5101806080d408d474f000038801208190f70020bc80460801c450205f8802608013af29dab480040800fad0090e48030b0000400cc0801e0101b66c802c08179290004ac80a00800b3f016ee4851608086d7000258833e0800265142bd4801606a2f0000608004fd13530c8002080028100dc0080280809b270004b0806c03601800f6080531500c354803cd6620c002c08003050d5044801e249520002a,
  0x4e1bb400180801a9300930c80360811bc70005d080fc0803e770006188110081e71b00078880d8080189d0a518880280805e730005e8801803ec2800300800e5900aa2880c008087cb0014e8812808d26f100003882d408001f303537083a22b437c002608332450000a0803c0800ffd277d38808225074c000e0496a8000a08002d701542c801a0800067295b80803c3ed758006c080031307c7f0800a080004f0b52cc802a0800c2500d368802c0800191009d70801001c4d00026258874000a08017b3000b1080380814f4d001480800a3f417c001a0607480082080276b00c15c8086080067900f9b88004080062b00e3a0808605db14058c088b91f0000248074c8be3400280f3054011095aa4c0262036ba0000c08006a1002da8800c080008b0203d080301d1210007a080029536fa8480285dd8fc002c080179b00d92480400800a8b013c74800609b8c8000c4b2fd0000c,
  0x19887c0032d4d1180028200b98001e0802e930599ac803e2f1a40000a080011902928c82b208059ed000b5880aa080d6bd00290c81cc505a940006080aa95000390803290538c000a09a2d80020080043f00d3b8800c08008238ffb0080b2465a1400a80800a9f002ebc800c0341ac000808019b500535480288253240098080023990f6648030300af4000c0eb5dc000a0809b9500ade880020c6e1df000004802a080014b0245c0803a06efac002a01de38009c08000495d0840805001d060062a0812b7b000574831856c1740016080023b0067b0803013a79000080800083025a00802208003f50039248012067bd8003e02974c001e0803d9d0035e0803a080003d9bd78c809802a8bc002a0f2c98007caf8f90000e092f74300002c80280b3ea400067eb89800061d5974003808014b100cc74801e329ec0000a,
  0xaaf2c4014a0808249002c78817a06456402700ad774002e7e8da8003c0b7570003c080050bb03bc880020800709004b2c80ee080006b080016f4b4c69000c0801b6b00180080500709a0001209714400160e06700060080040700399080320803631002b3c80be038df003e40809deb0011b88012109f2c003e080175d007ca88024705bc000a208cfa8700004c803c1a838400480800293007b4c800a080146b0b3fa080180801cb5000810802496b8c80036082023900068480200803cf1001f7c8148211af402be1d32b0009082e3f00006080006b031ca4803e053ca8000c0399d0006008bb5a7000050800c0800a6118cc888012080384b02213c80820800ef90be23080a408034370006c88172073c2c019a080163300887080120658fc003c0800b1100569c824429981400060391e0007a0800409080042d0088cd0036298e80001c080026b0db6d8804e,
  0x27e86400040802b3d001df480366e8c38006e08006d300289480067660300046080443b0054b48006029598002c080025702cbc0800c066698000c07e6b000ba32fe3c0004080328d00ad1c801a08000431a6360801e0dfc94001e082f0e100035880048f0e2000ba067f44003e020d50007008659ef0000908044229138012c08021b50011308148082a155000060840a41e9640124081be7b001e54818208023290cecc080341c20a80024765b70006608137a10001a480120805c6f0047a0800e08084af0020a4801c080006755143c800e45bc90001e0822acf000574810008566e700003c804e1138f80060080609d01ce188072708ffc001a0807dad000580801e08f15c001808006550246a480c0080039700df0c800a0800059304080800c1f7bf8001408005bf18b0c0801c082df970007f880962d6f540020a251c4004808006530051948030,
  0x25d328001a08005db0176448016a5043800307edea80096080201b016e24801a0829ba900017881980808f690003c8802a19691c0028556dac002c03b75c007c7a7d140228080986b00042c828a062c90032808318190004e0809c021978001e44772c0032081e6d90001a8802a0801369025abc802208003134a1b10801808003770caa4080063e00ac00d2084ee4d00009080320815d9d000224802808038e302bf44803219bd280042080015182b3748028080877f00b70c802a4373100002080058f01379c80b808025cf000cb4800e5c4ec000603fd5800090082d8530005e0801e607424003008043c7003cdc80f0080045d006bbc817208003d7384f0085a0080059319d34080801c0b4000660800443006964803008469550000f4801010000655c21348026055bc800c0dc925800540810e8f0001008022027d5c005005fd44002a0803af3001a98801e,
  0x8a32800280e44c8003808007ed0023c8808e14b2240032080041b035ee8802a0801337162f7c8058dab854008033d63c0054080ba7d0010b480f6080015108c9b0802205cc640294087216100009c852e08000594032d8802a080019101c1ac80261ec148001608002ab007bcc801a080296f00dd3880f42382c0008443558800260801acf00518c800605506000060cb2040012080006b08001613046f1001c06727800623b0b4c000a02856001280ac7f0000608039ef00170c802a080069d07a63080280ba2a0006c380dd8004408718ab000040806652284400180835da300004c80b2080a529001b608488080762100265082c80249c0010e09c6d2900000c8018244ac4001808001010c267c8012103ce000120b48dc00860a831000120269e4001e080051100db108078080a6f700cda08034080f911002ce880560800c4100286c809a,
  0x2772440036171548009c4840300004374e08001408012fd04028080340800329009df8800e08003cb00622c80300800e3502c30c80160802e3f000ab080922b613c004e08068ed01997080704e3450000c3225d8010202bf5c014c026bfc016608000e50e619080c617736c00240800371007fd482e81928f4000c08001cf0a6c5c80200851875000214800c08a53c001e08003f1011f008054080033b0320d880ba0805eaf000e5c801008032f309548480a20800b23001f8080420800b8d005e8c80566538100012090a6c001e08005f30cd4f080a80806427017b6080940801d6301a4d881465a4a4400ba14e538012a0800f6702f67c8032aa65c0002a02254c00360800527b81800815a6a0c5c03720881c9b000048802a487794002cd0a104003c01bc1400289f4b54000c080163d0f52bc801e386ee0000e08000c708004630208e5001e,
  0x803761000f30801407b878000c08106610013108012547ad4000608071f50024208006080049d09f524805a0800fad0017208022081c38d00023480380801c2d11c7f481660800067080015b043561002c01b56807607bc34800080800a210724a88022644544000202b850009a665c1c002008004fd00e0248046027ab0000808b76000060802f0b02fe94803c332aa4000a02a3d8000604473c000e0811435000760802e059fc400260800455020c08805208003cb08005ad004345003e04dc98001c080023b1dd8a080a808f490001408004ff0488d88060216598000608107150002e4800c080010fb1e8f4806c0e4b9c007208043390069088076076d64004812bf1c01020663a8000808003970087c888380800e71005838804a0719ec004608055fd00e7a8800e080198102bcc4801202e298002801a388006232b81c001604ae98004a,
  0x8008270ce66c80182285d40018082d5630005bc804602a9a8003e080094948227c8012a385a8002845cc18002c574c10004e080008b08001fd238da500040800269080050300bed50080080062b36334c806604bd400136081b18d0002648030adfba4000608024a1041b0880a40808c890086e0803c0441e8012c74bcf00070095490006008033c103b790806608009350e64548026040bc800480e3938006a1b693c004235fe50007408a0a3f0000c8828c0c7d1003a4089978000608002bd6799f480781b556c003c080b3770074a4801c0474fc001e0800035045300800203f0ac00224827a8005404fad0006008170ef0001b08074086cdeb000118801e0809527000ba4809a031788002405f550008457c7080008080033d1a51a8802a744c7c009601e7b8000c0807f3d001600801001a9a0004408099290003288064,
  0x7d644002a048760005407f4c8010008003a900bfb880021671d400164d96b800f0ab32880044081db07000ee080b20800125080015d0317050018041b5c009e08032f903515080300ada700028080005308000670a9ce10020509b60001c2b64e8001e0800a1f0cb994800c080bb6d000684809c081b38500027c803ec20420001c08001af272ef88060d54728001e10b9fc001e14a810003008006bb059370800c08172810013c8802c0801279000da08034032208004e0800a1300888c80023e2768000408000b3015030801811b62000060800107029cf480f0080009d08a1bc80ae080078b1f099880ec080b69b006a0081c0194b80003c080001708000df2b9f69002a04fc140030071bbc009208011fb1168f0806408010c113204880020807bd3009f7480520800107080043f023c41001e28d7240186082795f0001f8852aae90a4000408b494002a080028103a9f88032,
  0x9be50000c08047cb0005e8806849cb980006083f6e50002cc8094080300107221c806c080062b0689ac80a408007d300b72c82d008059db00929c8498080253d00db7480300836eb70004ac802e375d08003601a91c00021f1dc8005410403000101765b0000e31f0fc00100298ec0036080017b08008ad00d2d900540800aab48e8e080ea080281f021b94805a20c83800320b91c15000004801c030444003c0800f6b014604802a2c1e700038080148d00148081c8080fe5700301080046e6fe800200800a133a6e9880a208012b90c8b1c804e08652f900002882380805e8b01b858801e12b19c000c0803ae5000834808c02696c000a08000df080014b053ef9001410f4f0003408037f300fa988032024424007607384800661b74dc00120511f8001209189a50000248074080a7450009bc80a808a064003a0801e07000ca8815e122dd4019803a424030c,
  0x44850001a892e1c001805591c003609cb0000240800cf70f5338807808077a7000908800c080012592f770804808b8603000020801208003d70177dc800408005bf1d66dc8014080374500343c809002b18c0066080069d055960800c6d78280348108fe805340800107019130801e080586d0003448004036324003e080007f1cfd90803001e5b0008808000d3027de08038080cec9000230804608000a308004bd042235002608049ab003358800408001cf01125080420801ca50117fc80060812e050000c0801e080016107c5fc803808004cd4f3f1c8016b5e28800a85208780012080222110e864802c0804adb037afc80280dacf40198511ecc02784bbf8c044e094be9500003081b602ed7c004e0800d3d0031388020080af0900cae8800c0800be900b3f08012052aa40016080003d05a660808a0801c81002b448044108574001e8baf38001e080007f03db1c80120846787000058807c,
  0x800b2d001acc802204c140003c0803145002a18800e080565d001fac800a0806695002ec8805c08003f502aee0805208013d50068f4800c0895299000024800e08b298002e080f6790038c481ee08a5900040038c1000e4025e1800de080d2a7001014818e0809c4d007b708040080201b000bd083c6d0677c001805ae7c00900800259386bbc802c3fbf440024080017b08c41c800a081023b000120807408020ab0009c8801208003010092e480760800d8b01f068805c090ad00048029020005408047230007b88024673150009002e750000408196f700109880320833e4d00064c80161e0648003608c2d400022807a80084042bc001180800727bcca908468242340015ccc31f800140899600046080fa51000774802094811c001e4774a8006c01a6000004d10e0800a2080006d080011902b61500380800d3f00535c801608001b170a4d88024,
  0x20835400ba08000ef080010d38ca290024080097700296080040800c910d84f8806608023c50167c4833236879803ba08093430007fc808808002b3066444802408004bd00c00c8006a540b000a408050ef02219880dc0800a490a21b081223a1abc0006126100004e04609c002e08bc9b900001880420828f3100021c800e0d68e800360826f210003a4805a66f8380064080259f017b80808418a21800261ef5e40016080001f08002c529d601000c080428300181880da080215902fe04808208002932e3dd0803c080abfb000348802a065a8400300209f400321ee1a000a808000c704fdf080a60a23f5700000c80742547ac0004bf5d94004a398a800040c2bb000300080014b1a6d00836e080398b003a948004080094d10c2cc80322d4af8001e08b15c003016e16c00840800c91019ed48118068034003e0785d800a837e5a800480ba0c80042,
  0x8076c3009a3c805408012710cf58c803c350b54002e0800a7b002b08801808008f529abe880060835d050002048012022f980008353ab8003c08000c1017840800a36a61400120319680002b9f99c00b80808bd900444c801a08185b10000a0801279d924002e021720009008000a732d6c080140806943000748802808011ef186ee8800c080035f0101d0800801bfa0002a18bec4001608025930007208026639034006c080729b0012048018025f3c002461e304005e0827c5b000a6880024a60d4008aca7f3000840802e0d009c9882bc8a6090019a95fdc400be08012373fa80082cc0880189000028803404da00001e106704015206cb60000a08000ad3bcbbc800888806400460800fa712e8b080c80800c25006920801608008410024cc8014037b2c007003c1740002519e080010080011b00e268804408010e701d9008072,
  0x6ab68002a08008dd00c364800a9d92c0003208eeda1000014801e08036af0006e080280804409001950800e088b0400100801945116f34802c0800773361f4c806c0c2e96300000480760801da700d818800e063eec002e0800c611b828080626c016c00be080004f4e12c080200424000018537ef0005e080a93700777c801e0896455000048802008000df080075701d6c902560801073001d1c853620d68001ae05a534004e04ee58002008001370299988042030c4c00160a6ba80014080014b0caa30800a0801981000dd4802604bb30002e0801ddb0101f4801a080071f35408080040801f5102e098800e91141c00342bb9fc0050d1bc1c00820808e510020d0800c0389e8000808016390917088016205e24004402fe7c002808129e500012c80304828d4003208118cf0001a0800410ff9800bc08a38a10000a0800a03b6640348080efad00173485cc,
  0x8004816eeb4c84da08003a101d4a0802403c11800b208007550020ac800c3a4e2c000c01ad0c000871ae440030080239506e67480160800035216678801408004090229c080041bcc48004e248a84000c085c4a30000848032926060002e16c164000208002cf0416c0805202cbd400120bd0a8006c03dfe0004e08012bf000f5480063bb4e80042080365300524480140807db700067c80660800a7b274000800a08000f102cf648006080048b00fba0803608050ed00eb5c807e080071f037b78805408004ff707a90803c7ad22800262bcf64001e97ed70001c080591b000b88800e4f6274003a080480100886880180800139080026501207900369d6fec002a080009d3e0c88800c0808065006f008014074188010c08012af0099c080a81aa3f000cc0838d250001f884a6161d940058080040f51ed84804e1eb640019e0ae00c0264a3d754004a,
  0x2eecc003e08005fb018a0080a80811b810003d081200805d950003708202081a7370009848150080009508001c10e3f1d00ea080009d08000c12bdc590018039d38003e1c9b5c001208006070066c88142080538f001af4803237d5c0001e08f9563000014802a080020b3db47080160eef14001a08007b5d82110804e08006fd0ba7c4803609593800060800c890022648060076954001e18c74000ba62d3ec000a0cdfc8040a34f8a4000a7f9e300032512134001c66ad7c000c05e9bc001a080e4eb000c08804608012df1cd1e48014086654b00015480462e7fe8003e085012b00011c8058080008bc8e3bc800e08026c9054760800408003d70575b8806e080283d00121c8018080013308005d101c595002a372038005a46f234000602ca880004d65ff0004e080412103513c80420800161318a50801a0800c2500753480364e9c50013c080083f0984d880e00774580432,
  0x5acfc00380800a9f034f34800c08345b3000244812a085876b000030802a0809cd70042cc80180800a7f0eaa2c801e0804831031d10802601d51c000c31b4dc0036080009702a400800408525d90001f8806611b68c00420800d010172c8800210001c001c081a9a100021c801ecdbbd0011a041454001a7ccac800dc0806b410003f0803e100002fca6e9481080801bc503ea4c80360f0cb801420d82ac00cc0800fa302eb3c818c06cffc002c08000830224a484d2080546d0024a8809c0800d216ef5b080381ef8c0004008011270078c08042d04a6c000e123be000060b69cc005e0800f7f02935880241d4b1000cc081ec590005e8804a07e50c000a0c0090005408000fb01366880620800cb519c2c48012076cc0008408007f700a438801e2582e4003c1fdefc000c0e794c0042cd869800a01da40801f8200268001e,
  0x811a79000eb4802806b37c003209aa9e500001080826efff400b60294a0001208a992700007c804604ad90001a0d826c0010080214f03d5cc80180a6f44024c0801f9106ef7c80f008f51400320848899000490801e08013f9001b7c803c084774100022c80601d69b40042080a699000ad882b20bea5c010208034c90009d081cc08b440d000018800622af3400c80842c190000c48028830a0c002a08090fd000d9880080467480082120e6400323f9520004c22e1c80018082c915000108805c0803e6300a1e0802804b6900066080201d023c4c802608005510ae44880640800a970020d081ee081dbf30016cc80760baee800200800b230324c88030080042d0dfc1880280805bb10018788044080026500659080401cbdb00012080871d00039c808a0807d8f008e0880c6080083f98892c82180a74c4025c74c394022a08018fd03f310805a2c4a640028,
  0x8068c5000548801e080b76d000e448010080793f00024c80020802273000c58800408008dd0283808092094cdd100001481120800761016278819414b910037e1003dc038a08004450a8a00800c0801609105dd8801c08026dd0318908018080a597000180802401c03800201100f800540801a8700e810801e0992d4001c080014b00c1a4800868a7f4002266c5e8001808005cf0058f8803205818c009a0800985004a408024081c1750004c88006cddc1c001855956c000605067000120801db3000e7c8002bf4e98000a0801f0f008f64806e0800727016d38804612e15400360805bf3000ba080780823b0001ab6f644005e0800035043a4081b0105360033c44881804020800ed502c454809e08021b500ab08800a071ff4005c080c005000cec801c13cd640014088791700007480120800653153f88802206ab0c001e2b201800141423300036,
  0x800529032c608016080166902f5a480140800d870c548c807e39b57000121a812c0018083cb210002ec802401f6240096080138b00894880480800059080028703a0e901cc0800cb302d5a081344da02803d803d8980034080af8b000f60806c3d735800380800bb7002f68800408002c595ae1080660800425020424807408149e900312480e821221400125b63c8006608004cd104c6480260813e8b000370805e080091d025a04806819fd74007208013450036e0804e08010c90105f4800c051854002e0800f4f003a50800c095e98004a3ef76400dc086181f00005481dc0800eb1029644805a080002b0b8c4080d00cbe2001aa02d504009008036cd0021cc823a02a858019a080011b38e0c4801e0883339000068813031a7780012080824f0013748002019f40008808000470dd3d0800c0802a9d00ca08802c0809ac700b0c0802e0803b210094d48008080081507e3dc8004081ed3100036c8032,
  0x8112b7001728827220c9fc00220804efb0026d0804208026f503341480260801a210d1c60800601c5a4002205d7b001b879dae002f4080013300c068803a080774b0065dc808404bd74000608000f13e33708008080017f14f0608022b57d6c00120800107080014b01a56901b80efb28002a2952c4001e0689a800640808a1900633080120445d4006e2f19d0034008064490080d081b605d00c000e08010e700a59880043937e0000208000e50151948016035130002a080006b498e1c810808016090fb55c8014080024b84a4bc8072080399502a10081c0080011b3df680804e080015d080084101077d009c14750400da08779d50000588024b4b51000220800f0d000f548012080012524cc7880960800eed01db8c80020b1e3b9000008800c40f40000540561b800100687a800540802e0d0046b080020809e4005208196210000d88092080021d05ca8c800c09c84250000148066,
  0x8001d32892ec80be06cdf8005c0910f000ee0800907002514804224dcb001040325b80088080023b08007eb0065b900260792dc000a0efbf80054041970021233f31c001c3d3344000e3fb3c80042315fec00b40683e401380800a9305450c80120801b7f048058800c0802069000e80801019cce00024085c0802c61dd074010e7c9d30009ad422fc00960882993000030802a08003a1d4ddd4802a080abbb00028880260801357023b548406080006708000ad29a811003604ef24002c01da94000408b6ad9000024800c0807ba1000234804a0d71f8000a01a0dc0024642c54002c7f56bc002208066eb009720807a080143b002a8c8036080119b0029c08070080051501f0e0800208086170094dc802a08001a5034bb8801c08039af000e7080420824055000084805406546c0008ca169c003025f32400ae01d9a80160,
  0x80017b99a90080f60800e1d009cac8268084a74100012c81d608101ff003bd88030a20fc8008408002a1ca2dd080580800bcf227e808018080047f027d50802a096d5a900000c807401becc0028080040901d7cc80080800ed500554c80dc08147bf0002c4805608071c30015d0803a7e4a4c004e1dd6c000840814ac1000588802a081c1b30011348050ce5dbc000a081082f000450802c03e9a80004619290012c02f178024c0800577015ea0806608300bf000594800c08486cb00006c803c0802e930009e4802c080201d00073c80224966380008d7f2a8002a3c9634000607149800400821a630004f8807808018070141788020238198033a080103926523c81e00872c8900003c80681a16a40004028fd40032080268f0009e88084080623b00fd70809a08003f134758c80f8080986f00629c801c080028106d5248002080139304d4d08070079a7000260915c4019608008236ba6a880aa,
  0x802c9f001254802a02d5880036080096b006d5c803c098de400ea059040001201ea14000c06d014002608000ef258f288028306678004a0801609006afc800a02c7c00024082b7ad000bb8800e0c90b6d000004806008358070005b4801601b090000c0803feb0167e8801e5820fc004e0802db5093c008012055104006c09930c000610cb7800602a91f80084723ed001f20800829011d3c82d008002b30af10481929883c8036c08001b719e450800e9b2bf4001608059170026b8805a08004a9abfc3c8026a327d80024040660004806fc700022d1910c00380805f47029b1c8018549ba400280b56a4004a443f0800040813db30000c0800c02ecf800360f4bfc00663068d000200cc7f0006c080619d0056188012080374906cb0c803c02f0d4009c09ef44021c080fa6d002aac8126,
  0x8007570047dc805a08030cb0629888090080002b3d0458816e268fec003e08002f900a3c080306d3ae000240801777001088802213b4d40042080009773e87080063200dc00980802dd301240480420e527001c8cd3a8000b40802615000b38807e080984100c09483a20f70a8015c758f6000400828f43000060803c0d5d080006080130702364c80360bb110003008001d3080033d00fc31004a0b399c005402c00c000a01a700002a1149b4004e080ffa70005708014023378001608969f70000b480d40a32c40174080f293006334802e028f5000140286b800160803841054fe4806008222d300095480960800ffb004410852408005b304d8d881da107b1c0034080139d000f3c80143e05e400040800745169a1c801840a01c00540803d9d00654c80329c8bc000580802a55000a508018080009502a960801a0804a0f00067c8030087f2d10000bc8040,
  0xbe84800660800095080023901c4ad000c094ecc002c609c64001e08003c7014600802a0cc77c00300c5c7af0000048022059ef800261d9264002a080431f02ff98806c08bb5000907306d0006057553004440800af100eb58800c08000e9080011901cd51000408f1a8001408005ab007be080160800b0306af2c80140dcce400541e2e9c00d0dbeeec002a080aceb002c70824e0800c110e534c80a893b134004c2f4c9c000601ec600038085b61b00005080700e3c7000080800bb70f4600804073158000780b7030003608088a500d65c805408050930157ec802a095208003c06e5b0020417b308006e2c8b34001223c9a8001074098800062005bc002a0801a210c6f18806208002d73e9824803c0800fad086f9c80ea1f07f800580daa780038080a97f00a6e8800a08018df0afa04801e31b8b8001e,
  0x940e1c010808005a76342c483eedb7950000c079b78003808007e1d13548804c2610300032027fd400180800fd10dba0c80ca384bb8008608025cf000b2481a4060494022207b8900004075348003c081101d004ad0801a08052ff00d3048040080004f12cc548018080094f01d004804808000e308001cf03519d00260801dd7098470802e0800de500f75c80629a8eb0003a192f6c006e080619100320080222dcb4c029c141f8c00ac08038530006b480c81991fc002208046cf02b578803208039cd04d1dc806408ce44001e0800b5d003c90809c08001394f8f4880140800dfd00595080060801b9100b91480300802b3100b01480820803199007b6080f008175f90009c0825e34c7c4000808284ef0001348084081e2570001e48018080172316df5c805239901801380812e39003cd881861a760c036608001610aad90802a08003b908cebc80300a2838300000c800203ef980010,
  0x49347c001e0805f330028f8800c080022d0f7800801e2eebf4006e08000611c66788016a306440002080a3870029c880100828999000168831408018b9016e7080340804f09011e68817008182350010e8802e080963b00225c80540836bd10000848074089e9f500001c806008041ab01785480700d200c0006082f55b000210800e082603b00094480300800493014ec483180802e79000f748024080c7f900118c80720801387004e88802808000b308001392aa45900920805c75000274801002a0cc004208146510001e0808a083857b0000fc83927ee588013c08044ab007dd0804a642dac00280800a1f0499a4803c6eb9ec0006201f18001408008bf00b5a08018080080f00437080a60800d134fa6c480480801931092784804408035bf00355480040820fa50000fc805a080122b02f5b080200806a9100cfb08004080025f017028802a04392c000c08020c50375cc806633f99000601f7430001e084e64300003c805c79e2b40030,
  0x2d320000c08020771470b880420805cc004c03f86402f6080296900100080a645b37c0270080050b024ce481ce0801085000fa8800e0800c31342f14800608002dd05e67080600800035071e30800c049708001e08e66401020809fb300c238805e080d10300105c801e080011b10260080180801633008490803c080009508000c10ed01900b001dbb8006001d2b8012c02ba2001a208714d10000fc801e080a373001620803208023bf0023848010081c8df0007ec803008040b101e11481a40803c0d000e0480327de4b0024632b93400d0047a84002608048310054388058caa0e8002a01a1e4001808001011f6614803c18804c0006080002908001b70a122100ea0800649284334800608021d7003fc0802c088454b000038804608000e30476dc820c08000b308001b7026fcd001843b0440012080a18d00a4b080a20800b151ed42c80660800d2b0354a083e808035dd000db080c808047c3000e0080b8080044f24ef10801e,
  0x84abe500018480160800649b9b518801e08060f501e0b4801208021f5001ff88018080130d055c38800c2e24b0003008034bb0197108002080a349004bd4801c082560100006c801208000f11e93308048080581501bfc080020800329015364801c080019900a314806e08004bd00e7f8804629c4cc00324ef0f8003408078350007b0801e08086e90009b480325679b00004065328001808005cf09b0b88006080210d00168c801e080008321bfd08006b9a4440060149b8c002c0801bf701b46c801008001190528b48012911fe8003805f4c8022c0800053080010d26598102be03d50c00f808010f315af04804608004c150c6e8802a10adb4003e133bf801a20812d9d0002ac8168087449d00006c803808136bd000554802e409cf800260262fc002e63d6b0005c08000c10800119012d19001e080021d00b89c8064056d9c003c08011d138acfc80180ee5cc001a5f8138001c0816b3b0006608020,
  0x8004c104ab18803009fd2800066fe93c002a0e1c5800165bd94c00144100d400060801b830012f880820813915000f6c8020080041b016e2c805e08018850127f8802c0802b4b002aa08010080f865000300800602727c00141ae3fc009a080513500a968806207214c00600800dff1a896483b80a38cc008c080130700215c832403865c01c80800ef92e949c800c080033b01b4dc80100800b1111b65c8018239bbc007e0801337003210802c0801ba7129f68802a70138c001c080110b0014c480322256f800520552fc0006076098002a0800af302624480b60c95a8004c080001f9e7000800c08026f5002fe880740801f390fa30080700394e0003608934c004208686150000f0818e096b24048c08005cb00881c800a080081501f578804e0800bb704b6cc803c080009d02880c800c08c57400a208006ad0023888008023ff803c608054d1008014803c,
  0x20e0f400c608062270005a8800c037a5000460800013080003d0e946d00e60803f670060b8803c0800a8119a000803a08008275e166480480807af50004ec83028aa0e8051c0803a5b06f440800a0811b150002ac800e0898d4d0000d0801c302a78002c0802b2708f600803a0800fa346acf48006080004957d98080143e3498000c080d20d0001408004a53f78001a080bce10011bc803a08004096fd8f0803c0bd6a8003c02e1a0002a08000a72c4714804a33d778002236b61c00240801fbb003aa4800603dc20004a0800709021c34801c2188bc008c70d954003a4b9498004e0bec7400240a29e400080812ea5001f3c80062b023800340800059080006512eb21006c08002ab0b3e08811c01b970008208b765900002482760eb7a0047a080055d080a24810833ef4c006e378280002e08011c5189c6c801a08005ab186c50803611a16c00460805f4700e59880b0,
  0x8013bb1efef080220c6a2c007a08055fd014a98805e0800ef9021c0c80201abdb4000c121a540030042e1400460326b8002a0801f39004cd4803008022730007448030026d6c001808010030095f4800c08060bb0158f4804a0800043045bf880fc0802ccb0037f080700800b290d5bd0803c15388807383e72b8003208006fb0054c4818a04887000180800eb10013e080060a2e64001a08005b303872080280803307000690801408056b102de3880180824b81000298807c030900000c08045e301849880aa085444002808005510e202c803004bad40014080015d0187b4803c02275c003c080c59b00748480ca34087800207369e800480801181000dd8801c0801693001cb0802003ef50017a16a0ec00660811e4b002c5080420a7c2401020802479055bf8802e030d74006c080e6ab000a44801e08018a7007ab880140800be90415d080341d3a48001a,
  0x800251006240803802a9b0008408517df0002a8803c2d61d0008202010c00500ac18400522381e80098080746b005ee8804008159e30002b8803685ed44000208002d7d1f1f8807682ee1c00743328ac00a0a1268c00186b433c003c02742c0014411bb40060033a4c0072059720077e0355d4006808b46c006c080078b00595c802e5030a00006080086900813c801208004bd218bb0800c690e58005608337df00008c809a3b11f8017c0800e5d242a408036080259d021b8c807c0d1a5400081a9f8c003417c0ac003c01db5c0024080a309001b3c8006080024b00847880c808d052b00006880220805aef003114809c080a907000bc4800e066b30003669a574012a92a27000c0080eb09000b1081be080c347001b74862e08011a11e49988068080b6470001a8803c08004554a79b0801cd040e80074,
  0x8000b30779a0800208078d90003348004a8c00c00500a441c001e080112d008888806c08000e939f020800a0802ce1023454802a080bdef006b88801e0ec9c400e00826dc00e87e156c000e08018770029b0802e080003b04511480c80804393001324803a8921100018081d503000840809208052db004b3486360fbcb000fa76641c002c08061cd02483c809c18610c00340844a6700003c803208000c1043760804809f5c8b000010802e080605300509480240b291400960802773008880801a0800071136b7c80400802a650537548008080151f000b44800ace9d7800062aa554000e080043f224380800a31575c004802b20c0060080195102f2ec808c34ae04000c2132cc003403f114006c08030a903392480f801e53c002acade7802c80a54680038080094d0a3d1882b008000df080018506d3c901b2395fec002e0899a9900001880de7797b40066,
  0x1ac040032080049d004d38806058de18003ca67650001c189fd800de1cb264000608000e30771f08012626d840078080f47f000f54800250f8e800220249fc00560800e7d02feb880125a91e4014a0809635000f7081000803e1105f8b0800808001b70800277010e4100c6034c4c028c78753c0024080036d00ed3c80742426d401da09ffb8b000008800c080015100e7e0826a027d04006008011e70590d480100800d550c7bb4801e040fb0003e2c52c4003004699c007c02895c003c08007570059dc8006230898002a086556f0000cc804e08000b5032898800208084770034fc806a08004d5004ad0801a54593c004008001374c3fbc8054080f23b000cfc81140817573000894800e0f87100160080c433000b7083ec1355a8001e1dc18c002e080c3bf003540800e0c8d0401f6071a48003e08004d50a9904801c080015b065ff48012,
  0x8054f702935c802801c8b4003e02c4d00006a501cc001208002dd0909e08016c25e84001208251290010b08014198358000a089ef090000cc8090727a4c03a44e71d4012c0805f9900f47c804002a65400140801c3d000d9c80343f7f1400260809a6100108880040781500030080028d1f0d10800c231408002608026c30021d480340800175080028300d31500020825800028080089b06021080a4080116f0013288010080017f00a8a8801408e1c8b000020803c080002908000ad0cf9e900465913cc00620801867040e08804208002ab00f79c803c7d093c00cc080ba25005fcc83d001f65c0036081104d000e2880022f60b4002897bbdc00060862f5f0000788014031330001c080035b0049f88042080148d173d5480f608001750cad2884fa0d3e4c0010080b047005ab4802a1dfca00026a030fc003067099c0006021878000a0806ff5000e348054,
  0x8235130008e8806231d1140006149908008a08012b500300480280803a6304b26480780808ad10024b4802008033eb001fe480062c34b80012080092b756bcc800c199484003633bcf00072472d6c00408b19f4009c08006fd009fcc80560820947000418803c080008914fcb080180ed280017809f0f002221183d4029c118fc4002a0ce540001e046bf4004e04a608005408000431ca7408030037fa00016080303b03fd148020084f487000074801c08006b90bc1b4800631797000980800c3100230080700803dcf002ca080422512ec00ae52f7400038060f5000c00800059080006d03917100a0081d5810000f081b821a8e000041f2b58002c08002bd083740809c0804c730158c8811e080006d080009d781825006c08299830001448038080db3b000844802208000bf08001910aecc100060801979094ac4806808022e500325c80160800a6f0662888210083716500073882de,
  0x804eaf0049b48028081f9f90000fc810a080824500023080de1d7b0c00b40804577001664806a05d7f80018080187700145880441ce080000c893098001c16cfb00018080002b080006b6f000100420b41a4004410a5240046085bb4f0001f880200800f0b01bff8804646c7c400bc080037305091481ba0f00f00014ca6b380004080004f080008909798100ce0b458c001e04ecc80198080037784e5888514cd6050006e2a3e5c001805bb34001c080e6cb00038480142f7c2c00902ce7ec0028080085db89254801208018eb009810805c23d0280010082eaff000348802a08113bd00078c8038203aec000c2dce54001c08838c005a7301d0004831326000c0ce30a0000215e65c004c08261df000384803c0800373011bd4808c08014e3002e7c812a08002f9005e208270080139d04fa40807e352c7400d808048ef01a5ec8006,
  0x8000b308006d9023b7d000a080738101293080545721d8002408043f1007260859008035bf020ec0800605a24400700800ef9022e6c80120801d3f0008708062084150300004480040827275000a2c803c2e0e2400020800101080013900f32900820802fdb00932480140608e4004e080addb0007a080be0c5994007a0800233009df080b201e78c00fc0800d3f0313a4810a1c03400046080064d002d3c803c4da77400bc0b22ec00d8032fbc02b008000a301896c808c18091c001e0800cfb003460800c08035a1019ef88010080018d062ef8808a080fed70021cc803e081645d00020880700804adb00244880380bb538000a080038fa2d6d4800286cdb0003008009776f7f1080b8758220003834ba1000220811ef3001cec808aa8310802e8080285b04ca28800e0800dcd02ee1c815a080157f02d13881080800dd500613880b0022dc800f413ab2000e60818e4b000a54800c0803ea100d00c8054,
  0x804c93006c1880a408032b70065f0800a0800cb3056d54805c0802b4b0009ec8052080059900ea00807a080b9cb0005ec804624d98000564196b4009a08001e71fe660801a080048b18ac0482be0801a35005c5080d208db3c002e085cd6d000030802402b218015c0bce50026a9130d40012583f0800a408053ab0145d080244a1608003cceb37000340817e8b000528802616f87c008e045060007808000ad091410804808002dd0bdd2080020a28fc006033a39c005408000970389bc80ee08007514181288006050d9c035608147dd0006a0806626b3b4001ed8f6380090040888018617347c00840803ec90074548112080329f043ec080bc628c58002e0807a5900b54480f20d6da800040803b45006d80803010b2a0002a08007d3004d4c80240802c59000a14800208016cf008380800a31f7dc001a0ee0a8001e08011691397fc800c,
  0x83457f0004a88196062eec00a26297d801203328c803da0804d0f0008ec816891fc6401682713b4001008002f50800355005d85001e0808edb000d98802008005a70100588006083d04002a61cda800220345fc000683fa1800720c528c005475de6c002008008bf4e576481380b6bcc00120800ce51d0768803a147a2c002a2da050000c081088b003df8809e1f39ac003c03b27c011a0801445013f90800a43f1c4003203c068003a08013d9002db4802002ed6c0742080003b0800059be0501000c01dfe80042a475ac002a0928b0003c08004270aac58804e0800f2903d9bc801a031168001e0810873000b84800a08007270148c8801203f894000c08007c90050348008080ca37004a3c802408005bf090bd4800636fa18000612e83c0058080025f07b5948006cdbb70010a05d76400040283ec001e,
  0x801bc5029a5c800630dee80058080076d014148806e2e3b5c002e083808f00018080600800de5084fc0801e27e4b400420800a9f19d700803e19072c000c081097f0000ec8028088b84f00009c80860806e0300b0f0805408002590800509007df9001c0801a1108e3508048080040900912081b008001150408c0810a03c604002a080050b015d7883b21c4fdc009c08037a9006ce4829a080017b00a0c8800e0805507005bc481180817d4d001ddc801a08005cf24fba88052080137b00183c800208003f11706208012080118303e41c800c0800cfb00572c80060823a59000d488036081c669000d6c803a02b5d8005a08af6c031e02140800540800151033d20801403f5d80060063448003c0801231000dc08066081027100384480940800c2500b52c805008000d320d3d4802806eba4005a985b48000c0800fa703b730801a0553cc0168080038f1a1fd480040bdf6c001a0362300006553cfc004e,
  0x80157d001f1480ba08021d7002ce88006080048118a2cc82160846ceb00015080ec0800c910b19b8805a689e6c03180d0f2400d0080de3b0065f480e603fcc800ac06a41000663e23ec001e080142f00b7d880440d0060000603f8ec00340861d3f00003c800c0d12ec0002aaedf0000409b5080060080228506ca6880c802439800a808009ef11391883360806d7300055c803a0800dab00f498803c06c9f0032c74a958005a01a9d400224d6dc0003e1075fc0030080144d0056e4801e2acdb800161b2e5c00441beb24002e2e98a8000608005b3016c74806c1cf02c007a411a400058815c10001807c020008c19a2d80028091d37300001882d808003d101e398800a08004450044ac80326b3f50010e0800419004eac814a0bd92001600813f190007e081382f9c1000e0092fb0001e,
  0x800d0f001554802a080b3cb000930803e4b2834002e08000b308000f10318a9003e57b98c008808116fb003c248056080006598e8e0804c080081500a668800e052e4c004208740210000288174025fc002460800de70c1c0c807c080806501461c812e0dd0e001360800ed103a0d480868bb15801481089d8012e08c15c007e080c00000a0807b8b0080ac816208022db0012a88030080ab190009a8801e32a72c003808000df0201bc80061227b0001221530c00120800119080032b01e6b9400405b140001808000c1080013d0137110018187320003c0800f29375a68802a08007db00303c82660864f6f000178824aa963740030be400401981230cc002c080150b0211f48036080496900be60805408086f5000928818408000e30296d080020809509000d24806a08002830b299880205e1578003c08001c99028608036035ca400785d2f6c00543aaecc004859f4340058,
  0x800ae7005ac4855e0800b7b0289c0800a06be44000c02460c00b00800d550484548082080017b88fd10803c80572800660800edb01b0b48024073ac4005a1a57d0000e080284903892480a80808f150041b480d008003010d9d34802a0800257d81170805408030910025c880125b2c5400200801d7d02f494800a08017ff0a6e30803c0802c570033488012046fa4004408067030010548028118cbc00e60859101000190808e605b2c001e0802e7902a3a880080800067080024128331900b410fd60008e03518400d208000c5420660800c09a60b10000188032060f340058080065500c50480ba08189bf000a80805408052a500f228803008007d301dad8806e9426a400e809301b100000c82cc08009f56cabdc81fe08167ad000c988016080055727162c800e0b18b000726a15cc00280252e4002c080139300245c800a55b1b0003cc0847800200379180040080ddcb0001f8802a,
  0x8215ad001464812608292010005b880140800d8b02830082ec0800ffb000ee8814008006c52bc738804608003b90e3dcc80660800be90ade508044771e7800280555a800060825d2f000b94803e0c6bb000460800cc7007c7480541088c40030251a6c0006085f2cf000030805008017b90a7750803c0800d2d010c1880706f556800481446180030081190b001608805a080a1ed000564807808063d9008bec8036092688028449bc1000480800167080d4080cc08065c50117f8806a0802ecd0007bc80b4080049d0743c4803216a5a80028080ab73000168819a080092b03997c83ac0804c15001464800e08008f9003470800408a01e7000048801a08003b9005d648030440fb4002a08001330576e080782c3e3000286080a00018086e1610000308024048e88004409a93ef000020801e78638c000c112bc4000a20000072baaa88044267d10002808055fd034b6080305dffc00062,
  0x452b80026c25874003c0802e97015254800a10000170fbd30802c0be138001c080009d082140816808000671a397080e6080153d01447480462d9b28005055caf8006c395aa0007c0800359014e68801221db6c0026a528880024040c1000420807f870102ac807270c8c800be080099b2ecac48326772cc0001608011c507ea74801a10936000340885180018080049d1183388024080091d01770080020804e1d000ea4807009105c002c0808159000a9c834e08006b904cac88162057a3c000407b3b4003c02544c007a080884300bd708054c47ff800100800d21003438804a081ad3b000824800408389150004a48026080006d0295408022b28aec003c08001d300de3c8012080632f0064e0804e0800aa90a079480180812eed0022bc807e0f1428008008041f30163188052080074f02718c81a60800805002f9881380831aa50000f880d205728c0010,
  0x819dfc00fc0b2c6c004008005d51beeec81c208123730046e0802c116b480016164064005a091ec9900001880ba29adec000e082bc3d00015880280801ddb1ac3888086647f9c0052195168005a0b10e406c208005adb6d0a08046142f44002009a88c700001c803c05fddc00481e63340006d6a9c0004e08092710005d4801808025010008e48012080337f001450800c080543500035880300802969054cb880161ba2cc002a52d44800420800c07004344806208007512f4f50804c0806bdb00172880540800a85019a1080380c4060001208008f94e8fb48084080c1330001ac8042080163d001e50808e0820ce10000fc800c317fc4001e080107903eac080b406cb58005635203c00ac14568c002407002c00480800175304a1c805402aec400620801ec7105a70805a084e75b00010c841208000e3073998817c01bac00004083522b0000d88048,
  0x6de09c00e60802405000ef8805a13ab9c004c080071f01c7648026093e2ef0000108054197728060c082d787000190800a01a0f40134134654004204f030005808c4c000de0776ac0006080006d08000df1ccb19000e72d72c00580802db300072c80060800089080026b1162e1001a085d03100016c800a0800611080097700259900720abfab300000c800e080105100338880480860afd00003880040beec0001808045ef04917080424de9ec007401c9f4006c080022d015ae48010083ed7f00033c81be01bc50018008c290015404f54800540494a00026080a457001dec81602e8fe40078080080f00f48c83026d39a0007e0472c400040cda34005c0800fd102c714801822348c00160839d5b000348807a080a493002a0480120808675000230805808041b7003d8080de4b2f1c007208004d5015ba0801808059b301a2b08036080640901e4d48012080394d03a7a08002,
  0x8000b5321e208150080035509e980800a0800a3106a5cc803008000e3080052f026ff5001a087e511000038801208004430421ac800aa7aea000665def34001a08003b3031ba08004183018000e081776100023c80180824997000af4801e0229d0001608040f70007a480060801ae300e448804e0519fc001e0800c25005400801e080336b00fd2c80725926200042080074f002ba480060cc090001408016070015288012080c3cb0005bc800a0ccb10001e12bcdc001208008210397b080ae0800829003294806805525c01422a882001c4080018d00e638804601ea7405ee08001bb0744f080320810f0d00170c80be08020c50013b0809008046c9002d908014086f08004e7de864000675aa200004aca478005643046c0028c531b4002008007510053fc8084080ce1500011c800a08004e1020f40802408035d501573880aa12e48c00460df5d8002c0800b2900fac08016,
  0x82f1770000fc82187725dc006006401c012608215d10001a08004202a5800fc74d5a000380800b3fabc0708018080017f080028d062a410046080012554be148060081b64005a0800f291a61c080323ce90c00220870d80012080199703e5748024080ddcf00222c8050080152b00b34480600818c6b000cf480240213f4005e08067cd012438800808000fb0133e880d26516c4012a0800ce500834082348095c805768d2c940098080006105206480041ab8cc00060801c45014598801408013bb05c980805e08052810014f4801a0ee4f00030078530001e081e5b3000f44801c0c9b9400140269bc002a02e6c0004e0914c1700001480180804e79011464800407824c001a083f275000088806a080033d008a84801208006d306d44080060804c2d013d048026302648006c0802159000eb080460801ca3005f648054cbdd2c01d0533ddc031208005b3002a2883fc,
  0xbf484004a14df80006008001510151c08034090858005c08011a70039a080b208000a70759cc806e7eb9e0000c0a6f4801502634e8024608aa615000064846e080059562e0c08036049414001068e7c4005009776c001c080029304d2bc80fc03894c001408011d7003484800a080b0050003a8806e0806c19000214800a0800ad900fdc8800e080e423005b94806408004d5206634801a0801e4d10d3e0806a01a9dc003008001510ecf64803c7ef474002a0800a21021a20803008006bb002c40800c094728008401d16000420ceb5c000c04124400e00803dc10060ac800602dc5800480800b031fcca8801c222db000301410f0007e0810c6900090c805008d0a6500001c8004080048b0dbad4801808498f7000054805037e47c001c05df8400120270c0001e04485c01145785bc00922e2bd8036405d8d000ea,
  0x5dda801de0801e950308f4806809d00c002206d72800420802a55028b0c8026078a48001008b8b710000188018081cf9f0000a880267f2f74001804cef400240dd1bc006c082b14b00010c8172080045501012881be0800b89010a8c804c08024af00074480b4080004307fc7481f4213f040048188d4c0330080f74f00020c80061d2bb8001008016970009d8805a1f24bc00500808207000334800434ca04000ec39a7000662f2a24008208000b308000d30320a10012022944000e061520006408016e1017838806626d44400800805bb10006bc81900a5300100000c800c080025f34fbe480c2080046900425080a60800c5f11366484e8081698d00015480760800da30110b8804208742c00305ecaac006e0a233800340800dc7008a60800e1606f4001643000800985f2e28000c0ac250001283d03400280800b65001a1c8024,
  0x8007f7018480805a01bbdc000e1c1210000a0aacc400361b3570004232a324001e080025f081810800c4dc17800bc06d0a00040c0222000142135d800c60277cc00160831a1d00018080f6080233300197481042aff2c0390080078b0042a4830008005bf005ca48010080636701e5ac801a080026b00b8d88064080144d003930802a03de6c0020085f7c006a0699d800660760ec001e2432a000662613cc002c0800e4b467d4c808208002330dd9e8807e0801f0d0049ec8038080074b0374ec8016082dc7300006080141af668009c2969c0000a274d4c005a0801b9108e81880501005e8005e082815f00051c8056121370000a0834cc005a08018df172f38808692fe84012a080051b006c4881ec01c0b000b6080522700287c81ae08029470024788044186d6000d808008237c1950806405e6380068,
  0x80f6eb000b60802e08085a50002dc805408078fb001a34802a049ed8001e0a2fae900000c8012080016700de1880e608007454b7354805854e4e40090cf675c0030080320907428c811608000290f0a00865808006414d1ff0800e098d4c006604b118000c080160f007270801637416c007e08037a9000bb880080c3d8800dc27ac20005008059e9004840801050cbe000320537ac0118067dc400320804333001d18804202150c003a0800dd300f990809c080048b160338800e0372c4001098dd440036080059fd4ead0802c0808d0d0066e880160801bef08ed1c805608002c508004c1005d2100160800883001fbc80e6021ab8017808004eb00397880060800805caff5c8090080d0a3000bc483020adb29f000008805e0800bb90e7d14830e64ee50005808000494c920080260801c1900350c803c03d694000c18037400120800647009100800a0867db100003c802008001cd00fdc48016,
  0x6e37900024120a68004808004c700e268803e080c6910039ec80340e5e6c0044205c64007e08006b908006fd002a71000416a3e8003e7295740018110e9c00960816417001e10837c081bb2d000168834809b2f8002a02589c004801a64c002c0800d8b004334802e069ed000c2030ba400060891639000020802e8d965400125268600002095d94002a0803c89002d68804201d0cc003ccab79c0018061a54001e08003cb042da0800c080e66f001ef8803a0800f7f0359ac800841254400543046dc001e08004a318da20800a080040f00b6348008080037305716c80300802f090024f48256080139d0036f0815e08197403cc0801e2505170c803684209000040218280020060fb800645258a00012b9ec74007416976c000409debd700000c800e08199f900161080a20ae1fc00300801e71010b7c8096,
  0x85628b000104801c4bfe7c0140080da5d0005fc812c1504cc00240fc52c000a05874000902a01e00014080049d0118b8800a0805c0500042c802a0991b000a20806d6100327c804e08038a7010d108030081581d0001b08060085a871000030802411adc8000c08002ab007fb080140801bef005608806407cd4000780800b2332c1f08062080127302272c803a6185b8000cc25b0000360800679025d4c80060802e7f00886880020803f0d023ef48034080069d006b4c80060800ad9020fd0804a11cc1400f401d61c0078150da404940833fa100006481181ab0bc03860800685177d408024082e59d00036880040801ca5033510803e056aec006c03763400240802dc5003cac800408007e141511c803808003fb09b91480420815faf0000b880a00800c7317878880120800409074e7480482d732c001811886c0002080aa8100a55080360802d65004264801c080a94300cdbc810e,
  0x8011c50ab3bc800c080355103dbbc800c039a84001c0818c070000b482b4080044f9e687c80820deba0001a0807fc900023c80526c2898002a2233bc0020080280701eb5c801c08c6dc006e45aca000a808266f5000370801e95de2c0016080015d080097700ac9900422114f4009604b3180050d0dc1800a208097d900283c800a0800061375000804e08000e902cd9c807208014a10af0808066244f2c023408a89401ee086d35700007080dc14749800842dfb10001e0800ffb0daae4809208001e707751080460516e4006802a5b400a8048e5c000c080050b0031fc8012080074fba30088084d198a000d8080060d0b635082be0815f0b00011c802a238d600010039e40004e080006531df04802008018f500139c80166a1b08006e0849d930000a480100985d4005a0a5e5800ae0812889000864803008000b50223bc803c0800557c250ec8014,
  0x802185002c9c801608008f5824fa080263b900c000a0800397784ec08018085b8cb0000908030268fb000020804bbf001f348042080062307bae88040123ac80008080006d086578801c08002bd3e12a08098033190003a08003f53f9594800c8ba5bc00124e318000b40910c80120194ec8000e08001c108001eb008edd008a080045d010fb8802a3897ac0030080035f6b982480400800b51466e6c80080616f40042080107b02362080ca09355f900003c81d410ffd40348080011b145e6c80a2080086900537080bc080a207002308804c080032b1233c0801a0803703004cf48048080bed9004fac801c0800fd113a6dc8032080052942a9a0800c667888001220b64c00ae0805f110054e88012080939500b27c801c08002a14545fc802a080002f080f88802610acd4002a0800cf1002398804eac100c00484a576c013c080c07d0033fc82ae08000ad0c1b98805806bd4800ec08001cf090890801e,
  0x82b883000124804e2b7a28003a0800b2d03522c80a41cb8240048080010f02c7bc802e0810a750002d0808c0d1c6800fc0800a5700eaa081360803a1f05025c82d8080003d95888c805e080630d00e7a88036080c36500402c800e08093d7009940803a08000d3080020b070b0d001808110e3000894800e0816a590001008040080015b0edd8080140800065033788803c08023c506e4e0801008000ad084b4080320803c1f00202c808e08000a308000e53f714100540852b73000048819a08ded9d00007c80280800a670043ec801a081b22d0000a0801e084c5850003d4808a16b850008403f36800284006c800365521bc00380800089154ce48046047c7001c40653c80010022b18000608290110004d480360805da30002708002080017f2a5abc80286c4e5400120800409d8e4a8800201d68c000c08020690103fc803008188090008fc821c080c8d5000604848c0930ec0028d2fc54006e02804000821f88640038,
  0x8012af009640820808028db0039f0800606621c00061037b8004801c848000607986c003c08000c19105cc80360800853003fa880425a339c003e080021d17ef58802a0316f4002808016bd0816248170032a8c00fc663d3c03a80801f4b0007ac80240802e7f00064c802201c14000240a73b800420802531006324805a2e5cc0001e0f76d40002100005944c680806408066470005b880560803f4100276480d80ec42c010e227b40003a080def50006b4800209d69d100000881e40802bf3016500800e080219704ace4801008009f503dcbc802a08000e303f57081443d54f8016e08000970b393480c8080247d0007e4804e09bbaad0000208034ae4db801ce0800425080051500a7ad00140b1fdc000a021ba0006c081a305000528805c08014b71467d0800a082cecd00006c806e082504f000ee080e299b96402ae167f00006a0991ec003e177f70001e,
  0x95706f00002483500f3e440064104244001e13ba5000020828c4b00011c802a9cd9a8000a084708f000054801e0800043100004f0dab09006c08024c500cf90805c08026290f34788040080006d02e78880180808c270046988410a1757800e209cd50300000c803c080217d0bbdac802a0800f0b4a37d8805a0800a7502414480080870c9f00007c8006020d9800a8080011904fec8804e0805a5b0003ac800c0809fa30090948030024d9c00720862357000080807208006f715ead4821412f00c010808020ef000d8c801a28c670001c0619080054080243d01d310802a030c6c00247479e4004402b4140100588c6c01d608038c9009680842a02565c000e0823f1d0010f0802801c8c00044058568002a0a08ec003c08002230eecf4800a053298003808002bd6c3518803608cac99000074804e0801c1904586080420800c07017d64802e0816a51000600806e05fd740072,
  0x8000df940c4080a00807703000900815c4005a8002a0804d9500626482240800a31006df4810c0800067080007f2171f500f814a13c01f80800fa100130c80a808177d300015480040801541003a448042080024108002dd0125e9002c07538000240801c271beab8807608003fb06c2f48084b630dc006619f098001208002ab00c6fc803ed35d480088080050b00b178801a08000ef01792c80067df848001c03357000026dd9cc0054080107b003f04809c04d47c00186e84d40402303068000a01b864004e0800cf100ffa8801a1cc66c00b8080026908002b302f755002a080963b0002d0808a934044023c3f406c02c808008ef33519c80120cf990000e08053150002b48054144f7c00186c16cc001c08005270f5a3c803e0feea8000a08001d307ad24801208001af6d67d08048080077303666080441088a800a06a43e80026080246701a0bc805a081037f0001788022,
  0x8e1e3500003c80980819edf00019c820808013ff06276c8060080007108000c70d011d00b008c8d9b000044820404db34012008021c700085480060800b5704b638802e08010af0894cc80120eea280014055b10006608056390033f4807c080157d00c96c803233d828002e0807f8d01683c8020022dec002aaadde800420800bcb00a514803408020ff13053c812c19460400067114f800a2034d64002c76247c006c080ad53003e14800a080044502cbe0801a080295d00091c800a0802263000b2880841ca610012c08017a500c46884a4080015b69f1508192080ef7100012c80a40dff2400400800097080035b019b6d002c0807a6900395c802e0900d17000030800204ce8c0070062f7c0006084156d000120801408007e121efd88004051ff000ce952bd4002a08040a3000500801e3a2a640072080cb59007fa0803008004eb069b80806008002dd0064c08088080569b001c5080600828ae70002d08158,
  0x1dc588001c0800151080017503fff1000c080298300ab78801a08005b30362cc80b808000a30889bc80c602fc28001a14fb3c007c086244001a48ef7800be0800493011514821c0804cf303c6fc8006ca03080012080023b00ca8c8008026a34004e0800ae50045288010040ed8001a08000f10785b4805801d33400ec080166d1bac1c801208019ed0010e88024213410007c08002c50955f883120805cd102348480f60802027001c688038080094f004768804008003b9064f088050080227f00879880cc080016108004a30328010054099ad8011a0c76c401ea06777000121641b4003212951800b402a82000de0805d6700b29c803a131970004402d2f80048081df1d000128802808023bf06c528800c3f5190009008253670001b0802a723ef4003609d95001a432239800e40bebc0001a08006b9dd9a2c8036c6aee0008a1bf47c0190,
  0x80010f00dae08010080001f080008374040100140801e4d000988803c08021b303f020804e06e324002a103ab001d40803121000bf8847a08003d700430c809a0d8660002a756d2c002610fc0000163eddd4000208006a13e69b0800a080022302bbfc800c5cf69400ec081a34b000154802271398800060290f4001408004c7005a64803408001cd20a6cc802401ac4c002408063c100063c8018ad77d4002c080020b01638483ea0598000028080074f17aa50805a0a0dd6f00000c8008087644000a0800a612a37c8804808022210032b8804208002515529cc808a080010d016c5080e601e05c004608004cd019b48806e027e6c00640803bb70005348002080127d004e708016028be4000c0e9de4000e081423d00017080240800f4301355880428307ac00c008004456e70ec843e02a5c80016176394004408019a3005f9c806408001fd362274806608094e7003fc0802c,
  0xb073c005a0801273121b60800c08018f51613b880143558e0004623fa3c000208009a956de5080be034284000c08024a10013a4864a080e61100297882260ffcb40038047f2c001e08f1b2f000050804e082bac002e08000e506058880564a275c000a4a09e8003015a2a800061a337c000e181b70006a080026b00fcb48024cafddc000c0532a4009e080041900c080802a0800611005d4c803c02a02c001c9248ac002a0535f8001a08001f347b72c8018080254f001dd4806401e2ac001e0801a691ac7c08024080597b004608803e0272a4007803652403cc03ec0c022c08010c1009384814a08145030014e88066080068500648c801203da580066b9c45400a4069bb400a660e20800300800eb10024a8802c08001df05af808016510864008a080027701f140804e7169ac009e080078d046a188024,
  0x8128bf00102081bc1ccf38011c0803b81001f70802409ef49d000008800609b0d400a0025c8c0072d98648033608078e50004ec80c0b57d24006c19323c00080f961c000a08017f3001bf0804273485c00322ba7b8009602c134007e0887c0006c08002f9006c88807e069d6c003c0d4adc0012080c56f00643080700800d8b3a0830800e06772c008808055c900a5fc80140800b51063bd4804e076a80004e04a0ec0040080107300c2ac82ea0313d0013e02395c002e0807685000a98804e3432b40006080067f005070801a080e21900182c807202e8580054029ed00078286de0022208002e700cac48168080830b001c6c802e0807079010470803208103a30005a4804c0800097080010d084c25004809668eb000024803002691c000208002cf05440080d00801d230100e080260cb63c003401fa7c004e0dd010001e,
  0x800e5700193880320807159000934835408072e3011e2485b8066c5c00041101e40030080121d001c5c804a7e95c0003a0f357c00302721e400540fb97c000e0801d7b00ea08800a0807a9300024c800208003d744ef30801c089791b000018803c18d3e0005a0807c1b0033fc805408021af0052a480023a2200003a080aef500027c804209717c9000018803290b404006a0aef90001208017c900f204803209b7b800061b3efc002802d4bc005406fa5c001a08001670a23b080880801fe7009900804e231ccc0024337b6c005401d424000208023f3000850807e0801c8b02e504800409e3c4005408000ad08001073a9075001e096fd1b0000188020528a78001c08008411bedf0807208002a108002cf007a0500568f8a8000640d88e8009608012df002784800c08004192d2e2c809608001df080052700c919005a0858cc002a047ac0003c08001910431588174,
  0x803d43000b5c80d208087b30002f084b60804a23000fdc80a8080c38300119c809a055ce0017097004000220eb38c0012082b8490001f8805a0800eb1176ea4800608006c5071508803808062e90003288078081c84300092880280827fa900010880240808413000960800c08002f90a9c08802a08007550359048006bf69b80098080031308cb2880420801faf0e552c801830c97c00a8081d8730000dc80340800ae7006b7c80123861480156080011b080013308295d037a03a23802a602803c00d605d030003634e17400380308740030125b6c027c0803481014b64800c03ad5400160800bc31d2c6880149ac7b0002a0801723004b04802203043800500806db7000778802484f41000041947780090292d5800020802b4f009854801c6b4834000c0800e870015fc800626cf280018087f9b1000108801e080018d0421a4804e081aec10016e0803008003f10a97408084,
  0x80013705358c801a087b80f000100801015426000c8080602f001390801823102000660805689024cac801e01ee380016080079f00405c8006063660000e0d513c0030058e94003008002f508272480220800f4d0048c0804223474400024542c800ee0946a400506a454c00f60847df7000470813e0800de7003544844a08000290aab40805495bfd800be092c640042080004f08008a5032209006c080175d002dc0801a02995c005e0802a83009990800212befc0052830c280002286dcc001c0807dad011e1480607c72a400d808080a5005bec812c080161301a0c4800608004e105b8d88018080413b0011b880a408096fd002ea0819601ff440012080528100501080022d9ee40094080051722098c8048080008970acdc804a20078000480800ae50064f0804e32b36400400d443c003eb65fd800101c63f80044080065b03fa30807e,
  0x2dcf68004c01ea50002a706bfc00c8052fcc00840f2fd4004e01c0b8002406f8e00016d4f2ec020008199e5000d7c803005191400120673f00036094474000c08002650168948036050cc000480806e9f0005f08016676e540038084560100005c803c08004fd0086b480ac7be2ec0068047fec004e66f6b8006092f578004615f8dc0056080194900c320801008008230549c0802c25a308001c0800989721ad0802a08002b33de6e48072080c2bd0037388066080001d0c5184806208002830200c88006b1b824004e28bd4000669dcab4017a08df80011e0800aab045a44813208034630049e081fe06cc8401e00802fcf00897c81980800d8b1598dc808c0c3ecc70000048012313dc80034080035946431080245726b8006801fee80012080346d006be4801608018d7001998802008001f700bf38803a,
  0x11b024001ea6f070001e080dc270045ac807e0802ba501c7a8800c08001d30a3ac0807c2937780006080013904b4ec80fc08003b90044dc815e03962800ac8556f00042872cc4006e08092d7000230822608000c59a91c4834a08001b101d2f080120800e5900553c8034478a64000824384400b808002573429248044080116901658c811a080157f001d78801e080903700050c80300800827238424801238f4c80076272604003c0e2fec00180801c19047d8480240805afd00063c805a080384702ef988096080002905c96480d40805f27001f5480a2080009d031ac0800610055c00160810efb000ca880120d4c64000c1b1d7c000285d5d800821077cc00060804ac3001f98803e717244005e3800003504f00800e50dae4003408000710dd8ec82e808039401d43ea114001e15cd9800a8057198004e1d38ec00d87771d40032,
  0x80085d008da0807622170c0008083e76700035c803001f18400a2a8ee4000e80808d9b0010508006043d4c0032080c8dd0027808034080033b0055c88018080f18d000d0880320c6f3a5000004805e0980e800b608058a30249dc81b0080aabf00016c80fc254ddc03d20800493050ae0813608002e7023bec8152083be8d00055080041429380008080fda9000ea88012051cd4004008001390d26b48054035db40002080a427001928800c787270002e0802b7b0028a4803221b870007e0800ceb016b44800408003e500aa4c807e080047f057db0803c0808a85007ba880060803c1101e4ec8018320724003808242e90000dc82c805396400420800acf037a88801e080337306ac74801812225c00247a364c03c28b51a0016c080152b001098808608073df0004f480be1d6ac0002a09384bb00003c8026080094308c7e0800405869800c608005110e1b7c80080804fb7014dec8018,
  0x5f2ac0042d9eaf0000a1f13f401d6080031d005350806c080138b001f48827c080002f09ee0080f408019fd203d18805a16ef0c0032060d00001c08008db4cc638803c08000a7055f50801e0800d210a83cc800c01dd0c0080080082300f62c810850240c01f20804bdd007fb8810208195c00be049f9800960800f4d2541e480120800b931588c880681288b800ac025f50006e0800eb1001214810208004d50088d0801e08030cb0054448052201ab0006808d13cf0000808034080df2b0062e881023893f400e008008bd091b64801607405800140801e49000b00802808351170001b0804e080013d00d6a48002d6021000066793dc00460800d8b0dda18826a9e2344043e081fa470000a8805a080f13d00015c813e0800679039a38800c391aa0000ed39a0c0006080bc030001e8800602c36c001c0843cb700035480aa0800d8701aa20805a04f5d40006,
  0x8001cf08003fd018001005408009f707918880200805cbd001888801c0800f1700b1608074d5de680022b5ce240002742070001c089fbe3000018800c080006708000df132ea1001e0808f9f0033cc8014080051b5a30d4800a08015430318a8806c0325b0003c01c06800240801e0b04dd908072dc6884002008014a12371ac82b608095b1000540810202b65c00060801951006150800c233ef80032080b2fd0003348112080129700fe7081980802141073560844404c2a8000e0804c0700c8ec8034292944002c08f024003c081bc8500185c802441648c00a285ce6800240954b0001e081b57d00055c801e0800c41002398802808000970f0cd880383e34c8002e080553901a07c802c080266908ca448078167e7c00a818c0dc00b20800c3100db608002096c2c00e808000a7080020b1cccd502ca08079ff001668805cd62b8001420598ec0044080230b00503c800c7831640024,
  0x1c17fc000208000250d1920800a06624c00080800e5700745c80c40801f91006bdc801e0802e93001b7880306211080008080569b015ba8802a4b5fbc000c2bd564005808016ed04094481882f7e3c010210c978004c08008f900264081fa262ef403be080048173f6508096081245b00020481ac0926773000014801e08010b1026390801c080188507ac588068080327701ef888010024eb800140803ba5000f40804044bd4000300800fa10277e0803608007b50216fc80300cc03c002001a89400600807781000514804608002dd6c1b7881a6a1db740076038a90003c080aa4d002508800c08001c90270c080264ca7340018080279d00c7cc80120c89e00136228504015e08001cf078e0882d00b87c802826851840036080d5b500018880a00806d7b001488801a08a798f00004c80100800fbb00128480146fc3a4008a080004f080006706d349004008071210040c8800c,
  0x93064003a080013703fbb8801e08bf8030000248042080052708006a30053b9003806497801149eae3000701be370004e08005ab247aac80c2080632f000a70804c08003ad2502d8827e0800115032194831208037f1003bc880cc080214f016c0080180806a3d0002f0801608009d9037be4801e1e4188009e066be4001c3c945c00302eb6b40086080f8e700180881e60cdea4003602f83000300800a6f1249908046824b1400180802eeb01f53c802408005093a4cc4801208d7ec1000018800c3736b000480806367008e208050080026914c48080660800d8d05d6dc802208049550036f080721f5744011008009a33d15b4803608453b500010080100828bb9000060809c0803d79001608802a0215c40012080232f0033908066080b46700063c80c066660c03da11ca1002b0081b9110001b08056080994900efd4803c764e1c00d6080088301b900801821ab900038084d5cf00022080be,
  0x8004690765c08098178ab002ee08009351aa0ac83cc08003df009adc8006117790003c080017f080024b023579001e0c66ec001cd9a754004237ffe00036373c44002a5c68e0011c023c78015008008cb1159b8800c420b90003a080059909a524803672d1d0005a1d2c140006080016f33405080140800b470098a8801604b9b400488260740036052980005a31c4f4000c080049d3de384800e21d2c8003a0c5c340026029518000408b8f000120cabe4006e01f73002e208000493e275485042d4e2c004202e180000a02fc4c001e4f6f50004e080d4c500084c800c961b6c0020108cdc004208096a9000f9880dc080011b080013901530100060800989081e7c8006751098000c082abdb000b10804e42c1740018b92f74000e4c5fe800422700dc007c0802f4d0054fc8128,
  0x8071050012c8801208f5f51000034806a08000c504a820803e08e86150000148016080026b02a138806c080395b007260805a080028308007570086c5019a08017b9008db8803c0a99c0000c1ab2f80010080305b0a60f88180773a7801561da6fc0038080059500611c801815b9d4002e08006b91ac5208086d15d2c001201ce10006c0800611002788802893cb28004a747acc0028049404005a021bd000aa0800dc70019848024080081500350c81840800ce300a83c842808003fd006f1c800603d1f0002e06e6940014bbca8c0010080268f01818c800e080a099002fb08006080fc9b00062c806c6268cc000c038d74001213b9d0003408000a704a718803c0800251078a508116080872b000cac801608007cf17f1d880080800f4f002308801e0803d210014a4804608005c920bf80804242987c00ec1c5cdc0046080009708001a303c7f900180805b010014888018080d8730003d880fc,
  0x21356400141b3ee4000c0811ae5001004802801e99c0012502a1000320800ab501ae9c800a3d0488000e1936cc002a2c1fb8006408199550013e080743946a80016080154311de1c80f809fc17b0000148034c8ec5c00b00c7ab8d000004801863b53405ca01a4b0001002fa30005408007cd1a5bd88074080637f000aa080540d0e9800300aaa96100000882100806997003ef8801e0801c090357dc8052082d551000318804808002517ec2e8802c2730100018086e40005885b510006c080a6ab0015788078050688004a0835dc50001c48082021630002a0f56ac00300a40f40030080004706a73480e02f115400100243240018082a8c900006c804a09ace8008e037c44004e08135b30000c080480814c390000f0804e23172c000c313224007818566400900800fa1025074845c080510700783c800e,
  0x3d9b0001408859db0000b88028022908006c11f1c000f8080c6b9009fd0808208030cb010c1480840800e6b3a5f848110069cdc01f602fa78000e087212700014c80160801df9002fd0805a0800269c99a1480547b28ec0032061bd000c40959e80594173e80000214a06400229a7c58000801a40800a80805d55005c0880188bc3180018b7d6e8002203471c00080476e40064985404008042f4fc00040805da3004dac802050ee7c00b2080006d080010d028bf100e4080184300a93880d436f940001041a7e0000e2b111c000a06fed0003808038e1000880802e01a3ac006e07c88800ae031f0400400805ca700042c805601c1c0007c08629950001c8810a0802b4b006cf484a808000bf08003710428c502a208019db0011608094080a553009af88078300a0800240804b65001140800c0800e7d0080e88012,
  0x8592f0000638c5ec00660800233023f288200080a8c100107881c2303adc022229a29000280801085100c80801804e870003015e55000081b0ca0000a080790700114c80020256e800be02045400c608002a10174c0802a0805b1f002c4c800c081011100015c80200be417300000480c408000971e828c8008085bc5b00002c849e0801d410512c0806634de0c000a08036af010b608060c203a000c0468a200078019f50002a08b82f100009c801e075660000c08002950093188042080002f05c2ec800208259e7000100800a0ad2ec0008080159100260c81d408156a70003a4801604d9b8000c080dd5300057080260429dc00ee481128001a08040bd00f0c4801002466c00140801df50851ec80f4080e311000a448092080006708000e503ebc100340f04f8000c40a340001e08f6b1d000054801e08000710595988024080003d080009d319201008402dc4800b4,
  0x8001cf33c560804053e0e000382cfa70001e2990ec001609b7a80012080008b07734c802032d94400120515c0002408000b3080040701e129004e28a32400120b1788005a0800827060b6c80e80803b2d00d8248042080172700c2d0803e0811a130023b48030080097161648c803608010e700fb78801227ce8c004608000890a624880120acec8500000c8068079724002e0547f8006e08006230d9dcc8036321b2001f20abcac0216080132d1a8b108358080001f0e9ca0800c0296880006082776900033c805608004ff004af08018777e6000e80ebb90000e04eb5c0046dbc168008c4cd030000408018370153488014080025906c8208018080076d0028908034080052f01b0d88012051ad4002006a6cc000a080013751717081d0254e9000724eb0bc022e49d3b00036080069d014e6c80100813caf001af480d208001a308001c90519010048,
  0x27697400a007353c000e0827f350005e0806a0806593004ca4802a08075a700022880025119ac004c0241bc0020a4d334003a0800251063b28803c0294f0000c08019990ed078804203d92c011008158c5001004819e08032e90072f88012481e64003a08142c90001e0801e08082810003fc80c60442380236080037706b4ac80be0881abd00003080120817d7300011480063f03c00072080452b0018e48050080277f00ef6c817e2a18c001aacbeddc00c665dae0003608000df0148448020068aa400120802e930048b0801e08001cd00fc14802406614c004c01d2bc004a46e7a0003c0800ae700aad8807c0fb5b00312080010101c3d480182acef4000608018550b0550800202d85c00188ebf64003608003d1008e70802408013d501e03880180827e230006e88004080c0310008d0843e0801e1300285c80361309c8006e8440640006,
  0x80059f0385e88004080be090005108006042d14005a084ad6100033080027caac4001621e04000120802665001d4c800202f8e800460803a2b004464801408007550b6e9480e408000950800295087eed000c08017f500749c803a08001cd007cb080b405d22800200800e1d003b18804e02b73c0016d8c5a00006138e1c00420f2d9001020823a7100018c83f8401714026e080074b02814081e8565a3000c0080327b0023f0809413f0f8001e073194001a7426e8001213f9e40016080fe9b00076880680801ea10bdd28801617201400360803d3f0016e0802408005995737f8800e01e61400960b669000060b7a34000408022db018954801208029bf04fdb880020801b470009d480d60803ee70037f8816a0f85fc00b88e84440090080127119b02484105033fc00c011ca740246081ea6f000308802808001bb020118800c09a4d0001a,
  0x7d9b0000460800337211a4c80125496f0000c0800a99026b388008020ea800660802eb700922c800a38e488000854917800220801a9300123c8062083d7ff000050807c080f827000408800808008ef0630f8809c222230005208005a700cbac8014080030129c32c810208000fb080023311db210016080024101ba44803608cb44f00004881be09b9ec002801e5dc0036081993700009083ec319eb801e4241bf0013808004e100bac08024080cbb90066a880980800355007b6880461ae5cc0002021fb8001e584e9c000a08000610c45a8804a0902c6100001c804204a6b0001e0800805571eec801e08007ed040148810008112cf001248806c6de18000020804a4501c19c800408050e3016764802602d8780010046248001408006d907f66080400800a1f054720803e0bd9f510000048088080bd9d002814806283935003c623c3ec048608002e708003a900fad9001e9371ec0042,
  0x80035b06030080c20215bc0162b74028036c3546a0008e081a32d0023dc803cb1b8a400c808010e726e274803c08009ef00ba7c803a19f7100002100033b08fdf4801e0801c1908831080ae0800c83004f3c80a80805245027b9c80760801a030111488014365bf000040841d910000a8800608006b900594c805408010af46386c803805503c0052080040f0066008132485e8c00240af9a40086080034700bb8880220800fa100171c802408135890002c4800c080003d08002511f557d0018aa37cc0062080032b305b30802808033d30362a0841a0800407050d3c8200082061d00167c80880800503042f548014080179b000ba4800a080012502dd20801e080098905ef74803e08025f71033e880780804d2f00036880420446bc002a5bca2000c00800f433afae0801e06d8ec001e077738003c080103f050dd0801008017770345f08006097bc9d00000c80b008018df26611481b00806943008f2480dc9b4aa40026,
  0x7ada48011808085a9000a6881e808016e1000c3880e80803ad50589c8825e9e46840026080a6d50010d0801808005f303f560801c08b2171000078813e0802501016fec80021850d8001e090ac4001805c30c01082d0c2c00360c0c40006408002ab00eb98801e0800949048a14802608ddd2f000050801606a704002a020a90007e0800119080055d0215ad005408c8e0700009c80cc1bf75c0002061d50000c03555800d203901402e60800d550f079883aa0800515003074807608000b506de488050083ee970002f880be08008ad1c4454802c080142100772c803c27995c003c0807c1b003d848004080e72f00507c800601d37000360eaf540038096ba6900001c800a080033d0226808032080358d000c1480361402100070080116f0031b0807271478c00ce058bb00036c4c52c004008024c50132fc803e08003a1005938800c7501d000100801c2d0a35f080d8,
  0x8535c700020480120800265118bc080140800251006da88066813104001c08c0d4500006c80c60a4718002a09c8a4300000c801e0af3c8001208000ef0800185176a25001413110400284fa40c000c167454009e18251800400818b15000e2880cc1ab6b0010808a2fa9000060801208003c700774c80260823099000b5080400812839000cf0803015e910006c0fc9a8014a01ae7400a4082bb8b000afc818c081d64004c8dc03c003808144850008848070099480f00000c807835060401e070ac94012e06e3b00454080011b0a55e88014081b6710016008058080143b042630803208069c500026c80120800c890036e88010ab76f80054080006d08002e7072001000c080013d14ee4880680820ce1000e98807e4effd400220801625072e88802c422180005213fe0c002a080d1b10007c880387b264800480803c97059128800a0806a69000924802c0fe444005a,
  0x54c75c00484150740078080017508001c901173d009208001dfa99220802e080008b27bf4c801401d71c00100804b3b002364807202d1c801ca08026c300837482266d522800380816c37002188802808637e1000048800c0806c7d00582080029336bc000c080289f03ac7c81bca1387c00ac0802cb70005dc80f257b29000760803dc101eec4802c0800607188efc80222c95f8005c5a65900082080229f00099c81b20801319000cb8803a08079cd008c4c8042080a5d300219080961ba37400380cb46401006e94840020120bb400ca08000f1cf9b4081d075c0a0004c0fff4800bc204cd00102525a6c008408e7535000034801e0240e800a21c1f1400760954780024080047f05e2308024592908001215528c01340cf9f4058e7e0a6000de2ced5c00060802065000c588004081584100189080300800fad0ba5d08066,
  0x80314500069c802c04855c004e08286f10003e880460800241ba381c81680c96e401f208004ff021f7880140ce6f0001e09aa8c007208005c900e0f080760ccd4400fc59a66c0078038d54015002bbb400e69cf67002d0c9c59000ca30d2fc0014080204700314c800c080a1530097b4800c0800c5f0096948006085bcc3000028805e47a684001808009d9008ab48002253d48001ccb073000b0367d90027008001b12b1870814e0802fb300b40c8002080006108000e5105fb1003c08003a108004b10048c9000a48b244003c13107c001a046f78001e08010513d5b4480162df5d0000c20d3a800f8077908015a06c3fc00481f4334005002199400ee080009503826881c425792000fa59c8ec003c624c9c003e0883f8f00006880247545d00088a8ea60008c08d18800580803091004278808a,
  0x11bb3c0002082e6cf0002908004080120d007c68804a0800335005dc480300dfad4001e020558006cbe47a0009a0806ac9000d8c825e5f87d00060080416b0070b080060398dc00440800d2d01e3a480240800287011fa4801808051f70009a4800a0813ba90005d0808602369c008e80d37800440800025324fa08006080e6630060dc806608007511b4dd88096080ae9d008f5c804009255c002601abf002444a131800b0097f2802200823e8b000c48818801e058000a0478d400185363f400380800943006fd480cc08057e50033448036080153d03f86082e23967dc004eb6ee8000165e8c24004808031670032f48050081c4890009ac805204d280001e049104009c216bdc00360803853000ae080320805671015d6c80461b8610005a08763c003622b7b00024281c8800440800e3b059840802408db780046,
  0x36bf58000602658c004401f544001e080a0f3008d38800c0802da1008030806c08027e3053758801e080afcf000e8480e208007cf012be88020b0f4c800161b67440012080726701b7388020023cd8000c29ccb00022084de9700011480860806845004540808408649fd0000e8804c35142001ca08039dd0073f482ee0801ad5000890808827e6a0004e082663f0002c4801212336000021bfc1c000a4a99e800e405730002e808010a3004b9080d2080051b00582c80327f6628005808020e3010368802008017a50012b8802208285df0002c4805608022f702f7b8801208000f1080010d06ba05001e0801ca30014388078024e68004608011fb00858c8092256208011e0800751a18044823608001c10a8520801608058b50037d480200801039009b5c80040634a400145600b400642485440054080017b2e80b48044080048103df04804e080019100a8d08112080045500843c830c,
  0x3e943800e4598f4000be08012df01326c803208006cd03922081f008002c570d40084a0080bfd50002c08132021e8c008408e2aad000014802a083300002812bfd00084dad1c8000e03869c002a088928002242b40c006e37aba800042416b00002080098900490c8046591780003c080230303d6f88014080015b35296080ac1a965800120804c9303c03c803c4e7bcc00f808002330168ac800cd877140034081f3b100024c806c08015172affe48012ae3180001414997800160805a1100120c80c6082c1430004208078091812100003080f20da08402c80801f510063548032239528005808000df324fd8801e0803161002094803c0801bd1000bf480a806161400180800503166ecc829a0820f830000c080e6080017b01d5e481120800fe900a4708014080092f0310188024060e60002808000490470d080360806dcd0036b48074087a32f0000d48082,
  0x23dca000d636b5ec0092080217d00131080040801df90329e880ba08008cb00b07c83840800053080017516be9500261a5a80002a0805c6f000424803a13eaf8002c076ba000461a093400020225d000a80809a91000f80803408009e30b3b98800e080a93100387480661004f0007833acc0004e080007108001150ac3550036080562f0055e8801239065c000408116a50009fc8024081761d0028148044081c1cf0009ac800a517e18007403cd4000b875e19000f0080178d001f50836c6c88f804740878f110000308030080033700e4f0804401ec0800480466d8003a039864001408004e10050b4800c30269c000c432824004208103390001b88016080004908001c927318d00f80801da70c371c8036080003507df20800a0804fbb008814801208344a100073880027e1064000408018b9085a7c8042081fea90003d880501d1148000489ed70003c25a5c80038,
  0x20012400561b3cf8001c0800283a45500802a0800e171e819c80322980d800720785fc01d2081f5d9000b40802a08009fd015804809808020fb063d4c804603d410011421dab8003e0a9b4c010680b50000ce080025f01221480d60800313865578801475fd1000880801ead0a488080440284a800360865b1f00022c81fc080012504833c8026080094900b2d8801e079bdc01a81a844c009602c61000068f14bc00540da79c00441a4e9c00840800a5701234c841a6cc418001650d384000e0803139000b50805a080177700226480a008003a1126324801e02d4200006280194001e0800b93852c1880240801e71000ff08036d8cfe4000608002b302c358805008140570020a880a20800e2109fdf4801c080efdb005d8480504fc66c011208016db0016688230032518001008007eb60eb688030035298000e91a20c004e,
  0x823035000094800a0800b65079fc8802c08092a1006580802e0813d33000174801a14f2f0007850c2000010081556b000960802c0805675001bc88028080135d184698815c07f9800182080077300505485921bed4800b40877c87000150801e04f71c0042081a05f0011d0802c0800a3d0168b8801c6cb8e00014143bb8003c08004190545008010206220000e061084005808051490186b4800e025ad80018080013d05441880040807d750165c08020080056594af8080060b75d400487921e400c60527d8004808005990b1f6880a8673b0801720301ec0026080d4b1000c38800408000f1080010f01524100120800d1f03ea6c802a03a488000c081ba09001e9081b80551c001f01000e001a6081b181000a7c80c4080010f09b64c82a80801a2d0beb8c800a080224b061f68805c08157c100019080124cd3ec000408004434db434804e08000fb011b9880a808008f599a48880ba,
  0x93decd00001080300804b13000d708004080003b0800095446bf9001a08ea8a5000014801e08006470269f8801e3bc6e400a2036118001208002e73bf524803a0802e93002ac0800e08073ab0002fc80d2046d0002640801b5902d9b88058080954b00022880120802db5011c4c804e0800e8f00ac98801808011a1014ef8809c378ea00092080a51100023c807c085c44002c0383b400880809373000e1c84700c04adf000004807808016a900920c8022115e780048080076d18e86880020ef87c0012080092f08b5b08058080002f0f8e20801a01eff40076508140003808f63e3000010804c0826ca10002e8802608455bd000124801608000ef02a54080180860a85000210801802e020004e080001f080045d0b3f4d0068082399f0003dc82807b1fbc00264b0548002804f578006c080031314e380804a0882140010080061f4a4084801e25cfb00090abaad000b40800c770106388008095ff80006,
  0x80f8d1001e6081560e3814000e0806439009f28811e08002dd00e574803244b94800840800cfb005830800c0d06780018081c00300077880700800061080035f15358901d408008330ae960801808451000060803ba500e64c800e08182cf0000b8802a0810769001b3480ba319fc00012080051100522480ba0800f4740209880a608066f5005ba4800c363d4402f6080026b17fbd8803c0800137372da081800801079002a208010100005903ffc0803c0801d690b7e58806c08000530457b0806e86089c00f00835b2500028481260217b8005808008bf054a38805a08000a301fdc4803ea0f1f8002e08001190164c48020081c7d10007e4806c6b0cbc00cc3d99940172114318009208004631975dc80100a175400904a8644001a0869cd10002008088080812f000a50803c0611e800445dcfb0006423470800cc08062ad0023d084800810e1f000e70804208080d700981c8050160e0400de,
  0x804ffd0003a4806008003d1034d8c809a08002e3013e60801a0804cfd0010cc804e080051b01d05080f604652c025201c90000ca08018fd002634806608339f100006080141ef23800a69ce484001e084eeb1000330800c0805435019ed880020800f4d0b5244802a08012b907a78080780819b8f001bb0820208019b501b66c81860802dc7000a8081b8081f90d000fb080220210b4005a08025bd05da688014059a700030080433901fbd0801203029c004008026dd0012b480440801367008c3c816008004fd12d3d4800c0803cc702352c807e0800e590267f0802c050218001c142e00005004b4a000c40800e7102c68881fe0800d870586a480020805e4501ffb880182051c8008a0801025047ee4801e0800985633128803408016b509c9308012080931f002afc80261ecf8000461d02a4008608023f9000a58818409bb2000bc086897b00002881d80801dc500082881041645300058080001d080003d0e5b010030,
  0x2c35c01de0615a8002a34799400120800d8101eff0800270da940030080109d00788c806c085e14012606a7c80034080112d00312081a40298980050082dfd100006881000829d8b000258805008032cb041fc88016081132700027c801a0808f530005188016080d43b000384803e02fe30000a08028810006e48296ac7170006a081fac50003fc8104b0a3ec0054080107b0025348040080003b080007114493d01260800191a7628080c017af000032080146f184e64800608085ff008c5080042804b8001a08002f50322e4801c08029c300159c8048080509f01cd04801205d438014c131050000c027dd8001202579c003c080718300067c80120802a2501ab48802a09a0299000014816c080036d080050300e42500f839f7cc000a08007cf003768804408005d1c3794080a8086f7f9000070800a0802ba3013c5c8002934c480028081768023a08001b102699480b6080328d052f78802a,
  0x8231530001f480d008000e935fba481a40800a6fac78d4800c2ba28c000e0828800012139b64002405bb74000a1000029b67900820c085376700006881980481e800220800059051774803208011d130eef080540725680252a0c3c400700801b9d0012cc803208000c508001b10137810006080c49100015480520805c4700aa10803e08178ed00023c8040080033d3b80d48042080102b0033308038080035f55bd6080120800b65239d4c807e68dac00088087c3000482d97200060080028100f4208018214470002a1443240038dd34d400f427e79c01222818c0016605ebfc0114082a45500009c801a080008305e058804c3cca80003c080018508001a300ac090012c66624003c0800067080026902c96500aa09bfead0000088052838ac402ee08c5d4f000078800c0c34800014080033b010468804e080a3e1001964801808000ad0184f4806c1771c4004e08150fd0004d8802a,
  0x8000c508001510402fd005c08006170053248114080049d00422c80820837f33000078800c083670001e0802665017bd4802a2cf1c000240800aab742638802c08068ed0054e080d62bb9cc04460800139cbe6d880a8080311905421880ca01d85c00021451000036cfdd6c00363cbe880016020ebc004e02b4a0005a18849c002a080122b017e3880440814ad300013080160809f73000bac803c080033701413c800608006cd022920805c0e5898000a082641f0000e4833008001a3520af480b60836fef00057880540801615003e2080760416ac003e0779c800100f1608000e0842ccd000214807e01cfc000b20803d1f0062dc80d409e1c4016c08405400780568a4025e08077e1004fb0803e355c54000c0802b13053fe4803a080c9e30058c8808c0800751039b508088994c80000c0817c570026e880020804aed0213ec801e080da770030c8804808126a70001e8807e,
  0x8006ad004c0880bca59740003a2bd76c003c0806221002b8c80144f7b5400240be31c001202b6c0000a0800e7d0c2e148038771d54001e3a400000100800a1301a6a0801edabbcc003204a5c0000a08052ab003b9480061cfb6000720bde1c001408059bd00084480828ed2b000d20fc62403ce086c9830000b0800620f7d400100800095055e24800208001519ce1a0803a112e0c00442bb91c04ec0808f6900f0f48034089b48b00003c800e3ebfa8000408007097ff2c0803804f8b0002e3db60c0002100000b08000c18e3791004215263c009c350dc4001c08008f91aaa44807808017cb000c848002152a380046080009d04bdbc80720802c23020b38802a0800053080025f07af9500120803be30004208020080028d05df20804e0800061088b7480160e3328008642835c023e380f70012202af5c002e08139150015f08012,
  0x80f8ef00018c80060e8b48001e020bd400020847797000148805808001af02d168801e03fb4c0098080116f00c52481fc08411670001a4858403b74c00122ab9f8001601a9f400309c246c001821ba8400380802719005f3c80486609ec00de03e9c000122719b4004654f7b00012dd16840050080d1b10057bc81240382bc00609c66b400320320e0000a01cf44001e03873000608c511000561c21f4000c0530bc000c080258d03602c80220800859004b9080140802441001e388010080f413000738804a388b1c011a522a6000c0443da000e2080164500ba3c877c0818e5900050c804002b80c007208162c7001b0080480ec7f0001215e96400061f4f400014c9e728002e862a1c0014080061f0cd1ec8022061590001a080422300370c8024686924008e,
  0x4903400120475c0000a0801633000e04800cc15084004e3e9988000e0839f1f00037480480800a9f0059cc803a837ca8000c0800cb52a0fc08012027414000c080486d003d74803c053184003608001c908001cf0d6321000c08002510133f8803208007bb0acc4c806408001b701dfc480680856c8100004c80780800c07017af4803a08000252ff71880660377dc0018080692f0012b4800608008bd3c68a0806e0f853c00c40800c7308befc815ea3bb00055e080467f000e5c818c084a78900017c800a081259f0007f8800820936800047449000014b607f800d20800a9917bc648016081d20100013880060723e4001208027b301e108804808095e30089588032080220901156c800a08001fd20b4d080368aadc400540800251065484805a0803a790072a8802c0800a21cd637080520801091003c6c803808007c33226ac800a02a918003608076c300c2ac800e30a4000010080038b00d920810e,
  0x800655019e24801e08004d51bff308020080092502de5080280814db5000a80800c080b21f0001c8808a13d7cc0006080010d080016f0b8369000e08017d500695c805208008bf575c58806238a3bc00282024dc00d808008f50030b4801843fb6c0020080a1050006bc8028080011b0236c480b005c42c03a6080dbad00040880960574bc0012c11fb8023a15474c03ae04042800061ab044002c0822d400600809b8d00aec48016b98c980006137184000208000e3024d8880360800b9907e79c803002ce04001683fca0003808002653f2f50801208000b5025a14801802260400160800dd3003c30804e08002516d2624809e1dd058000c0815e4500010080606286c0000a080363701463480326f10b80006bc678c00ae0800a6f002860801802483004c60806c5901cfbc83aa08041bd022ed08168080c8d5000e808012080939700035c803a089b2310000d88002,
  0x4c004003608008693c248080ae01e9440042080dc9300022080e202529c015203b468007c080015106444082ee080c1330007ec8044080315d02c114801c0802d89003864800284e720002208d9e4002c080121d01d414802a0801c451150d0800c02f4e8005a080103912e81c803008011c50b24bc803c022a9c00400802e390016a481dc084f85b0002bc80820800b6f01095080300842a4b00033080c80286a0006033e02000f40975cab00001880d40801f0113b9b0805808001d310c62080ae080dcbd002b8c802a0806f0d01a1f080180800641005d00805c08009f517b268804e08711bb0000c4801e08001eb00f6d08034080843b0054d8802c1cd0b0005a083222d00007480780800dfd005e6481bc08006a1054c1c803401d93405a2047908004608005c9003114805a0800c6d04cd58805608a5c7900001c8066af4650003a08331510002dc807a07c8080018033998004001c4b80066,
  0x591e4003c08000f117ba94800601d988003606f9e4007e0800971003360807e14556c00180803ebd0238a4800e08000ef08002090d07490006183e240040088314010e2a2bb0002608000d30203b4803a03eb500020083929b000050800a0800c0b367be4803209ec78001208003971de15c800408001d3542f3480fc08001c90185f4806802a554013c08032c90009e4833c06cdbc009ea5999800160400a400260800269033220802a028b8c004201be98006408032a7000480804a0803eff0047b4813808019cf003364822c05355c00b408011390025bc808a045f180020cc7388000c1934b00034080087108e578800e084511f00004c802a0bc098001808010f100111880244fd800001e08005a70046dc80360800bb903e078805e0801b0507767c8020085dc0100008c816008be78300006c81e62e9fb000481f11c00030475320007a,
  0x988947000024803e030ff8002894c3680038844a180096080bf9300530c801c01a46c000c0803235002a6c802a0299880006729bdc00f22974a800de08026ad00462481780805989001f8c807a080183b0c1d68801669df74004222ff080038080004f08002e708f019001c24f390004808024dd00af80806e08118a90009ac80b21e42c0003c936f1800200821ab500065880540284e00028080236307f950839c08025970109f8815c080771d000960801808005db0aad30800e0803b8105bd0c80429090b000420820039000244804e08003015405308016081a7af0001a480c234bd0000ba998cfc00583d6644000e79d540002e080276b004e9c804a08009770063508028103c80004801f6b0001804f44000500aa9e000960801a7b0f179c804601d59800c20802659008b3c85ac024d84011e088101d0000f08098ca4060000a,
  0x803a1300081c803008000ef080033d04167d00540828fed0001d48170080bbb1003d3c80a825c9fc00341690ec000208002330079a0801008040f90003c080480805675004950801a040274003408061c70007bc801208044f9002130809c02cd18013e6d281c0102079f6803ae64cc44007a0801ec1004cd88028259ff800ce370fb4001c039c540036080078d3324788020aa2088007809e0a6d000008802208069c10081b4802005828c00840809c65000bd4803004c48c006c08049d301cd3c8448748f14002c202edc000c06f964004608013d9007a58806e0a1050b0000148012b0a0c8000a0807dcb00087c8002627640007c0c7278001205c064002a081e7790001b080060d497c0020080150527056c81c8081505f001bdc801608001bb00f16880726ea09c001a0801a6b007d50803a03a7c4005008003050c887c82e008050b700450c806c,
  0x231ec00d20811bdf001c9081b4080024b099f18810a080ad5d0002cc80c60805d3d00597881d438bee0001c098cb800187effa80002521e0c000a01db2001b872ad5000280808a49000720800e417214008e080028301bdc880a4083097900086081180205b0013e080a907005e8c80d2080063d15c6f0801a0800f430572848018086de3700004c8058080156b033c0c802603ad30000a080df550012cc84520269d8008a08011150074b480120801c1300bcc080b2080317f000f6c8020237cec0034c435b40038099cccf00001c80180800581005174804e01b4b8005a080a3510099d4801234baa0002232c91c00264dcbf000284185c0003c031308000e080550d00248c809c080051b002c2481b00800c61030e8c8030746044001808cec7d000044804c080011901971c801e08004192246108050080032900997080a808008c3333f4080220802635016df4803c,
  0x80652101b524807c0905f4000c55e7ec000608006790022b080360805ebb00c80480920802ac50146e0826406f358001c0800ec30a2c60806208182ed001e0480400800821134a9c80140bfc10f000004800c6193ac002408000c7272cfc80701253ac00060609a8000c0803ae10110d0800c080018d00cd68805052fb68001c147120009e823d8c003406212400120828c4b0000a8800c08000c508000fb06324100140800a8ba8617880522aa5cc02720801993064bb08132083db6b0000bc806a08001992bba38814c080040f03c440810008068090014408038080f60b003050803604613c009a0805c7701d0d0826c0801777000b4880940802911039030804a42a4240036080ec29000c1080040803d210030d8801235703c000e0bb9a8003008002a106879880160803c0d00054c8086080038f01cdb0800608003a100410c8022080009708004b1071581005609daa4001062e65c00180800a6f0811ec8008,
  0x2514c00380800c5b61d4748016020598000858572800547507300148080bb5b00066080d801d0700450198f9000200801475000c1082bc08a41d100001880380800133024b088004038be0003228ae8400247ec19c001215cdf000344d005800200800a9f004a48805808004630638588008862a98000a08011c50eb4348020087b96500008c802208018c100d410800808002f9011d4080760800397007404806808008ad00523c80040817aeb00057c80384f0dec008819af64003079104c000c08018eb000bf48026080006504b6c880104863d80108588b2800b408000bf0b7d20805c080009502e0b8801676de44003ebef6c0008a10ae7c00120809751001ec8808420060000e20800e2f01ae2c800208058ff000d4880400a4fe8000608010c122bf3c80200800ae50f439c802443e9ec01da08003471e6070828808511310000a0826a,
  0x80282100296481b6373f20020a5f36340350080038f152c14808a01eba8002a08056f3005adc800408001019d370480960802417008cd080300800287005df080240801db7001bd8801a6b2f94006c0b07a400120865d8000a080002f051dec800e02d238003c08003a9083750803c95e5c800100800655003228809e045bd4007c07325400da026cf0002202406c0006080006102b200805c0cde080042080147102905c803c080b4dd00397c800a57ecb80090089a747000048804e0808da70008ac818e0bdb20010808018d9001850808808553970000c080b0080380500052081f0080004f08000e3b7b10100f20800029125c44816e029440008808016ed1a8590801814df00007204ad2400da271bb800708fc6880032616ff4001c08004a302d03c806e080060d4c0e508004080172300730880a808000a3022ab880ce03b00c0048d5091c0004,
  0x5e678800d413d5300082080127d2ed4fc803208018df0861c88016080008908000f101c38d003808514df0001b480fc1ad70400780849ef500008c81ae06bc880018080a9d90046088012080a5c500053480567b357800de3f05d4003c0803b9b00445c80341dfea400260d1060001ca73f8800360bd924004e054f60004808095050028b0803c084b371000228838008001af0a9b38814e0969540140080023b02642c801008006d90040bc8018617f1c000c08061790131c4801401d96c001e08006f7007910801008142250033908026062414003c0857c190000948040080133702799c80f20804f19001a48805a0391e40190080052720e62c8006946128000208007db005fbc802e0803b7b0035b88024080016708001f70889e1003817cb90000a04f07400360b4330003008035e7002a90805a080014b06ad1c80620519c800540ac4f00094429318001e,
  0x8000d377d10c802208001337a12408008052c90003c08000bf0553b8800c0809221003aa0805e2cb194004203f1e00162080b791000a4484140801633001f5c8024317454005608004e10cb38080300839200016080425500039c801e08b7707000018806e085ef7f0000c4807c23aa2c000208010f100e7e0803c08173ff000208803408000e502220080620809271000c94802808020470122dc803608000fb340980807401d0d8004808001c90800373013709001e0800577473d04800a0803e7704c69880441b7ab000128980cc00420802ccf090e78806a08018d900981c805c08011c5057af48156201d30012c0800167080044500a7d9037e08000c702257c83ba35feb80082080035500768c801a1ebff0002a08027ef08785c80225ec66800180c7bd80060081b9c10000a88014087c5cd0000208004080028700805880480803c17066198803c080035b023550804808006cd009000800657cfb4001857e7b40006,
  0x8002e3008768800a08012470c73748042081bff700024080140abc29d000008805a02a80c00a608050a101c0c881267036d4021801f3fc006a08005f3b581c880207ea9a8010c0813d0b0002d0807803e580000c0800c41002658801a5a074c008e8748a8000208003470c0af480063ba5f8000c05249000940edac80048080cd93006c48800e094173f00001c80367564900070026d90003c084170b0000788026080b053003dc480e80802669008fac805a0335b80302,
]

theorem S0 : RSFrame.seg 52999675000000 52999675997552 0x411441000110541514451154550411455551554555554514551441515455014554514514515414511404511445555505515154455514551554551555555511455155551454454551555455515511545555555515554455514455154551555411555555551455554454455451554515555411555555554455155551555415455555541555455455155451545551451114455414514455554555454555555145515555555555455554555554555554515555555555555550555555555515555555515555554555555554555555455555555555515455555551555555551555555555515515555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999674991808 0x0 D0 7574 = true := by decide +kernel

theorem F : RSFrame.finOK 52999675000000 52999676000000 52999675997552 0x411441000110541514451154550411455551554555554514551441515455014554514514515414511404511445555505515154455514551554551555555511455155551454454551555455515511545555555515554455514455154551555411555555551455554454455451554515555411555555554455155551555415455555541555455455155451545551451114455414514455554555454555555145515555555555455554555554555554515555555555555550555555555515555555515555554555555554555555455555555555515455555551555555551555555555515515555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999675 * 1000000 ≤ n → n < 52999676 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999675000000 52999674991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999675 <= b) (hhi : b < 52999676) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999675 52999676 RSData.cov b hb hlo hhi
