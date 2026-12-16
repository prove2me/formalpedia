-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999669
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:13.797611+00:00
-- url     : https://prove2.me/submissions/6a451594-c8c7-43c4-af28-0cab8122d23d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999669. Every even n in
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
  0x800b8d010f7c801c0244ec005c8e5ddc002a12de10002e080e83d0000fc8006096fe47000018803038ce9800620801d7d00e68c800c080cc230003a48010080471700f2dc8002080275f0261388004080549d009f0080500801c3d00356080460806c9700024c808a0d22400008082d4af0005f0808408028750064a8801c08002cf82b81081f8080142f16cf8080cc5b75c8039c5c7a5002641a63b8004201b8dc00080800e95002f54803cb21b6c000408003fb9bf73c805608036b9004288800c226910000a0c3294009e0326c000060281d4005a066400003091a3e000161f3dc400080c8b801000004806a05fe50000e04e4ac000c0808ef700088c804e080021d018a40808a449c2401301514ac0062d59fb8009c4ab1f00028080038b323400803608366d300006c803c08151630001ec800c983a6c0014080103d00ce449632,
  0x800065030ae0809681fe1c063203fd10002208001fd098f34807e0b2ef000840822fb700070880cc045630006c0801e070058688020484598000604eafc003601cee0000617d0a400180801675000d1c80180805707010c54800427983400081c017400fc030ba40012290cc000220aba4400081145b4000a0bb0c800d40270d000460800b51077904825e8d3a38037408000536e800080dc08243bb000498808c9de430010c080eac70006a8804401a1d0001269928c001e0991309000010804608006b90fc0cc800e065398004c025230004a080321d02de0c801c08049e703b6dc800208fd25300002080240b53a80010077ce80038080c301006a1880b22a0ffc009026baf400e4080066534b714807a080015b030e7881602bedf803e6082315300034c8132112238026e080010d349fa48014,
  0x20d488000c08005e700a520803a07056c0030148c5c00420817063000b2880500860c8004e08e385d00004c800608008cb02b540817e081bb9f00189c801808005810285cc804208002b3386490805010577000341267f800c8080026b00e248801c08022bd0038408050d6aba00048164cf000063f4b0400cc2d733406822416080068089b92d0000888070474b8800260800c2f001454800a948cd800120b430c000e082cd19000ad8801008120b3000438803e1ccb9400a00b328c00200adbac004c03fd2c00f2d41b80002a2b70d400100800d1f48f7ec805a288048005c080001308003f1131561404cb05638000e0209bc0016081889f0000c080060e6604006209be90001e04f8ac00223e88f000301425300032b453840048025c0c006008004ff006c7c808eb2df4001b0,
  0x70700003008024050068e0806c176998003454972004a40452b802c4094c659000030807a0800d8b014e2480121326c8000c080025903c0a0801887d01000c4082d16f000168804e080109d0033b4805c08002d70fad848022704d3000541317d800860801951000d048064080006d08003cb02112d001e080850d00a7b8803208050a1005c848012345850002808000252d5280805008001150154a080540802ea3077e88804e0801d7b00728c800c5eccf40012080095f020020804e07579c006672ea8800ca03bd3c001e65fd18037e0e03dc0096081b66d000300803c0800511be4d48804ad7b78c001c08684e90001a480800806a91002dec8052082ee85000348807a5930a4002a0a6a1f70000108018347d2000360812deb00088c804e02b0e800a0080193105bd88806e08000c1247ffc801609ad10027c07cab802940803d210012308032707e7c002a,
  0x240b7c002a08004a98c8200803c3ec538000c080002b08000ad0a5f3100660b9ebc000608004d5080069d0062e9002a0800a1f00359480121e9ba0003e01c33c03b4080232900242c810e08059890003208004143ec8001808011633f4bd8800e03d69c004c080022d02e3a4802a0801ad70cb8e0800201f4d40034028d7c00a8080075105bd7c8026080771b000c58801815b9c8002e08000970645b480cc08022390069fc80684015ac000a08000670522908038263de0006485a56803123f5e44004438c044001e091cd5f00001080d2091c24019c19ac94008a09ec40005a0804f67018c24803c0c1fa400960809f370025c880868867e4003456748c00060800aab0080e8804808001fd08002dd0147790138080062b00e98880082948d8008a05b0cc000408005f3362cdc8072080080f0040c8807408003d70800463008d11003c0800151252e68803008139bd0006f8800c,
  0x805d65000360803203ecd4001208175eb001448806c0801acf0071c08082362a5400320803055094a48800c03ea4000108c84a00006080378d0004d480261554380066b27b6c00c6080556f016a50806008022a30c2f90800a19a61c01c408484a300026c809a08006bb06e2e0815e9feb54024a0800bb7080250801211061c000e24311000245c0c6800de02c68c002a08001070557c8807808154ab001318825e048d2400040841db50000fc80ba253e300024083be15000138803808023f905b108801e080037720e43c808e080adf30006c0802401a9880018052c980066080002f1c83b48006080358d01e870800c05974801160800dc90a2454809a249a6800ec0d6f6001b613387400720800ab50024b0803aa75b8400a40800bf505cb3c8028080427302f0f480b008001c90b237c80dc08096e5003c3c80181e8e14004e4a86e00006,
  0xc2ad8005a080e70500021c80260803be101224880d80800a7502ab088006081052f004b64805a080446f0447c8800c080bb6d00aa6080a23f391c00180858b6100004c800a0801445302778801809d464900001880120547a400082b9dd400063d8778007881f78801540543f0002c081b2710000988042080015d0102ec803604a9c8001e08006b900c89c81c602d300021e080008b1b6a7c802202268000145257b8002a08072d70014b4803c069794001c0800c070032c4800e0802c810005188024155e7000349d4ce8008c05fc30003cb669080022080076d012c9c802416040400a4844574002ebac13804ec033bd000ea08002a100ed9c80240803e5700083482a002c27400de080007f03d39880aa088209900016c8004098559f00000c805076733c00600800449ca71d4800401e26400b44dcc340002080673f000cf88004,
  0x801327031dac804a300c380036c7868c000a08c6193000018804eb7d02c000808100e10002848070d349c4002c0aabb401b408018df0320dc80300802e0708d11480020805e210004888016746694007a0803379060c2880c4080a53b0045608078143bb0015609846a500000c805608050d5015548801079936800ec02f260007c0803f5f013bd880b4103e00006e08006ad0163f48244080ee810003548026029a50012c0800407113978810e12162400580803121017afc80180800edb011b8c801408053b90077cc802408769c300006480781306dc005a39c808005a905344002a087b997000020803c0800b238d28a880420800f4f0237ec800c0c7eac005208210970005b88078aa134800a82c9868007a080243d00376c804e08004bd00ee48800a0800265b69c34805a08008590087f081380241e003180328b00012080795700101480de08006fd00441082f4,
  0x8278bf00045c801e0804efb000720802408104bd000468802c080c46f00188080122667f4002a5e5238001e02d1ac006c01b2240198083342100077c80c00800b7b00178480120894da5000020800a081d50f0000fc800e0d85f000600806f8f0016f0802e08112a5002ab480360805b49001308803808c10550000388022080721100068481c408002e7011044805a310ad805501efd9800020922ed5000034801608015670276a8801e0519e40044080ea7d000214802a01e53000120a0e2c000a0caa88003c084fc7b000060800c0800a3d1af988807e09423c00e408019790d7b7480061f357800d2cc84e4003c08009430018e48050080417700ca4c803a09e47800d8080cd0900058880a208001df00819c8062080078d217f70802e0801b41157ca4800e08011e703ecc8801007d2980026d9304c003c42937c003c08074b7000844804e0802acd0168a084c808018f50067308082,
  0xcc5e8c010208718c100013880120800755008e4480661733b8000c080a55b00060082940e79d8020408000df014370800c30b838002a1f25940008081d27b0012a4800c79ce74001e6f3400006c0801607006bd8803c08000a71a8c1080a014757000a20803055022a7c8104d082cc0252080a6b50006808132d06d0c0024080392900184c80708449a40026093098b000028805808005db031398802a049c8c001208000ad0800373035281000208247a300026c801228026800222fa324006e0811abf0009088096080ddbf0003a481d40804121000cbc801c08000170a2b64803c08000ef132e1c802a312ea0002608010c109abd4800c8ade6400ae0800eb10fdd2080400800fa720f160820a08000c103fe1c81da08000e3080019925ca2903380348f800220800ed110e17480620312e0000401dc88003631f41c000659e0e00008083132d00011080060807f4b0001e480f4,
  0x81a6b3000f8c808e08131b3000228804408000f1031a6084320d01b40324080016f104444800c080062f0038cc800a081bab1000348802a54039c001ec2c028006008000ef0800133089ef9003608020650014f4804e0817ae5001b30800c08012c1129438800808004cf00c6e88004595c800060080002f08004c10bff41005a08000f103b484803e081fd0001010000430cb5b0807e060bc4001a0418c0000408002831f81688060478218000e080119b01f81c809c032924001825b1840030080178d0055fc809c08119ed000f2c8004115a040096080020b1c0b78801408353bf0004008010170a60002a5dd4640054080fa130002f48042080e7d7002b20807808161b30000f0801e08008c3006b9480a822e234000e0a83fc900000880ca19ca04009c08006cd09494480540802e0d00a9a4800e0551480010aac088001808000b508001cf0214990020084e1af0000c8802805a07800aa08016d30044d4807c,
  0x62a00c0014081047b0007e4803a0810a7500327080780800ac11a5f80809ca27c08001206a8840138080e24300015c800e0801a510425d880240800565037990804208000a712e51c803044bf84002e080015100b490801208197e10000fc801a2e163800060803e0500ef8c80540889bc300002c8046c72b2801400831e0b0001a883d8237ec8012a03fa5c003e117188000a0800b6f02abc4800c083410f000144800808106430020548010080ce9900086480ae0829ad700024080de080a6f100c2048026080416b01314880760803085016b84803208001f3008c78804e080346301b794802e050490001e0800199079c7480080bc6b400420800923002560800a08129470021548092080c6eb0010a88136bc4d2c001e0e43c00080080006d080009d0e1ac1000626fe4c0010080103f427d4c8024080090500ffb4803e08002231adc5082680801a2f00d800801e08004cf0075cc8006080597b015eb8801208001e73d1c648008,
  0x5cb6dc00be08051f7024d988024942b40000e080068301353480ba7adb90000a0800a97002c4c8054080e8e10064bc804213ecf0001808001912a80408006085a6fb0000b4803008088f3006474801408001a5365e648150084e6c01f208b1f7300008880a20886b0d000034800408008ef032f94800c08109f70004ec80845dd9bc003c37fbe400a208b980000e08013c3000bbc819208013af073640820a0803d6f0025c480f61687c00006a4bc9c00244aa434003a0a28b8007208015c5003ec480ba3499e000360800e71012aa48024080028d00fc0c800608001b10298e0801e08017ff246c0c82d01cb87c00381a4d0c003a080125f0017a080380c5810003a0800cb50022a4801a0264b8002808000fb08003cb05c17900b60834871000104803a0818f59000738800608002dd1876a480387eabbc000a080119b026778800caa18d001dc0818daf000508800c08003731b0b2081ea,
  0x5ef41000781b78c0003208179f5000c74832e08000672124008114080827b002a4880c08ab08800200800b5100cc28802408041cb0004f0804c020118005008000d304c688802e7fb00c00f808002593748f4837c08002ef42e85c80fe080169f0012b8802408000c1080044901ddd10036019f0c004c22de2c0018085e5a7000084804a169cb8000a023c34000c1f0be40008136ed4001e098bf000180459a0000a080a58b0037bc80d40340ac003c08017770027048060b7dc0c00360801ad5028cc0822e27de3400160800b2d001818803008c688f00004880441222d000c6080539f0122bc80040817e5b0001d4802408026dd0f5a548066080025f0eeea88036c21d74000e0d352000b80803e6303885080d202f06400aa01e9080198a5bd3801e408007370027c08080080005308000f10c1b41000a08032c9000b648012191bf8003c0800e2101a6d08086,
  0x1e3f780008080e17100099880487486880046080327b00938480a4125a1400720839803000080811808003fb575c7083d4023558003a390fe4004e080f99d0060788002080545300079480400802f7d050b8c800e08014e305b2888018080036d1aac58806608efacb000034806c05d1340034080184308e26c8012080d171007458834e5655b4008c2923c400ccbafc8c0070080310900249c80e608167cb001c60801c082c971000558805608049df00548c801e0800a63003c8080c408000ef080016f019f39001e2c5e2400a401f3f401a454e98400e20803cf101030880120801ab9001b24801a1f0cd00034d9db68003c080ec7b003750802c09629800300800f5b0012c88012080013901cafc80ac417c840044051e3c01f2be8d70019c08000fb019578801408007eb00a4b0806608007d30d57ac80701c8c5400aa08003f105ba5080041c52b8000e081da9d00019c802e,
  0x80030100e80880ead156ec01be080010d0436488090080af6d000188804c080ae05000e108086627de400ba0389f002fa0804a8f003554802a04160800040800b9b00c2408038063c700046080e9ef0015fc800608005e704c338804e5c5674001e081352b000360803c08005ab07f5788078554f580036031a1c001408185f90001c48168080299b06596c806c0835a970002e4829411ed7400647b456c0048099cfc001e054f0000240ebab8000608010031b5bbc8006118aa0004a3d018c00040ea4ec0018080169f059d84801208326cf0000f080180801273112f80800608005cf206c64803c08007d306660c802a049668006c0298b000c208efa5300004c81661339800006cb34e4004208002d7014c10806c022cc8004809abe25000018810807de9800ea071754001a7c40900024080031385032880120807853002e248016,
  0x8155dd000c8480380802479004b74807c08039a103ab84836c244c8c0284669dac000408006a358a5bc802a019e480024080001741b2c0801e08001b708003fd019a65003208006a1006fe08018080008b08003051255d1001c0803be3020f888060205158006e069ddc004c08001670441fc803672961801288182a8003008027c10102b8803a02ca24003208000d3032c30803423095800020d536400241a68dc00580800c61013974803808217e70002cc804e080039700496081140809073003a18812408bbf0014c7ee428004801a498045a0807cd500023480380816d7b0001b4805e080586f02fce8803c080b9a10001b0800201fb1c002a0808639000218804608028d500d1dc80600801499008c0480060800acf015f0080740884209000028800408001197ac9d0800e0878cc50000a4801608000830242e881d64153840016080129706ed90801216470c002c0800dd32e053480040800e9b350184802a,
  0x8002a564f020804e18e4e40002084eab500038080760800125080013702be6d00080802afb000b44804802303c000cc2e934000a08008410471d8808408001af01854080080800641005830801c08016e1001518801e12a1c4001e25530000180414f00018027720004a080041b1647a48058556be4003e08109030012a08016117c9c001208001eb015c9080300674d0001808039bf0006008024084193f00034880680277a8002e080ed110068c4811c96b2dc00ea080028d1892808430080229d0187e08048090fe2b000030807e0800a992f1e04803c08c17c900009c804808007eb15b3dc804402aaac0006053b48000a080023330b3348024080015108ff34803e08000ad026060807e2d16f4002a080ee730027108004080004908001990d84f900a8128a780008080149f05520880ee0801633001704818815c674006608b547100007080a80805df10150e080580c4d70003208016db0e5fdc8190,
  0x80022d1b11c0808e3279b4000e0804d81002a2880100c9ac8006805856800040801b370308d080060800125017d24800c1caa840168a793c4005a08001b7327fa8802c08234170002908022080de770011f480242016fc001452b13c00040224f40006526d58004e0800eef048bdc807a0c8bd8009cc46d0000e80945b7d0000308026080c0bb0021ac801204c24000060cb62c00401181c4069c0810aa50035ac8156080078d05a930811a0c0b1c00620aa2503000008801008019510d9428804239faec0012a7feb0000c08002930292f880080800e5904b5d8805814c3280062020da400240cbcec0024081956b001144803c0801c19012c14806608802a9000020800a080091d0cc774800891729c0012080011b0151188144511a90008208009fd00273c81640825b290000d480100f37d4068004c0640016024018000c,
  0x16f7c0003a0801ba71f42a4803e080020900c19080280800aab0e5200801a05e63c006608528d9000100804205eb7c0048aff1cc0054c05534005a02d7700006080007f01d95c8018092bcc00121338b0005208002f9004bcc80ae0803ffd011bb0810a08b013700002c804224eed80016080fc9700561c819a08277c10002d8800a080483d038b8c85d208003130a0180815073aba00004080433300064880080801cf30b5c488028080063d10b738803c080043f011d00810e0800a13012444804e180000b08000c51644d90014080302302a920801682c1ac00fe039ef8004e080404303afc480420ab148000a08079d5002f3480420e73c0001408b8e8005a080236300352c81004173b401d00801a890045bc81c8084ad6500015480040807d0300df74801a482fd80040135c78004267d34c002a2ba460008008015c1049660804004e72004c40800d550e9488806c,
  0x802c1705ce9880720a0251d00000c80020800425172820801c08000ad0b6e3880720ad056f00000c82e40e73640028ae7bb4005c215f8c01001b5f9400c01310ac00de0b3688001a0a1a04001c07e7a4002408038e30008f480080bb75c0024114b3c01ec080787901686482260345a80018ce43d80038080030101b8c88066038e84002455262c001008108b3000c24815e0236c8035a08375530003148102747d400040081c0d5001ec080c6080259d0013bc8014026f3c0028786384003e02ffc0002e08004cf02b05c803c08008219a3e54803c0801565107d5480e01920ac00300801421007514802e06e1d80002080152b000e9c803c0b02fc001c08013bb00162c80ea224a30060c080006b088f688036080078d918bac8030080122b00158480fc08036cd00153c8018098934000c0d8b1c00262ed0000060,
  0x8007b500aa448196080008308000ad03c0f1000c08001eb03682880200805c330169e8827408d738300003082d808000590800089064fa10216080222b01fe5c80227d8d70001e0a7763d00000c80480801ecb054ccc803e080b9390001488028ac9278002a05dcfc001e0800e270cccd8800820d188001002cc280072080010d095c3480505ea15c00341fc79400120823f530005e880140318a0005a026c5c0010080018512ce94801a35906800103e5b4800020c526400700a7432d00000c800e01ff8803de27565c021608008f9023a10815008004c19fe95080040800115080026901c519006e420e2c006a080074b0042a88020a41e38003c021340000a70b5ac001209fb68b00001880840421800012080549d00cbc4802a11b368001e08007c900c15c806608190000e608092d50001ac80ee08494c9000078804abcee14001208027190005e08066082a99100013c8046,
  0x8053db0065f483b00801cb70009d4801c3744b4002460f08400064187e8001a12622c004813db54005a08006a100abb080780800acf006da0821c080233501a54881b00a45269000008800a27f0b4009c0801d7b01b3b48018080107b0062948024084684008a26ba7000024fd6fc007c02e79400180812a370000fc8042c78240000e085fbcf00005c803c86f5b4003c02938401ec0805219009d6c8148082a7a900015c800608099cb0026408026080289700c80c808e0800443015ac8804a0521a4000a03e4f0000c08000bf018d0880e62010d401e0b7e0bc0004080007f080011b3a8535003808060cd01db3c801e08032350033b88016227d6c000644f0a0000c080020b00f61880ae08c964002408002f501da24814c5c25940006b53540000c02d98800280801c2d0c181880d201c85400a2080819d003690806e03db5c000c,
  0xfe9740010080485b00138c80620449c000ee4dbd7c00540800d5507718480600805f7b00819c80264eca9001d2b8b90c02600827157000404829e14a7b001b0b59d1000a40857989000098800c0803e770497508016082efcf0006248044274afc000a08010b108f868804e0800e7d0c5c648020080e761004c54801e0807b550007d0801c6ed768006802bec8004c06c7b000020204a4004e042010003411e338002008000ef080031d01b9e900780801b3b00b4e881b609a5d1b00001481a20807f3d004ff8810a05753c002472a8bc00227feee8004408002650c17c0808408011fb006b18806008e91801a21c635c020034088c001604cc08001408006bb0132a0804674b464001223cfd000447e55d800160623f40050028a14002a045fe8001e08007e105f50c801c0800dbd00c77480780800d0300198c8078,
  0xa7524c0030081bdf10008248054080109d00833c80de03961000ee080089f00d3ec801a080768b00968080520851c4004e080013302b44080360800c6d00237c816408062ad00145c862e080003d080026903bf110008181720001e094abc002e0c6498006c08052c3008fd080309afdd00002080cb7100013480849dcb44001c082b6fd000234802a08008ad0c6e8880140800133017dd0801008003352780d080c80e65a00070080017f07ed80804806753000a4081a995001eb8801002e908018691c1f4000e08000e3039560804203046400642848a40062082734f000770805819e7e0004808006a305cd9080c829fd8005ce076be400200800161080021d0b0375004629a97800c0080029500a7e8809826259800060808d790007e4801e080016fcb58e0800a08184e7002274800e080326f0090d0800408000ef2010d8807808001070957a88038201bc8001e1be6140054,
  0x92e53d00000c8350223f940102047ee8000a0802f050015fc802a62f9d0005a055794003e0991a0002a08227b900113c80fa08002bd022d88806c08004b100a74080a2029d0c001405c81c00e40801f4904b5248006a1bc00001028cc200006080002f0596dc802008122ab000b0c801c0806fcd009f24808a3fc5b8000208000e901de848034080009740782c80ba18c40800de08017f302493c8194079dcc01c005d2c403b408014cb00c954803e081ca4700022080281aea70004e08006790113dc80ae222ac8000817012800100d9c980032080a5970009bc8034077a2400021236e800300800ce5003cc8801808001cf22949880ba0856f050001f4800c2576cc000a08000950f0a0880320801ec7004924811e0802fb303d57881860d54a4004a26ae98006612fde40006085e469000050800a0805c39004164800c6e09f40008,
  0x800bfb1fb4b0802c02658801dacddd1c0148080009508271c801208005c9009ed0803e083f2c01e4032acc008c08000f102a3d4806c04d80400c4080254303af1480ba3e9ee0000e09971b500001c80062ea528001c0805125000e40805adb22ec007e0da97000b4de09480038154fe801ae080dd57000174806808009f70023bc8006080edf50004008072082e7950009ac805a08355b70003c880820805a170248dc82dc05efec00260800aab001a6080540801ff30018288010476838012211599c004c100002bc6f18c803008018b900e5d4809c039084004a0801bef005bd080067b9ed4004c02b1ac00321acb2802da02f9c40032037090000a6da5d4003808033a301f61c8012080030136b4b880040800e21002dc080f217275c003c0806f9b00a8ec818008005f301238c806608000d3036e48806c0841cf9000040809a02d2f40078,
  0x9fb0b400840838f51000044801c08004932b1844802a0363f0004808034a505bf80805a02445c002c082354f00113c8018231de400281c4dfc001a080d44b0025c0800c0802b4b0102e880167559340008080116900c09480a00803a4b0024cc800803386c0016081a7a90000f08008089e91b0000e08070027600003e05dbe40012080025708008c3007b21000408019ed0155e88006048bac01b60825cf9000060805c08b17802da0357b4000e0804c4b00056880180809b950010e8809a30965400a808000ad02630483d808085f900426c8126249678002a0801a8908163c8014080052700696480546e8b7c005a08080ff000670800608001b708002bd02281d0040081b991001a4c800608039ef007e188062243284002e08376370000a880500541d800300a5f8800160263c4004e084dad1000090807a0820fbd00055c811808000c7088b9c80920386a8002208027a7003ec4805a,
  0x8006a300a26c8044080051b08006d3004955007c11aec40084080083f71cbbc804a03d6600130080029330e2808074352508050210737c03000db21c007408009590cb51c805e0511b00020032870001824d5800036080013d00b704806a08017a5043140801a7c7414001e0879f19000050808403dbc8000a08e718d000024803208014e703b41080420801de100903480040804459001164800ca6e1d4007809112c9000024801808003b30076ec800e08157c7001670801c9ec028003c2eb6c0005c31a1380070675b580150080006708002bd147eb900a408008dd70a140849008010f30623a0800208162a30015748432030d28001008002ef006558801a080ae4900094c8018c8de2c006a36d9e000024f8a4c002869555c004479903c000a0d6470000c080096ba69698807e08003c701311c8014080195b1a4ddc800c0310c40034081a8b7001cbc8008,
  0x450f180032081bfb50014e4801008028c008024c2a4000a082043d000150801a0807883000a6c801208028bd003fc8841808000ad0af57883b44409a000860819ecd00149c803408406390002f4801e0810cff002cd08032080746b00662c806405d7d4006208034f100c7c0800c0807d1b0022b88030b913c800160801a2f00096c802c04541c00ae094da800480845b17000158801804f478000408051110004e08008080033701991080702889f0003c080142f003ca88110080139d020c1880cc09850000280809151000390803c0800e876fd488837204f07400f2037c7002a601acfc000a145f50004e080404300642c8032087636900007081da080103f0012dc800c08002ef05680c800a087a4c50000908030080007108000974d81d10008080875b007e40800a0809efb0040ec800808076df001e1c802e0800b3f0174c0804408015c100e7f880100800509003288804a08005570636f480c404f55400c0,
  0x80071f038448832008017e92a3b38808e08002dda14fb480b41d3c4c0014080138704054c8030088b53b00004c8028553d4c00140800e3500286c8060501314001c1579ec005008ac44d00001c801c090aec015c0804a7d00da4c81b20863d8004602bca400f0080232f01bbf4803e11bd60007608251dd000d1480327fcbb0005808000df0d0020802c0c4d98001008035e703e2388012827fdc000e085fda3000148801e2b3b34002402fdbc00720800ae507880080de080019102c0b481546a5f9c03260252b0010e0495ac020a080008b0360e080e415ba0800160806f83000b4c804e080036d061e90800c524bc8003808007bb191f38802e08001b700a1c4c05408139d50006e4803c3ad60400501583cc00f417031c0038081c14b0001648040059454006c080005308003970438b5003c0822c210001a4804a0803ebf000610801e07438c0046,
  0x80009d0501a8801408028d500101080cac91a0400060811f33003ed0800ca5fc78001e2d1e8400240804a4100033c80c208017b30024108066020884001c08000a708002f50da7850020a0e314002811b434000e08018f500e9008028762bd0000c359418004e08105d9003dbc8020082148700017c8046080045d62caf0805402c5c80062b43374006408027950049a4825a080349d0151e882340804e5f031520826808f43eb000030800808006fd00fd00803a08181a900021c804a01ef58006a08001070a5e4c800e0840e4f000098801c0801855002cd0807808b260002a0806a8d0010ec80240801733052a1c8078921d8c00320338b000c60ef1ac005e0800dff0043c8820649e88c004e0a3f00002205f004000803af34002a3cfdd800280f211800b40800fa1004da08048080040708004810038d100aa64fbd4008808002e3010374808c1a872c00ee,
  0x8259ff0005d0801a080024b00652c8054080c5ef008a94807e080035901b238800415e490001e0808a19007a048026083143f00009880242f91e000040c8868001e06ecc4002605a7d000364b82c4000608016db005398806408002f9381f3081d00800acf002d7080cc080833300026880840800047353db085520c7874007e268750005a5e40bc00100816889001a64804e08c400002a01d2bc0006212fa000a80807a11001e90805a0800aed005a0c80a4d812f40070089cfdf00002480140940b4003a0800c7702572880200d46f80030080c7d50027e8811a34910c003c082905d000494802e412ad0001208227a7000624802a2ede98003008008330021188078086a2a1000048804a0833d9f00013480460800c070619388012080351d0007bc805c1bf82c053a0873c190001b880e408004ffc4c37082e84361200048354ef00010099ed0000c,
  0x1436d00002080d1590017d481661e24c001100812a85002c608066080007110b69480b2080015148ce70816a0570d402fe080038b2debe080600807efb004260800e0be1173000004802a0802965007d50804e261d6400241f0904000a08000c1080011b0890e90038080329f018c68804008036af0004f8801e026cac000608253c70003c08096080017b00b61c820a0800017658800806e0831cc300016482e008008ef0fc5c480ce025b68000a0800c11012bf480540805d470006b480500ca26bd00000480100803db50016a4800615b940000808011050202f0802e080033d01a0348014080058100cf7480060800dff012ca080460801709001824808001e10c0022080c0bb0003308014080281300086880340deb40005a073c5c0044080099b07867480c0080569b000a7c80b4080063d00313c82a429546404083b3d2400302a1b24002c2038cc00a895188c00d00805411027dbc80de08000590860a08048,
  0x80096b1cccf081fc08000470333d880d4080c9bf000350817e0329040032055df0000a7800fc008a08000c50afc38803219cbdc00d2081630700076081f0080143b030f00806e08119ad00064c80be0978780048080080f0161e8802c08001b701da40800a0800209080028700af7500427353480068d89fe800a0080002f06181881020800bcb0a11fc80200800a7b28dcbc805a080086916a0e080040800aab00ea788014090a90004808015b50e8ee0804842a7b0002814c88001c8107b50018202968c046626412000140803ec9008db8805a8718c40018c245ec000a690c00003c75b0b80050080055d004798801806a28800460890da90000248072b5249800d4306460008808245dd0000f080d417efd8001c0800199080033d00d891001e08000ef03a854801e01f9c800320812b3b00233c801e0800377020be88090134bb80006085944700017c80ee,
  0x822d8d0008dc800e08000c508001992347890028479f88002a159564005c080160705320c801212c2f8000a08002f50508d4806208074b701813080d20879f4007009368400320800e7d023578805808001514c009880185b77a800020801f9d027c4c8012080e61500016080282b43700014c162c8002408007e106f1608024080018d00a29881f208012af0098b480121000011b1931080cc0521c8027c9824c003f0330560004608002ef00504c801e080cd63000d68801ea90974003c346314006e0808893000bf880100fa5a8001499d1c000101efd20013808001b708001eb00dad100240567780018143328002a02bcec004e08007d3235278802a080b04100024c80620fb5100010115dd0000c08009c7031038805401a550003814d520002808043f1000c30800208091270008a4801e08e5535000010801e183e5c00760801d89010518814c,
  0x803ec5003b60801607aed40012080006508bdd0802c0800e4b066338806cd60ee0000c0373580010080079d5390588072080279d082d1c80380801f39001cfc808e0800ae70021d8808c08002e708005bf0094a1003a08043690006cc80480800b3f02a62480380805dc10006348088080040f0306e4802c4c2bd400600800a9f38da84808808007f7af88f48030080e04500036c801808000ef080013735342506b006457c00cc02032c008e0800f3101ec308036083eec007202bf80000c54be38005c08004bd2911d080240800c5f0013e8c03608009ad400fac80784fe70c0058080050b0923c4802c0808f8d00ffc480042ace4c00180376d4001e7eb3d000386750a000ac08001fd080069d00bdd90050198fe80052080049376106480320f9020000cda0c98003a0977a4900000c80142a796c00be0800f0d04959081323a2f0c029a08006530b6a188492080401b019fa4800e060f58006a,
  0x706c0000c727688004601de2c023a0801279153138839008002f51a4d688018081bee7001a58805abb43f4004808b156900003c8030080038b008334800c0810da700353480260fd09000d8ba64a0000608008c3003c8c805a13222000660801511001474800608001510117e880160812bed0001a4800c080062b656394801a08001f301ca908024082a5ab000088804c0811cb30000f0803e080021d08d01c80ee6a7a48013408004a300c230817e32274c00ea08a7e001400800043072760819608012df2a4734806e024ec802b008007eb1751e880ae081b5d700057c806e0802e39009280802a0802605000694800a08001c9023ce880120817c9500045c8008080080500314c801e07d2a8002808002e792e0c88054048bd0003208a6b4300004c8004080310902af848068082153f0000ac801208044ad0016d080c00800709102af0833c172168012c08000431a9f0080b866ecd001b8087bacd0000208060,
  0x35efc402b250f3a803ae0820ed30005cc8004abed3c0048082d20b0000b4805a0800dbd067b60809015ce40001a532ec400280c91bc00082391d40024aac3540006076ef8005208000e902151c800c08004eb003f9c800e59008000520800fd92da9748096631d7000ea171234007e080137b0b8560801808016f90a3b3080560bdc2c001c0800d3d0e50448042080a85500439880560b30740004080042d02e014803c6eefa4016208009050c98288050080ac09000c688334222210023c080015b03c758802820000078494c8802c08011470913f080100800da300fa508086080254f0008b481c2080023b7bb080815003b560003408200270005588042136c74002a0805639005fa08036080268301bccc804408082f900ca0c80240808cad00205c805a168770006008034550026f0805e0722340018a536e4003cd5b1cc001e374c100008,
  0x814c6500133080100356700048080055d201fc080480800047261b70809c0802e2d03796880ce0801fbb0023e4802e029b80015e08010bb007a6c823a08020e701b490801896cb60001e03c22c007c0692ac0006080022300cde080140803659035528804208009892e1d14803609e078000a081e7b50005948036080004f08000ad07927900603ce988007e08070ab00191480c608002e300de0080c872e15004060804219000fe48002080fe93001ae080520ed7bc00120808c1d007968802c187c400064029328001a1d3e040018080159b04bf1c804e0800565a25f78800a08024a1003c6c821e080041b004ce880720b0b3c009c080963b000a7c803a7548a800240800745003510802a0809b27001fa48062044e18004c7b9ea0010a08002653b91ec806c0818e290009f4802210dfd000420801a1700366c801e081a543001ad0806007f2900038036880002a0816a401e0,
  0xbc6a4000a0800617300e4080080ad390000a175d040008080094d1cbfac802ad1a8080022080189d00672c8014088f24f0000348184080cb9f001c44810208003fb0abcc082480800095024b9080a63dcd0400a808d02400fe080ac8b00a678838a67164400420800175028c0080180d68700004075a68007808004ff006ee880260800cf7014384804004008c005608003290bc3e0801879037000100800853028b90803008000d3018b708020325af0001e0826d05000d34803c080109d0134d4805e081581d000900801808001f70fdbf0803666983400080805f950077ec8046080033b00c4688032081f7ff00107c80160804c57000378804201cd34006608006f7004218801408433c100014082f801d3d00002080298f002bc4803a080094d00a6688012326de4005c060af4004e08000e9084e208046183414006601ba08006611868c009679ca100050,
  0x81babd00010883901f9128024829405800707dfd4800080800dab009278804676db74001e08008056691b08002045484002a08003a96b468880c40e3250007a034b5c000a0826b3f000078806c080017b346410800ca09d58000e08017630231dc80040802b6f00096c80680296fc00780800355005e0c801e0802cb30104488030ab6d28000c080a4c500020081020802b2700d78c80cc080243d00320c800a080f2f90055b0803c059c58001211f7fc000c080150b002acc801a08025f700b608805480774001b40800269033f1885de04ab54000c6f570400220800233619ec08078081309f0018f0801808003e5a610a08038080008958beb08016080387d00ffb4800808153a700014c80700801f85030a5c800208001991e5d10802e0801e71006984807a08001c100c94080580e8890003e0b87a401480800281080031300e515003c080371b0028d480b6464ce000540800d790077488012,
  0x3c50ec000c0800c1125db84800a081ccb1000888804a76f2d40084080136d002d14801c369ce4002a08011d70565e0801e0800dab001824802a088890001a0a622c006608006070552d0809608007bb012d7c80ee0864d69000198801808023e3008c88843e080241700db84807e08000a308000b502dc610054080026b080063d00f76900063e5a3400360800337401040801a08039a700232c810c30ea9c02ae08000e9080017f012b6900401f558800480801cf905f1d88092025594000a0800a3d004fb0804408113270003b8805408000ad08002410594e1007e08a67fb00001c80040a5f54003201f418002a080877700da9c803c08022870ac4b480423bfd080012080028300df1c80160801c2b03e14880120485f40054080125f03ba84800c9a4544001a0802d1d002a8081a80800065080020b087991002c080819d00a928801608333250008ac80140baaf40142391b0000de0800fa106bba480140e1eb40096080289f0429b0810c,
  0x80161b00a91480660800eed223620800280ac040084083677b0004fc801c08001012d404480560807fed001190800c0b4fc80102080020b0a277c814e080232700a218826082bab8008208b762300003c803e08001cf00e6a880dc04728001387439d001a410ce7801460806c35001e8c80580801b65033b64802c0801867018e54802a08cda000c6087672f000134809608a338002e08004bd1b9e1c803c0841fbd000234809c080cf4d00195c801a080253d0179088022021bf4000608033eb0047b88020078c68003003e648005208025190009b48150080224b014e14810e4d1b58011a0802069090eac802c06a124000608006b900be00803c04dff800127b775c003607040800d00800151027fd88494080512302d3d080f0748630004e5e4fd400160800e8734fab8800c048c900024080955f0073c880ae0807a9300249c800808000fb041b948012080f1370015688192,
  0x800cc7014784802a08082cf000528803c0bb44000080801c4f003ef080a20802987027c2c80f00800301012494825080b65c0122080051103627881de08000c1083b44858a080159b012bc88004080011909a3b0802408005950b7ac8805008005656bdad88046080048b00621c80020801fd3001a18801c8018a0001e126a5c001a0926b0000408630110001988066080307900837c80142b378400180224cc00100800ffd002f94807208000471dbb008062080df4b0009d4807e0801693000f40804009714000060802f5701b9b480245c9b8c0074021df400820802d3b091c808086080031d662df48216082c699000508816c0800af30f0ed0800653e64400c821c6ac0016080040742100880f00b524801e20825dcf00020c81f2080066501b3a0805a03e74c001c0803c710030cc80200800a57006af4800a0800e2f35dea0804a6def7c003a08017c91df508801e09075c004e0800053080010f754e01008a,
  0x805117000f188026080280300789480160803d6f007410805008006df05939080469af35c0036088131f000048815e0800a1300f7ac801ed23640000c5cd2f80004091560002408001df00d45880500457b8004ed1de6c00f001decc006008029ed0005cc805e118ec0003e098321700001480180b294c008a080003b100009d0e140100301118e00016d2ac14003008000b5080059902f88d00860800dc70888e8802e08017d50791948044083d2af0001ac802808e59c00d401fe8c0364080105100519c830e08007b500cd788190080150500ecb8801e240dec003c08046c7024e648012135030004a0a7e1c009cc1bb84000c01c4bc001c052014005405226c001a562888005e0809da90003248038061c8400160806cb3005a00802608032e90252bc802ec0328800180800aed009af8801a0804997000d3c803008246550000ac809658eb78002e,
  0x7f44640034080147500f5ac80080ed09400360cc350002e080594b000384806c08008a5875f34832c02984c00cc045554004008008ad00fcfc800c080040901d13c802a162f000006080360500108c802c0df33c005a080046900ca788058070788002053a248003c457d8002fe03edfc02a8080df37002584802a08088190015e0800c050978003c1c20b0004805d940004064bb40006607fa1c003c0546b400200cbfb87000004801c1244040012104b20002c083cb2d0002788028219588006c080006103b6a0807854f6f00026080546101b5d481aa0803899001af0804c080056512ff48811008213c5000148801620354400ae080061f0084f08018021f6000020810c8d00097c801c080683f0048cc803208be09d000040803008a43ff0000a0805e05730c018208004b17846a081662d7cd4036608009f703dc088060,
  0x8046cf000ca8804e475e540006720990003808005e702d32080360805d5b003874800a295aa0001e60a95c004210d6a0002a0aac340006080071f007ec0802c080483d01f868800a6c3d44003c111d5c004e080134f0fb04080180800ddb1abd70804203f53400a408036ad00294480123000e0000a026d84004201b2b8005c09c6d00012086e1f1000034801e083cf000e8043da0004e0800419007a64803e0acd7800407ad8280150080aac50044e8818e0808d0d001d44805208064f900052880840801f67000c60800671d3fc008c080cee7000ac4801801c09c00e8099459f00000c81dc27d2740322080002b08006cd070201003e080029302194c80120dc42000300800b930019008028080089f065310803c08003372207b8802c08055c900d5a08004082a095000228801408063ef000970804c080b49d002dd8801a08daa67000014803608301910001888042,
  0x80027700841c82aa049aa0000250731c0118434ba4001e273ed0001e09c9fc00508bf69400602b73fc01a408003fb004574806608000bf0800199015a01007e081d13b00037480540817a1d0011ec806c06037400d60805d79010818800e1f2cbc009a096e8b30000188024080435702c1c0805401dd4800241b71100014080035b004d78826e08002a10088a482c4080a0b700057c80b008034a5002cd480180d3d0c00460807217005538802c080e68100067080280800abd037e00805610a6ec00641f00bc00fc07301400140800a85aef31c80e80800d8d00192c8062023e8800280800cb3001ba8811001a408013e080003b08005ad0484550004099272100000c8012248640007e4513a4002a08000670800071a80931000ebeae64007c076cbc001a081068b0001d8802208008230b9cf4805621d6e800240821a630009b0841a085b5170002e4823408031db003dc4802e,
  0x8001a31f82f4802a08022f703e0e8802008a46bd0000b88484080293f0350708090081406f000390800e5c3b0c00600800cb50624ec818c080b6db00959c823a0822b1f000118800c08008410ae17080820792cc000c4805040038050c44002818f27c0110080037700da24806c0eafc400340875515000024801208014cb0013b0803001e810000c085a565000078806802a958001c0801b47049a10828819956001b808001c108001c90340d1000c080377f00554880a00cee680006114f8400320800407049b2880163f67a4002c0b7f8f5000004807c10821c00e60b0b6000040808cad000738804808459df0004f880ec08000a70ce090817206aa7c020c0802d89021f04801008002a50dab74800c080015101b35480a20801877004008800835bf28000608006a10043dc802e08001370393c0803c080d9b5002fe8800e06772c0034080050915606c800e5479b800a00683e801fa,
  0x805d41000458801e080283f003bd480120fde88003408012d100126080304fed80000801a1d000721a48bc0088081056700047480440c65ec001e795a88001e02da4c00fc080043f0048bc817a08003cb00a4f081fe0906a403cc3f526400480d3cc4016e0801a3f002ef08016080075700e3948048081002d00093c800608076210044b8802a08353e10003848014080093509aaec803a46f278000c081b09d0021c0802c0383a8002805932800c608007c9003f3c801208003fb01dad8800c080016708001bb09021100120ec43c00780201fc003208001e72fff08800a02b23c000c0801d95006f3c803e080042d03c070802e08000c10176c4802c13f94c000408019a90de354802408121b1000dbc804e0228f0000c080051502db28803c100000d0800083370e010018019e3000cc08052ff000be88006080ce7b002a0c802021ef440028a76dcc011a082ee95000468804e,
  0x805a2f01eee080b401b17800ba0816abd0005248196ac5c48001a14b39c013608025e106934880440800b11012eb080222af57c003e4508b0003a09ee74001408003139bd934800a5a3180008a0f2f1c002a080044f005538801e7e120c009c0805bc9007584800c0804f810004ec807a04d938002413dd700084baccc8001c0cc87001100b83d003ea080e6cb00574c826e08028ed031140802c080081514ae7880400804ac5001b48803808001f7017438802ed64cf400f80802aeb000be4804e059c9000344fd4d80024080035bdcf920802a08000ad02619c800e072b9000240800cf17f5e6880540835b73000800801e4353c4005808206590002ac82220800c6d0839d0809c69544803ba08146c50000fc8090080fe9f0004a480082722ac005208011694b1e3080060800f5322d93480564f3708006a0801139004ca480021103c0000c,
  0x221208004e08003ad08003d700cf2501dc05e364003601d9c800524fe96c00260e7328000c080038f07e5e080227b261c001a080007f01ed48800410c260001a0801a2300e6b4804e08004cd027fd08214cb5db800b608087c50002b4818c155f44032e0800209bf4a688024050700000601c20c00620822507000a90800c08007d3094a08802802566800680801d7b18edc8809a26742c0050080284900349c811ec63b8801109befd80066bba5cc001608116dd002070809e100d540046080002b3149b88044080004708000e904268100040800eb7017268804e1b3a2c011008031d500065c801e07b3800010080045d016da0800c080368f0050e880240204000066083fffb00012c8090080a1050008f4809e08036b9048868819c9b676002180ba3b0008a10a7040028945aec00f0085c00500006c8036080074b185640803208005e7105e84801e,
  0xe76780018091188000c03fd20006c09197ad000018806c223ad000a40803161093b7880b204056c01d6074cd8003008021d7000a7880b4465910002a080247d00c074803c08022b700112c80460800f4d5cfad8801208000c7037a648050080e879004aec803c0806d0d00044c8070080059901695c85c626f110000c01c528000a094889d00002480260801b4f002af880166e787c0008a66bd4000a080067f10e7f8800e080179b029f3c801009261c0036080003d1484a0803c0800ce517ebd8802408087710014a0804a25352c006c40b58400300843253000064800a08007559c7980803e04642c00342cd5ac00120800e8f0642488014633310001e082a3430005cc8084211cc4003608008e104e82083940926e7d0000488018080f155000a38800e0716d4005208004c100544881d4080001733396081d602bd3c001c14ef74004808045f50017948102,
  0xd13300022183a5c000647310000181fabb00060058e3000680a61c002160808ac100041c802e080109d003168801e3db57c000e08044fb00056080400f3ba0015208002770085fc81c00800529064824810a08002e70084c8800601aeb400126dfa780250080004308001af1bda29011c08010af01ac608010080112d001680800e0b3a040006211ee800640818ed50020d08018080387d002be0806c0801a3f123258804208016a91638cc801e0b8ed800249c2880008c028858000408040b1000ba0801e1e797400d4080033b00a474822802a89c0012dc3d68000a45e8a40012394e9000fc08001eb0800347047a1900360800f250086dc8056080e2cd0067c0801e020b84007c080ff0d0001ec82ee06a23000323c989c001809183c300001c80ae08051c10068c0819608000891732ec81400c30ddd000004802208004eb29229080ce6fa40c0046,
  0x801ab90279ec800a64a400002a0800e210f078c800e08025310031f0802206abb400440804b0d008e1c8022595980007e080b6e300021c80202d5c14003c081c03d0000ac81fc0800d87091b54801208002811eb370802c4c4228005808162a3001f68801408093e5000280801e080028701741c8130615a1400e4b5824c02060803d8500041082b0080da29001290807e099e34000e0803d9d000598800608003f100478c8046080025748fc00815e12c4e4001e08006fb1758e8801c08009ef0057f08012370dac0030c972cc000608558cb0000c0801208030550005f4803808011a5105b0c80060802803036e60801e0803af300258482ce08378470004688014b1bfe00016080062b0585b4803808066b900de44803a0544b000200818b9f000eb0807609c7140162081e1bb0016e0807a08007c9001d8c81980804e2b00a09481a20805ea500610880ea026c4c002c239c1400ca0836bdd0000788014,
  0x3b7888000e05f35400c408075f500201c81b808004fd33de5c80ac08001070186248014121bf40058cb9ae401d6357d48000a0800a9902187c85520800a49004e908048084c1c500006080621df1d40024084845b0004b48010080405d000804807469f794001803ac6c00360800509ad3dd0802e33018c000e08031090096e88034080015b0deb70801418783800940dc2c0000611519400140800b5d3663448010080275303258c803009eb02300000c803208004bd0e01f880480801bd10009388028080014b090fd881ca01da4400663f86f80036250dd40028080388f00050480245977d40054080061f41fde4803602079000e008029d5075d7080700801421008550804a095d740022cc6888000c080064734bb40801208023f301d82c82280979e3d00000c84640a4bfc00480fc74c002a08015f709dde0802e0804fcf0123e4811a0744f0003e,
  0x800ed100f564828e0804b1f0006f08116821024003ace937001ec080094d01366881a402b3b002e21c3f2c000208114c1003488802e1acc0400188fe1940002085ed6b00026880540800053041a7080480348a0000408009eb0d6d88800e05671c00360800455004430801ecdff6c003c01bcf4002403608c00340801b73058b248026cc72a00018080329f0006508030080541900041080ac080052f1c111882a008000c508001a301276900440806b9f013a90829e1ebde400e60363b8000c0800095287630802e020544003e0807b9b0001e8802e02796c0032104fd8004808008db13edb8800412d7a0001a088972b00008c808408832ff000034806c083a02700017c8054080009d25d134802421e8dc001208004a9043da8808208002a101a13c807e0812c010008b8800e0890f2b0000d480102d8c1c001a08005d1004d0880720810b95000304800a0805ba3009e10809c,
  0x8000d31e38dc80060828fb50000c0801808083e70007508078080107310ae2080140445d800b404b7f004380802b6f0055608114081fbeb000148800603f584004028db8c000e08013bb005b308004046db8006218c4b400160802ee70011e8801208028070ced24801e25e3d8001808fcfd7000018801e03e9c400180802ac5000d8c801e08004e11e216084a668887c007e08e62750000588006080758900035c801601f260004e080378d021a5c800c1a58840024080158301ce84802c08272a70001348210080cd51000b2c8072159328027c08003df112970800c01aff8001c023a000080380f00000c02c76800048be7e0007e0803afd0196a48012038340003e0cf1340004d7fe1400060806085002c10801e08316fd0001a480181e90b4002492b65c009608000590e12d0800e08261b90009f480b208046e5000db080060803a63010ddc80fc,
  0x7df79c001a080457f001ea0809008007f726824082085a6a5000b008008590bf450802a0800269019cac802e08013190290a0803e13e4e4005808000f10df83c802004f13c0022084a57f00003080260804bb30054d480e425ae7c005408537c7000224802401c91c00300aea94006402da74002c0805da90195ac803a08012d116e3d8805c0801915125bc0808e168b1c01820de26000ac15acc801ac08a68f50000508022080144539546c80240804ce70003fc803e08082070010888016080017b012c0c81020801297008d4881340800223016fd083060800eed1d594c8010072c540002054fe00042080039703aba480183587e4004201ed8800180800d2b0042f880ee0800035080017f0e883d001e89f3a0009608000171bc81c800c0a882ed00000c805a0585a800d201ea2c018805a2cc00a60db85801940a918000420800af30027c4803c0815cad0002bc801c,
  0x80015d060198804208007ed0698ac801808030bf001c4480060801529001c98802c087beef000070806470162801080e9e98001e0801bc500456c813214d018002c0767e000545c2108002a2942a40012080041b047300800c029a38001e08020ef000ebc800424ea9c00020824d6d000be0803608151a90017a4818408012bf0380ac80920841f9f0002c8807e091094034201c7d80204080064d200780800a08533290000fc8018027444002c0833a4004c080026509bc4c80a4028994002e516a38003615f594006c081bb9500012c8008080019908006fb00955d000a080457d022140806017bf80004408009f510da98805a25a00c004c01bb1c001408368d100009480340817a8f000654801e04dee0009e080160f004b34806a080029301e27080081190c000820807eeb00f7a480c606f9f0010e0777cc005c813fdc01aeb35e000336,
  0x80181d00705c8038024d3c003a0805e49000738801a020c6c0016329628005408164e7000840808a0a110c009608078530049808198085614d0000f0807a1b931c003a08001cd07a058802c0803c650284908018348d6000ccc31648003c01d950004c0802f510004c882b2085dc401802248ec00da08001330604a0803c08005e7006dd880640802b4b02bb6080540830ef500040880060800eed08c8d4802c3b3edc007c0800305393ef480ce0810f730001c082fe0820b5d000d5c808408116ab000114800803ed6400160803a87041880802608002b360cc8c80900800eb10200ec808a0801273066b00800a120984003802162c006a0d87f8001408005951fca80802e0dce9c013440a44c0066090e2ef00005080700baed002609ab5f0007c42b4780054080f4210023d08020888a1003d6080f56b00282c804408009d9004e34806c0832e4f00022c802e,
  0x63cfc00e008014752f2c6c80120499d00022080049d145c8c806c08001152e905c803e5a4658006409fb7000421cd004003c10000074d3f64c0c604d80800240800409008280803c046ea8000608081df010a048044101a4c02d4233d2401ec1a96ac016e05ec6800de0817c8f0006fc829a0809af7000a088002083ecc500017c80842159240006023090001e08435fb00014c806a19740000d80800949cb8b30804e080050b00f8f4800e6cb7e8000c34e080001c0803a51002988800808002ab080092b006429001e07510c00a008007c300f92480081491a4000608019db020320806c8591c80046790fec032c0336a400cc9d3eac003c04d9bc00828560500092b2273c00c60c13a0001208030d1006a04816608018fd0066f08104080f2bd0017a8800a0802f45013bfc801e08012290da8f8800e080d4e30064248088,
  0x8018d905cfc080cc226238001602c5740014090efc003a68616000920800b510016b4818ccb0d7c010c0811c3b0007ec832608005db03e5c08046080033d02dda480dac0f280004c080a0010025c8803e01d36c000a0800b151c84c8803008002dd153e88c00c5cc6a000140803383018cb8803a44d30c037a08002c52a68f08016081d36b0008348018080c59500026480080c844bd000004800c080047f082594801c09d194001a08014e30f2c208052126b6400621b2f68011808003a97be89880f2080010701f07c80cc0a0d7400ee0f837001c40b657800e2080015100de6c81ca0801c33001070806a08008a5003d4480bc02276c003c08223150001e4801c081b9fb0000b4805c081ed6300079c803408001070105fc804a09944c7000020802e080004714400c801285db20007a083ef410002148042080076d002a58802208a504008001e6940078cb49940010,
  0x800c830031c4805a0800e5908d13080a002c0100048080383300150080060808fe10004a4804208003714a5ad0821801b44002a0898900004e080050900dfac80120b0e4000160801aff027eac803c0808c0b000294804408888c100001c802e080011908001330bef3900320806155005554803a080328d0133208002080d141000544806c08053f3016d44809442e5140012080a243009f48800608061870172ec83d809c834003e0802eeb01a180805808039e502d270801a11ae0c003a08153e3002778804eaa0d0c00c6080040f034200800c080349d00d27882280800c5b214368802008199f30000b880d2080052f011aac802808073df0031d481fa086a3bb000050804e08e514000c08165b30001f480540802c4100baac80300800d870023bc8042d706b0004c08013450454f88032082853d00032c8030113914002e02c7d800481c810800cc080099b004b30804a1011dc003c080181301957480100cd7c40032,
  0xcd1cc005808049e10085a48024d96f8c02de08015d70448a881868689fc0052080fbe90003488018080065300580880240803b9b03c1e0800802939000100a35300036552eac000617a8e8002609027ab00001c800a08ce6ff000018801ea229c4005c0800c2f29d11c804008010a3000e1c806e020d8800be08001c12d174c8018046a0402948ae58c003e08216f7000088807e08035dd0012ac8298080045d2d46ec80445f79ec0060080351d026c2c80f62af0280252089ab9d0000d48004080438b005694803c3fb8ec000821e42c001c27e2ec001408005c9098744806a0442b000420800c730f5ab4805a0720d80002080037100e584802a08011fb049060803607918400520800139366c30802c08001d31a4838802e24e9c4005c0803c530212cc831608025130096a880240815ccd00111080723672e400240808a0b001b248018080016706ad1c8008,
  0x801d23005d888018082956900041880060800aa900821c801c2c028c000208005930e233080289d9b00004e022f14000c0800025080062f07d0f5007e024bd0002c080563300404880a008208b7001668808c7b1120040008147a1001560803846ec500058062280008c2c3cf800a008006f7018018802416b42000501b85400028080a4b9000b7080060821b3900009c80680b40ec002a8f87c000c608a30b500004c81060808923000348803011fc58007a08000fb27f1b48018044d1c0150285e9c00280800a1300dee48080680f6c00100802c69017eec8030321684001a08256c7000100804608258d9000144805a080024102784080200803ba700e38081420803b8100f27c828a080006d18ad18806602eccc016e08001d30161c080580920ef5000030800c1615980084226110000c0806b0f0021d8801808003d1a2aba8807a08681bb0000dc801c09d59c0020,
  0x48604006a023f2800f02ebcd80044cdebc00040928d40000201b334002208192af0001c8803c08001610f3d808014080606b0157d8807c0800ec366f5a081be08000b308000bf06d6e5021460435c0098051db4003a0a7c88001e02394c00684f1b3c000655a500003a0762fc00aa89cb8800520800a8114213480c805f744003608133f7000e78829a08001bb01e0648012674fc0004608007db00cdbc8050081012300097c8042408f100054c99d78000a1e47c40060284c94003c1448dc0024080045588ee4c8012082decb0001b0801e03f3e400360800ac1115b1880080ab7e80256224754010804d1b401e80833ba70000dc81b0082687f000bb481e60803aa50029c0805e119b140008181fdc00a80800a2171e35480526180000072155e2c00420321180032cc1ec40036,
  0x8251590004d480ce080e1e50003388610080d5350009d88054082101d000e708080099790000c029d280054080031d00c010800a0800115022cec80c8080059f01e7b4806008002a508003a101286d002204fc08001a333b2c001c080049327ee2c802a080149f004518800e08001e701809480341086b4000e080370300ea9880300802e250277e88024080c1ff001ee0800603c20c004208000f10f1db080823b6b2c003e0800515035b30808208188b900024c803c08013690105e4800c09f39c004e0a2ba00002496f6c001e0397a000609a7fe000168a108c0012080023b147d50803e72818c000a429a8000320420340028080368b035f04829008017c9000d94809a07180800aa0801b410490c481c20616a001b00806f650004c082520f011c009a0804783000af8800202a8e40004072534001e08068ff018660802a080009d9c54b4800808070e50005bc8060,
  0x802e390011fc8234166dd4024002653c000629e61000240803d3f02e108801c0a0ef0000c080032b12a908817a08f188b000024816477f83c0256304c50007e080049dc9f7748006089c90700001880688b61c8002a0801d71003cdc801c3e20d4004206f2b8006008000e50306d8802c9d52900030080856f0002b0801c080d957001e7880620c54bc00b808004fd00dc2c834a59bc10001808005bf00a300802206b1e400420800029080013960e05900380937023000038806408006bb01ad008008080062b017dd08084726fb800ea0800059074dd4807e034ee800d05b135800201b7dd8016c022f20003c0399d8002c08092570094f0801605f8bc005a08000e92a9c9080081cac6000100803a13025380801a0807f4b01604c8012076498002473e9a0000cd76978009a100012507ed14809e080016f0326f88154080063d003630801e,
  0x120df0005a5babcc00403fde0c003e0b0480001c080025f08004c10149e9009604f3ec02b403da9c022e0450280264221e9001e0277f700036080078d00269c808408d4cd70000148058080c27d0007a4800201fb080028080075508743880120800eb1128ba480184e1c8c002408000d301ef0c804208132a10001f880ba0800edb1444d48048080051502f52c801a0804c9300e5008046042bf40014080241900d0e4809608002a53f4ae0802208004cd303d8c803c085a4e50000cc8020080fd550002cc80060253780064080038b0089d0820a09297c007a080121d10238882b001b1f8023c26dfd0004c080269b004a88803208000b508000c5035c3d007c0967b8d00000c801a0803d7b02ae6880a00802ddf000ca8804e14250c009008003b3003eac80140800287005c2c803030468400300ed8cc002208002770098a080020fe44c002e0800c83005dc0801808080f500fb108086,
  0x800259007394820a09245c500001083ee08005930dfd7c80b60810cff000188800a0296ac0014080052f551c1480340802a97000bc4800e7ad5380010069b28006c01dfd000260801ac9030a0c80120841b3d0001008010080009717d2a0800603071400480800f4d0518ac800c0800a5787ff84804407c58c002a0800a7b003230803a62cd6c004208009a305ede8805a08000890217ec8018081cd6f0001ec801a080276d001340805208060f501d84480320803c5b0008988142ce70b400ec0cb2cc055e03bb6002260a8c6c003e049898001036e958000e24371c0036041dd00034080027712c7f8800c080042d03d83080660800095065bd480620b46a0001c02b458002a08048310017f48062787df0001ea68254008208001513c5370802a09ec51100000c8008081d58100008c800a08008db17095880685cde98006a08d8c4004802b95c001a,
  0x8096a7000f2c80223913500056716bac00061d4c0801123626f401aa081167700450081a408003470e02c880181a86f8000c0a89300020080358d0067f080060800209012ba480184b97c4002424f5ec002a0800083080022d0c0059001e3c50b4004604173000da03527c01684a56cc036a0801d8701591880380b1a18002e20a4bc004408015cd00293c802a08032090034f0805e3602ac00a205163002e202a054000210b41800180823f990004a8803ac55fa4001a0fe1d00054080698001cd69c5000442726980070080033d00cfa880680bc43800122705e4008208044090104d0800808006ad0024e08078080112700721080660801c09000fc480240800be100199c8046100bf0002c0807faf00f81880280808bd5004b488020427708006404b06000cc91b61800e609bb6c01bc,
  0x803e650618f0804e01c6440092044dd0063c0800c0701196881de080b14d00309c801408003a90f916c8024613ed400280481440008105b3c002e416490000c080c6eb0016f8805a26799c003283ef00000a05e9d4002a0800abdbd3f188012080033700468c80726a0cb0005008000a313ab90801c080016f013938800c28ede000120863d25000054804208000b558a6e880fe8055c4001e5b6ac00046b652cc008009144cf0000148054080755f01a6fc80c408000e301b9cc8032080033b02de60800a0800551076674804a1f5f0806d0b56bd8014401af10008c08018c70045e88012080691701534c80120800a93008b90802e06b6dc000e0800e2f003238800608000e90f12c48082a09818001408000c70136408060080018d04b500800a05391c0002054db8001602f37c002c08013d5004cdc804609ff180002080079f008a5c8030,
  0x80f4db005bf0807e098ac97000014805e064ae80006080112d007cec8018080059999eb8c805008000970ee8ec80240800d1f0033a4809a0800277088440806c08019310201d88012080064904239c806c487c7401080801f49103e3c800c08001d300fc9c800608037d5015798801e02207400084e6d0400842f0e7c003408426b50000fc801a02b088002a080026902eb1c801208056d5019570800c4b16a800c60800b9b134c2c801e2e8a300484075e88036601ab8c000e656780004202317400182418ec00220cfbb8001a154d24000a08000f1056dc0805008009350eed6080180daa1000240847a5b0000588046080e545002b2c80180801567000b34801e080042509747080080800c113480a080fc0803707005a9880fa14c3ac00620800f0d68731080181514c00040019ec0003875343000540b1098006001a72800244acfe00028,
  0x6ec3c006c08005270ba34c800c0cdcfc000c3fde34001c13476c0048080ca37005274800ec795080070870348001803b6e8003808049b5000e38807248323c028808004bd01249c80fa086ee45000030808008029ed0007308022737a3c000e080957500083080660800bcb00323c8004026ff40042080aa81003b88800c0a02000020080bbcf00034080d8031b50009a080018d080acc80382eddbc00482e6d44003a0804177036c1880140242c000668e8a3400760805989004c68804e02dd8c01620803701004638801e0809bc5000fe4802a1ec4c8005010a4e800900801459004d6880460e6c04031a063188016611ea0400140805c510281cc819809259c001802160401fe1a0a98000a08023c50011ac804471438c001c0800de7009c3c80060800cb5013cc8800e0800449d1d1e48048d05f340036,
  0x2a3c0001e080107b0df8fc80680803afd0137fc800ca6b0dc003601b430000a0802c2f05513483de0803581012420851067f4400018079c500018275ca0001208079d500102c802a56a13800140801db30011c0803c7c3498001c06e1900008046a8000900200e000600800329040160800cc5be08000c0802a1d001150800c79fa9800a8022228000a080071f00230480f608003b30488e8805408000a3018c60802608001911909c480541cf8740046c17a6000ce08001eb18da44804e0802719012788800a3198b4006801dc5c004e64e448009008029d507527884a2061fbc01b602ff28003609f436300000c800c0a9aeb100000c800856cc4400060803979000628807862c99800184c6d3800124c5e8c00840295fc004608003350266a0808408000ef713538804a5cecdc0006166f58008a,
  0xdd4b400660803d7900b9d0826001dc9000180805125002aa08024265048000c04a80000300801de101112080700d74c0007a08004ebc0eccc82800800c6d00147c80ce4a87b0000c0801241001e98803408054c503621080080b876000340800295023c28801810dce8001a4cff9c00100800bb916920c803c080098902b23c806c0800e8f0106ec802a39d7d0005a080081500f564805c08014bd007874802e0801843048c48802008469800663740fc012408026f500090c804e08019a3047c28805c0384e00024080cdf1004e9880f00800925225f38857614d874020a08119ed000488801c0801a2d10bfc0802a64aeec000ed3c27000100800139011850800c080cb8700094880326567bc003a080009510374080080e9ff000880296a00074080267b010f18802218d5b4004e028308000c1c5b40004208001cd08002950104dd006c0e85b400d2,
  0x397f9c00fa080017f69c37880c2080c203000fd4810e08003e5012298808208044530028bc800815896c006a08043e7002c40800e03aab400160800b290060a8800608049190060548014080762d00490c80284178dc005408034bb0316bc8018081bf8b00117c800c08004190038f4802c06b5cc00a8d5ed9400520cdf9800327c24ac024cc9061402b8080b573000bb4802e2dacb0002448eec800b41c58400018081e29f000330806208001bb08002f50169c5004e080020b080025f008e31002a0824d9100032c803a0802a130153d8800c0825a63000150806c020e68006c08067cd018de0805a08001df00f81c8084080551b00477c800e08001a5011638811841e908027003190800c844a6680028080dd230001f880180b2fc8002408096fd0004e0801a52812402860466e0002a0808bfd00744c800832e13c0036080abaf007810800a08080ff00eafc8120080074b0380c48030,
  0x80a4ed00d218801408375fd0005e08060031d200018042830003a080134903267c80661c5db0006c8a838800140800bfb004010807608011694e066c80140808c9f000704802a0803e3300485881f80802cad002578820e0801c2706b18480a402be2c007c37bad4001a1720b800280257280012083307d00093c804808162110000e485400899fbf0000cc8050019f240004080046301f9d48008081f2670003d4805a303ab80012080db2500390480649f0ef4000e1e0df00028027a800024023748001a0c17bc002408007eb01c714802208ed725000018804208000e5027c5480d4110f740052080013d08002f90181f90062ac288400c62c44580124a32ab00092033bec0246080079d0051e082324f1c340122080035f00423880b2041064000c11ca3c002408002ab05a11480323708b0000a08009eb008b8c80180350640008,
  0x8028610b6754801408a58c00b22d9a3801a612a774000a080082301cd588684080095f1e1a40800e27a5f40024084564d00006480120800abd00168880820844df5000144809608002ef004e1880060b1144001a08058f1000398801602b1ac0056055810000c0811d650000c880824a3724003c08000a71381d480266a2650004208331db0004ac803a0362e800020bd1a07000004801e080629f000c88800a0850b73000054804a08057d1000b30803608077f3004c3480340806a2b00dd64806e082d301000680809a54f564005608dfc5b000020802e080059f0033cc800c04c05c004408004450a2c4c8022080009508000d31124a10078081c48d00027080247e93480030a05c480032080aec015408077ad00450c844608000d307f6f0839008009ad09307080760800455009fe4801201ef00004866a9b00012080024b014f648012625ed8005c080077900325080040cd6380030,
  0xe48f400aa0805da900089880483d4c18007e0802f5700eaf4813008099cd00135c823c4afaac00cc01fe5c00ae0800223018680815c24e938021a081fee30001748132080aba70018f0802c08052090026f880100800599007a88802c052de00006080a9c100020c801c08012972718b4804e080022d0ddb80800e19f39c000a080368b063390802408009c7ae39188026086536b00007c8046080259f0115b0806608e5ef500003c80780801ef7000a8c80145d71cc000a92e848005cd2d58000880800aa90097b080140230980034080125f0484e0820005dee005aa08382db00005480260800b1b0314c0801206f484007e080da3f000620801018ab0000800806695004000802208154b50014c4804e0808fb3001fe08044080099b4b8b18802e0800f4300fc2480360801ad70bc1f0805c080973900660880303c357800cc0448a0002e60f0e4006601beb8001811a4c8008a,
  0x8008c3024ae0804e08a7d400c062dedc0012080005308000679bf8e1004a0ebc84000c0827ee900073c803c0800fef01c87480b4080028301bb6c80060800151026188800a081e38f0006cc802a08160f7000120801a6c740c004808029650bb51c803015c7c4006408001df0405fc80481d2a040054080213507f11c809c08ec74002a0800b5d00549080980807dbd00020080ee08d680100006c829a083ada50006308428080101f019660800602bff400340800c5f0a48448012089928004202eadc0032998b60004e10dc44011a080028d050810805432a7d8000c080227300b9f08030088d5ed0000b0804041289000020800d85006f8c802e260070003060b6d0002c7b96080010080007f08000a7063319000209d24c0030081e0cb0008bc807008000fb010374800e08003df00aef880420818c01000e9c800a0804d9b001680819819ce30007e08007f701590c804401e43c00d0,
  0x85a98f00005080581705800018081f83b0001b080200815f7f002230801008000430800151136051003008000c708000fb557071007208001af02568c801e080e557000150803c7d54e8002a04c86c00960a26180006080044500a62c8012048498002c148990003c08016af004bf88010081836d000408800c0d50c0002a08005510035f48050037864011e0804e4f0005708212c1309403720254680066080f6530024c480600a3244004c04a52c001e084a0c3000048804e08008dd00255c802408001253cc0cc801a08027550427f0811259a0840042080157f323bc8801a0800de5002b34801c0801f4b04f23c803e0800d0f34df008004953028009e286a8c011e0800ad909438080f6080b915000f6c8006080004f15b6e88008a82c68002808006471c9248801a409954008808011e7001a7c822a031690047e093a60b00000c80260719d8000696d054000c0801871003e448082,
  0x205680038085108002e0800d2d10b1d48050025c9c0192b206e8008419984001782c8e9001c40ae158003a080055d005334806c080682d005c04833803ce5400a20819c93001528800608004cf04e0d4801e5d7f0000760808333001dac800cdd2d04008a0801349123e8880680807217002938807608b078300003c8048080dde7000e1c803c08058bd00563480482c274c000837f36c00820e4d80007e1acb1400180803a790016a4803806b4dc002e07f218001e0b6a8400920800dd30032788004089487f000060805440c398006e744224005a08014710101d880be56a2f4011031c32402e208001fd00c77880040808465006480804208002d763041483e0080009702cbdc80720808e790025188004080102b009d50803616665c001e3bec08005c2c5ed0002e0800287040fec800c0800ddb00372c80080a11bc001e,
  0x98d10002e0800a1300252c802401d4e4001208014bd034b18808c098ced1000010800607686400243d75f40010034ecc002609027430000108048c3cd00006c5a8e7803121e403c01960800133028de880022d6c4c0052080d55f0006f08038080110b001cc0800ac8238c0032305ae8028208005a700359c82400892d5f00004480f60835ecf000188800408033c10144f08038080035b025960800a080081500318c8012406f68001e03549c00780362940012104898002a0800059081d74805c3c457c002208018b3143c58801ab7101c002888ba1401aa0301b00054084fc2d00004880ec08014590609508034135f4800660801381001e0c805a74a438002408027b9003c008036adfe74000e08025bd000bf8800a080763d00234c8002080130d12fca08018080063d2d6f50808808007cd0373208086088316500001c801e7639880040,
  0x80093511736c803c080002f4c5fcc800c08021fb089a84801e09ab5dd0000188044095ba000646f2b380014080560b000730803408001df007fc8800c08012df0ef7f0800e1270cc00340be6a400d2080030100520880300209580042bb6a04015c29ea0401b00d4d540086080026b401ec0834008100030021c0800e100002f1545948004088f015000024800c08003cb08c604803609d7413000018806208126ef0006c4806041d10c006408000b5080014b065cdd00200809bdd000f8c800c38f714001c08005ab127014801e6b8c800018360e1000a808003b9011a008002952e9401320345f8006402ffd0009e11716c0108080a3a90001ac81cc08001d3055f2c80200d06dc00420e1a78000408385cf000060817c583b880004333360016e0800a6f0041c4801e08022e5038b9884e006bb0800020803571002df4801808001bb16f2dc802808010e7003edc804a,
  0x800139080026503ef05000608108eb000780803c0806c5f014f28804a721ed400580809ac70002dc8024080048b0953dc802c080065b073934801c0bd98400263803e000780800ed52164308016080031306b4cc802a0811eed00117080026c832c001c0800c89003384801e08021dd004758800c08005811190a0809e0800eb9003104869a08025190124b0808c0803b890010d8801c855a20002a24e07c0026080077300ab40803485ff080062093c1e100001480a008149b1000294801208012b52273d080fcd68828000e0759ac002e08015c1026ac0800808092a1002d10801819b800002a02a82400e20800ceb0027d880fe15e6e400ea08005ad005df880040800137d6b39080500800dab0190308030080386f029db08004080045500706880120801c8d0057b480303da9dc00322045e000184b7f90006c386348053408012b9001fd0823a034c7c00063a435000120eb45400ac,
  0x19fc800080aa6e59000008807eb0c224000a08004e118d5488146dc17d404800727b4000c0800ed100103480400acfec000c08005db3df374801e08001851000e080663996b4001208009f757e6d080260802359001b34801808053870002fc8016080034700a9f880ce09ac7c003a01af5801be080afbb000374820802a9e4002c080016700cdf4801008040f700defc80244181c4005c080023300ab44801c08003a1023d0c80180802a130010148036080d4f90074a0801e080038b061e24801e09f60e5000018802cdb22f000ee0ead44008043242403e22781f000840802ccf033228800e1eebc400ba0a1720b000008826a080022d006cf4802a0800e352c4eb080a0187830001e09078c000e395df8005408063c500f8508010aa52900018081a173000120808c8b4498000a03837c00848884bc004e878c10004204371c0060,
  0x80130700314c801e022c90001c61ebe800fc08027d1002580804408260170001a8803423f730009e08db15d00002c80de08008c30084088202080024b080032900ed85042eb9be08017807c6c800440800445389bc080341febb8002c056b0000580811ccb00399080440800425156f58802a0801ecb021ed480420849351000110800a410394000e086a777000040808801be1000720d0f74007ec9d7700018080e09f001260807e080e9d7000444806020c4b400320802acd002c80803608d6f8700007c800c080037345c874800c0800be103b96c806408005e7008154808c36ed74026a08000350a3b10801617d5dc015601bd3800da4cf2dc001208001cd080026901bf8100525160fc01220800295013d48805808000a70778f8829601e2ec002a0802cef0007e880420801e250ab11c8034db3114003c06beec000c1014240032155138008202f16c0006,
  0x1c8eb000540800b57006668804604ae44002008034c9009ed4802201ea98001e08082d500036c80780919bc002c63c214033a08169d3002a0080380804c1b0043d080220813d0500132c800610000ef02bd40801e0801aa70b4c6c804a080012518a2d0801c0229c80002081f7ad0001ac809408005930a81a480600809fa3002f4c80e605a98000480800869978d30801612789c000c080016f02a62480ae080a10500b250801e08004c1028e3c800e080052f008168801608f5b61000054801238cf5800140cc08000dc0803b3901981881d408012af00816081d0080006506cb80830c02d418000a0800cb500dc44801219ab5000780dd4c0001a0800059032194802a08005fb007eb8800c3bd320005208004a905f19c8008057974004e0800443004c908076c236c4003673d83800b408003fb013530801e08245c300009c800c060b04001208bde800d87096c8003e,
  0x41f84003061bd3c0048080cb0300013c80540f2d0400f608005c90e7a2881d42169a000100800281338b80800c5985a80084049ce000240800de7002ad8803810f0a8004c0800bb9028d70802c060d58006a3fe09400780b9b2c0296158468009c09ceb0000a086c04700015c80321c7678007e0801eef00097c802e080023303ffc0802a087c2a300005480de4901d0001a08002d700f334801c048aec002446a4e400062ae130000e0a1d34007610bc18005c0c45d002b808005298e634080a0071e8000300800dbd002460803e0d99cc000a112fb000e4387df800500811ea3004a18800c08009e31c70f08070080008b036ed0806c08017cb02ef68801801d8c8000e25ea4c0016080926b003de0802c08035b7009d18804c08009fd001d108072234d8c0036041520020c0801583000db881ec,
  0x77f890001c080007f0564d8801a0800a6f374e6c8046044148000c080101f27df8080020bb0dc006a0802e85002e3880d8a8133800f802349800460800b6f13aa6c8002080015b010688801c4d5a40001208009a3010374803c080005906273c8008040f3c000c29426c000a0830b1700070880bc02ce90009a08000c50cd3748452082b351000518800a162ce4037e6b96e80024080062f35bd408036081937b0010ec803e080518f0030b8804208013d505a53c80160800b11040d8880021e3f64001219d80000240800c2f00a7c88072673574000a01ecc000660801ead0869c4800e4c0c58007882cce80006528b8c00be080009d0277208096080004f06b43c803659914800380f1b98000a06201c008c08e70c00d61b4f8002640811ce900034880020808981002e8480c6089384d0000288022b2ffbc00860922d80006,
  0x80122900c550814208010e7120b0482600800e8f00a28c81c00803551000a8c80f803551c005e5a6780000603dcec002a5e1fa0003208018070401b4802208191d70004f880381f0fb8004e077dd40016957540000e080169f11c134804e080c0650003b880840b8180017a081095b00281c812008b222b00008c801c08044ab00771c80c808000c7080010d0afdbd00de0806a4b0005c8802813990800200b46e80010080024108008cb007cf90036087a0110000e4832008006a109db4c812c08002410c2e0480a00801d3f0c3bc481d4d1ed7c0020080b8a5002744800c3e842c00100801f97089ea48018086701300018c801e080023b623a78805a08009eb03bfac8030080165500ad7c8024080d7270005048014a5e374002208032cb00c48080c6080009505dda48050085a26500008c801e1f51a8021c08017d50177a082d0139ac0016008008e121108080620f2e5400460801b55032550807a04ce5c0156,
  0x80003508000670489ad002e0800bc3002928800e0800e1d006b9c80a609147db000030804808010030104a08026080242900f19c810e08095cf004d7880f6b385ac0040080050905b1ac802a08030010047b880140800493035390801c4dd4f8002a0808df70007bc802a080031d03d2f0805604e014002a0459700018080130700a8408022080035900939c80181cedbc001e0800bb70018f0801e09b177b00000c808a0800a7500ec40808c08001bb00f1b880460800a310b7da4815e53b0600442080decd0035ac8090080015108001b10a6d65004a07c02800060809f9100246480d60800f4700aef080860371fc00120800257045740800a1f8f9c006c08014cb035b14804a08018eb050440821a080008b0362f4802ac1be58000c080008308000e5aa14e10074080949f009da8800c24cfa0000a083997d00023480140800c0700e554800c082d6c1000a94801e0803c01009c108094089e99f000018802408037f7000ae08060087967f00006080a808000653436b08050,
  0x5bb430002408d8d8002a25df84007e0811fd10003c88034044610004e033e0400f20b86f0018601ed34033403cdd4006c2fd1d4002a080033d08005db00915100440803c1f0022588018080036d011668807608005572b974c81b003633c001e0806899001350805c083cdc70005388024100003b0800043072bf1006c08000b346fe688004146fd0005c0d1828001c08003050dc860803208034bb04db4c802e0802e01000c608032080007f08004490285ad003408178490001a482f0498f5c008e08056ff013e7882044d00d0013402298801d80800095018a3881e208004c745785c802e0801e9501dc5880320806c35005404802223c790004808020650e6ee080360a62b4001a0800049080006dab3f4100120fc034001ca84b0c000e719678003008099af007778802e0801c450079bc8002080003b3368788048080ca7f008798800c10666005560804b070033548002080251300a030801e,
  0x2fec8002c080fee9002150804c115a8800420839f430002ac813402ae7403400802669009f6c8132080136d000d988020080e767000ce880480802e79000778801e081f4ed0000a4803a0ba4f8002447bc8000201e49c0006c0a03180042070b1c00400803f6700c084807208005a7a09f80801a082fec3000a6c804809202c00160800af12248b0801438e95800160269dc00a817187c00c608340630001e0802c0802c5700051882ec080643900e370845899ce80016e0808335000adc8016021e88001a575824001e081f2b50004b8800402bb000114083cb83000138801e08086d700063c809c0800d13008604800e080133713bd788010080501d019f388056200000566c344c00c08004a304d99c800a080294700c6308026dcca6c00340814bd30006fc804e0806629013b0080360802ce9001f14800608002e30589f880c008071510011b88048081611d000318814a080051101e32480aa,
  0x82be59000378801402dad00016713f0400265fdff800060ba7940024077524003413fe9c001212a63800840b655000080801ee301298080180938bdd00001080040800a13006d98802c080894d0001f0800a0800f31001bcc800808012af00260c8052080003d04e918800208026c3000cc480060800e5700246880220fccfc00fe080ba550009988096049e3400160800acf0ee980803c08032e900241883c204481c00420801aab02e700800608200f50002ec80300800cb31e31cc804e0803dab005078801e0804f2d006cd4805e080585d000900800e299fbc02860802b5502aa388324080049d0054308108080059300b8808038149ef0001e023d64000a080011b0a1c408036080e0b700081c80022fe25000120824c170000d4800a08035bd002958803001f248004e27a7dc016a0c690802ee04040c0018179ad40028491f34004a8b3d080028,
  0xf6990003e0e351c000a080004739c7e0802608002a103295c808408001d3010b44805e0801e8f091dd08030080094f0a8870802a08013270e6e1480360b1a50000c7f1c28002608007db0102ec803c0daddc005e139608001208087bb0001a4801808001df00eba4804a08083a7000850800cd99978008a081b3b30003048018188fcc000a11f4c00098082b64b0000708018023da0014414744800161ec714000e08f51fb000010803408000df05a258833c0804e2b03f9f0843208002f907509c803e08003d100e9f080220808a19000204800c057fe4007a072500000a03ad1c001e645ab0000622887c009067ba2c0002114f8000180800f29069610800c402c98003c048bc000460800067029874802003091400a208005e700377080040841b4b000048803603108c0042158b680122080150b0159ec83523ef1f005dc,
  0x15c96c0008358db400b897a814007ea14558032a086f1ed000084835c20354c0006080122300d870804c0efcb800020807303000574800608001dfd39568802e0ae95400c6c1c4400008045fb0005e086b7c50001bc80363d45680086b5ccfc005202cb9801fe9b9c940042080dbb9000258800e08b716300002c80300945a4000c12e104002e080c6a1000168800e0802a5f001334801c0804bbf002cac825416f03c02ac27efcc013c08003c70bdb1c810a38bd1800cc08001d3008030802808413db000060803ed70adc003a0800a390093f0802002459000160867f3f00002480264ff9e800040800f4307d4f08038080930b004d80801631ece4001a0431e00042080f8d10002ec800a08012af0208388056080095f081cf4800a0800cb50e64d880b40800fb30376e080300cae00000c08005e7066648817c08003a90267508580,
  0x36724004208019a9032ba8802e907cbc000e0e750003ba08024d70f31cc801c095c0400120990f0001e3e1e4c0018080276b003774802a066c9000300800095057cf0803ea28d4c007e54deb800460871e7900003c80de04fb30011aa9f764044ca9b7ac001276ec20003c0836d33000508801c1518f000260828ea90000ec802e15c828001ab3a704008201a8b000f827a8e0000405dd08002001d55800c4080059f00447080780801183000d208098080254f079210801e8710640048080022d3694f4800408081b30018b4800e0836c67000400800a08000fb110b2c807e080098f0b14b080600d7a90006205b1a4001c080004309566480d4080028703e7bc8070080556300240c804208010f3024798803c080018d00e79080ea08044d700204c80e602d7100096080e62900151c80600b449c00481dae9c0058,
  0x800eb10770a0818e01d7dc01060801517001038826c1765a00022b8a154000e08045d900e48080280804b0b0042f08062831ea400340f4be4002438d44400060801a2d004c5080780800425003e40801a08001af03f6c480de080008308002b3035211007e06518c04027785100132080069d060f2c800a0801aab01e3488072080b91d0010bc802646e898003c1bd9f0003c0800f6b0da1f880a808011ef010298804608004e10f6d7480a80823e8b00015c8054d233fc0030039e7c001e080007f08002a1049f99010408001070292c080ee05121c004a0800577012190803406649800364797cc003668313000fc2077c800260223f400123cca58008e08038dd00fb4c80243c02040020080010d00dcb4810c0801625000a5c81800814a470028ec847608001c100b000801809695000540801db70a268880060968bc0018082d853000ac4803a080134504de68803e,
  0x8fbdbc02a60800d2b01bb9080b408011ab015f88818c0ca4b000ea0804c550018d48090081548d0003c481b0183bbc001c056484002408000c1080010702c605000604a850001e0802b3d001614801e04651800260800a6700196c802e080247d0f9f9080ba15933c0072080037102d048800c052800001e080a9bb002a6c800c442074010208028d50e72e8800804eff801122b155c00320803f65001d308058a3836001b0081df5f001500800c0a4bf8001201a814007e080a09900085881b0080241700868880f809cfec700000880640a2c30001e080ebfd0019ec8002081b6a90014508012ac168c00065d58c0001208025f900253c80280d3944009e217910005208007ed01455c80320b9f1801840800a853ff48082a602b02c00b008056e700034c803608022630db1b8802a69f76c000c1b8edc001e0802aeb0070c0800a0803b530009848066,
  0x2df00000e08029870005cc804c08000bfacb084800e08016c30122b080ee342d2c00140802cdb00058482ee71677001e60edbe400040802fcf0457bc8030080044502781c808608027ef067c9083fc080bcff002a68804e0847e3d000044801608001c11544d08018076c2000325b9bd40040080195b191c7c80260802e6f003250802208038c9006e4c806c0800269370194804e853e78003c080086900ec4080a808000bf06b610800601f0ec0036080448f000a388050044a5801a4080ede500085081c6bce94400f208005575ce120803a0801381180fb4800c0809ff5000264801e4f8798004e0801997007d9481465bd930006a16d16c019e08001af0f13e0804808001b10089d0802a64757400621c383800040db2100036080034701940481040800355013424801806fbd4005a080224f007678801c0800ab53a9da08054080076d08b068809208022e10095ec810c08012b91685c48020,
  0x8000ef01e3e4809e08040610006e082d0080003b6b3f00816c08012b3228b58801a081890d0020e4802a02c8a0002e236484000608006ad24f70880ba699eac0078085cf2900003c806e08002232bbf88808e081cc33000cb4824e0826c0002a0800d0f008e04805a080094d23696880220800257726b94803ebcdc98009408006b92d0330800e05780c006a0804a1d001560801e08002ef00915c8036c9c9480156205d0401e6080001708000df1953c100980802573002bf080780775a000be081123f000594801e080493d03e8f88002746df4006a0801ba70078f0800201f1fc00340211bc009208006df0bf900803a08000a708160c807208074e7005e08804e03dd4c009e0817ef90003b080de0800067073d84818608001c90800449019c5902fa035f44014a08018130e0a808046084d1e900005480120800373255b70801808003d1011e20805a0800665007d1c804a4674f80034080038b00eb50804e08001d308002d7035575002a,
  0x8001b7018880800408063eb004db8800e08023ad0006ec80720800dbd0012b8803a080006b056cac80a208007730285c080a80800167015bd0805a08004c10b0c34801808004e1014124804e363e700026080017b1721cc82920800fe9006d808194080022d5e2778805202520c0008080028101cf1c803a88c6b0005464ed98007208e54b9000054800c08000b34a7aa4801e0c7bf0004408150fd000538808417b240005a0806fbf0022c48232080066535929881ac080008b080042d06e051004e071c54000408008c3aea464808468ae1c000e052928005a5dc46400de08002a1924d4880ac08016d3033fc080320801fe7013fe481780802aeb000fe481640faff40090080b53f003bbc80040802afb048c3c801423f624003a08007e1ad8860803008001c1044580800e0889227000034804c08010a307acf4800205ac58003a0508a4004a0800119045f40803a0801115239844800c08058d30010ec80ba080204d04a7c08072,
  0x4e01c00d8087493900017c804e48b33800360c043c00ee598da000d45f24f800240801f49004e508010087830500009080e0080f8f90004f080480804339014140801671919c001e06d398003c11e6e00030080042709f60080300805e49008ee0804a08008270095e480300800b11010054803c045074000c030104012c08008ef70ab4c80b4426644065a08005e7020318801608124b10004ec802a0a4d78003010000ad250a5880140800c89015d6080228c37cc004e09e4c0001e04d754004208008dd002700812808003e508731080b431ecf8001c0800935001a1080420801d9500090c801a628348006a0818f5900030c8002081ecbf0003808010080371b0013e0801e16ead4007808bd0c7000024803c08005930103a4800c080172302b5fc804869654c006e3e75180064080148d386bb0801208011d700855c80540800eb900252c8018829e6c007a,
  0x7bedd8000808ca019000058805a0800cf724750480460800eb7002b38803008001d3009c18805401fdd0004e08000f131014c80a20840a6b0001b080f608000c502529c80da0801837012d7081ce84252401260820cdb000ab880d2093000700001c80640800511395d54808601e5b00034084c729000078808408008bd4e3de080063d815c002c081893d0000ec831e08001c100ab408126080ea6d00011c801c0800bdd0222b4800c026604002c080f1e70008ec801608021e90475e0802608014b100b78c80880808bc000608174a1000168800e081132700037c80062e1210003401ea38001208007d3004704802a042ab00060037530007208bee400420f8058006610e8340140075a6c00ac04187400a8085001b0000b483a4080cbd500182c801c7aa15c009e080bafd000fb880d2080963500110c81ae080a6730061c88006080013d03054c801239f43800389df3e80042,
  0x6c8a0001466d9b800ca080045d13059c804e1ca628001e080b5af006594800605484000180803235007770806808060df01a9c08034053dd8014a05ad74012254e500000408015250031f881ee0428fc00703b235c00680802a8300681480660802f0b0abc20802a081b15b0000ec824435c3940066080d04f0043c8815c0800c5f0117c0808c080151736c1e8805a07b38c00160800b9b008b9880369a63440002046f28000c0838bf70002c0801008001f32ecc20807a27fac4001e0800a9700aff0801e083d8c50000dc81068aa3f80170725308010c0802ba90053d08014082150f0001a880c40800b89024d80810e08006df007d94801208001b70084c0804408080bd000a78803a08001fd122a54801a9adf5000780806c55000920806a080f175001cd48122080855d0002088166032fc4000e01aba00048080577d003cb081fe06f55c00420800fd31d02908004,
  0x280e401562f56e802340829dd90005b0802e08016b5087474806e08001b1a89e18801c0b8da0002c0806371000aa8800604b31c000a080015b0cdd88804208b1b53000024809c15da4c003208030c7025a0880401267c80042080022d02c4fc802ab07270004e08004a900344480ae0604f800361b2c94000ca0b0cc005a100001f08000436bd001015e08b585300006480404abfa400621e2c00002a080284900335c809a080097100271881ec080001313bd20802c07df6800a80803833002458801e0803e11005e0480a008096a1000f8480ba1276f80066080085300b874831a08035bf005c18801cd9a4f0007a2c741c002e037c80009808000b501c910803c35f85800fc080f5cf000e20801c080118d0fda28801a0816f69001084800c19706c0016022b9000bc0800101085f48807c08006d90036c080ce08061f100b02c8138082e9430001fc804e0acdc8001c,
  0x8049d30003f88244084b4f3000360816e0295d4015e0807e71003ad8800a01b834002c05732c002a080302907bf9880760801da70176dc80062dd6500056080efdb00049c80120806e3b0091c08018080157d00be3080480800fb51d4c80800659854400120356f000460800bb90d584c804a08009c7ad61b080286767a0005a0804dcf015da4801a0669880016080ee73002ea48002078328002e0805215037a4c803608023030a9500828a080b70500018486e8765b4c00020800f590cab88801e081202b000b0c808a152cc8004008000652c9e98805408008211607a0804a49103c0012080005382d81880220bb52400060800bdd00e448800c0801d1b004c80803c1548d8000c0800101014c70802c890228002209db46b00000c80140862ef7000044804837dd1c00060800161022150800a08ec62f00003c800e4b8320008a1e4ebc015c21974c011a22c8e0025e,
  0xc85cc036408044db01bf6c8002080018503ddf0803c08014cb003b9880662cbc54004617e1a000ba080082745603c802c080019168835480460805399011f8880920800bb700134c80040806c3500167480085682dc008e620b50002438ac48000808018df029468804608005d5033f24807406814401da0883fa10000d082ee080fe4100031c800a08137990000c080780385b0002a0828f63000b7c800e01a4e000f43648a800064be52c000827d004002802a0cc0078122ea4009c107ff400840803143064e24802a080112d0077e880d2096115300000c8140080c31700030480e81a08a4002c080040709d9348052080015d50f6b8802006723800120567d400341d139c0020908f3c007e083431f0007308106080151f0434c4822e30000035c0cd880302600880060080004f0328088062108acc00302e37cc00a2c079a0009c,
  0x8008db00a488802c024cd0001801efe0005e03f84c00986f7a9c00ee08294d9000648811012f89800b808002390094c88006437c64004e0806d390004e0801a08000591f435480962c3c0000540218a80312080a5a3000de481b00800a39004de480d08e2ad4004208011e70014d080d8080016708ca0080320802ac5076f84801654c390002002de50006008002870851b0807c08000612d811880360a2b1c01e20437380046080133704e78c8008080160f01293480600805d0500083c804e1135d0002808001fd25050080c60b859c00300837729000114800e080076d0a8298801c08000c503e94080cc093b8d700001880d808791ff0000788608391d780006080274d023974802a0801a87001268800609623c002808011f5002ebc80200f54ec005202d1c80006080068309af14801accc058000a086a61500002480600800cf71d3a6c8048080433900b9ac8014,
  0x3b1e402ae01db6000d608000b501f9a48060080004f2b4844803e0803127047c48805e081723900044480140804b3b00055480120815871000110804652f2fc000201ade000e201e3fc003601b450005a0804067036ef48062d8abb8000c0809d2d0005e0804208092bf00dbc4801604a2b000440801b3100b7e880ee04bc2400a4084099900055c807e0801a4d001f488070080122913acb8809e0443240018080017b08002ab01e9050058080fcb5000e4c80180800bb70016a48038080224b00d28c801801ecd402c206b6e8001808013d9071268876208018d90073bc80307267140026080a493004088801208013df01975c800a080135704122080360a3751500000c803e04a068003008027190042288034080402105dab0801408004d5003388803c080091d0a51d0803608028310031fc800a922b90002cc4cfd800061f43b4003608e00000460809b95000bac8020080079d37968480a6,
  0x800a5700e938803018ac18003c676f60002a080175d0026bc801c3f9a440014946934003c080360500b39c80528f8cb000200c877000220a1d74700000c80560804c7901a7a0804e080016f033a6c806a100001358eff0802a080058120207480205989840052b406d800182e55e800365cb04400325a767800de10baf406a80800e7d0301dc809008001c1011a6480b40800685b1d93480100803761001e9c801e08001016a01888024080004915eb8080060800829004bb4808a080048b098a6080360807e6b005f7c80bc15492400a8082c1fb000194803c13d14c00240803841000a1c80543e88a400409637a400120802e8505b860803608000970315cc801a0806f4d000c8080280800527024630802a08001cd01041c80480803701007794803c05889c00ba261f6003b609da44001c095645d00000c8002082e380034657870006213b17c00e8,
  0x80004908000df062ee1001401ca380016374f9400060800283282e40800815a7900072024f3400702ae0ac010406f12400ae0807705000ae88078080745d0012c8804808070c70045888058022e18002408003553b4e108080d92af0002a0862315000044803008064f1000f7c8064086b6a100006c80146df82c00c408013ed0573fc80140805db9020144800c085a34f0002e4803408007f70095dc826a080085106ce5884880800445026f988070167b6800240b55300042a6707c0024080048b1c947c816208083650007e080441b92780048102fc8003c08027530035f0801c0800f31000fd8800608001372d56348032469988001e5dabbc00c047c87c00360800a851811c0800608012c1000d348022579cf0003c0800593003ca8800e333f64009a0813969000948826466bb20055a2da75c0120080a3af00c25480108cac3c003c16c65c000e,
  0x80384b0005dc8002086a03d00015880100f95580090270e580006affdc4003c1ae3bc00420208800056080f863003df481c208292b5000230802a084e5ad00013480280952e2500002480660870cbd00006080080c8d5000700f8c70004e0800f5b0011ac802a08002dd04f500805a0825211000f54803208005510165e88046049f2c0054080f79f0001148002080014b3a00708018080120d006f808040208200007208011a5012fb480060800d8704a7f080180f8e2000120801297029acc802a080048b004878800c0800b6f0033f080428b347c004805f2d4004403d2d4007002541c000c08007c920b9a48008ab932c006a08187750004c880984a5fd801480ab1c802b808006df002358805608202570003d4800403c894002408013df2c766c804a3cb5a801660805cf9015c3c80200802fd10014e48004080f1ed0037a480e606c78803340800c110016b08018,
  0x48ed8005a0829f930007dc8028080042d0243cc805608008290089f880580d0938001a0809e3300037c801c08000c5621abc80de0a96b0024003f7500264102468007408006df039b6080060801a17000aac80240800a5705e024801e087af0002a068df400300809bbd006464801c08036e3000e7c80020800a211a446080181fe1100042080139d0e17948004080183b002c64804a0800b570718108028063780000208002e327fe0c802a4078e8000608008cb0087ac800c08032770091b4800c103bc400b201ab08006e39103400340dcd4c000c1265340062080033d00bd08800c35da70003c18ea08001806a058002816d68800061079dc00e616ee8001c8080161900a5508016080015b0132248074080152503fa1c801e092e31700002080d2268c5404f8c70de4003a5d5ec800060800b1b06e814803c51d6ec0024,
  0x80006713a1cc80320208900058080002508001c11cb601001808003e50171908014081b09d000358800a08003cb01151480440e2c94001226865800282152c8001e08602cb0001a4800c080103f0237248014bef61c006a078648001a08044bd011c54806408005b30879fc808c0a475c00060dad6800c009eb7800a808a4a802ec0802d4d001980801a08066f5024154848608004430800755004b41001c080004f2e06f8800c1d7f30001a023164001608082330004b080185503e0001a0296e400040804e05000f24808035f7740030052544002a0822cc10000b080be18d4ac007e01cf380006080154100c9b480300f0c24003808003f508005db0073fd002e080704f006240806814b69000520820d470000b4807a2ce8380012080013901e2bc801803856c004002ee6c00200a201c01a2080003b080011ba12e0100c00801b410ff780815e25cdbc0036,
  0x809ce300bdc8809c08001910628108018a5d220000c0801279010d488012861ca400341943ac000608019db1b549080321133fc000a080122300a48880840803dcf00de90804402708800040ab9600014413cf800300800f2900d80880460824db70005348020080149904166c80302d3bcc015408008151b1be4804408000a72b604c814e08000df2dbee082de064b640142080358f00e2e082c608010bb02d49c807054d44c0038084458d00032c80ae08052c7000f68802a0c21bc0078447cec001208001b719f40080460abe4c003008024bb0332348012080017f08001bb0a76d1000608028610011c480061f6ff8000e01f3e4003a080002b0800035674a49003e0803bcb004fb480b220edb804b008027c5001e1880f0081d8570000a88014080060d02c50080460801e6d0012cc80262b9cd80012085df3b00002c813c01a844010e0807c1b00075081f433bed80012080145900214c8028,
  0x40d4800dc0803455000d80808a1c5dec00300803091001dc4804407a46400600800d79027c3480a008005290cb78481280800a7f0057948034c088bc003c0260c4001a045fa0009c08025bd00d3a8821a0980ac040408030b904a18c80340801777006954800608008290609d8801827e5c80048251b68001e34284c0062414e1800880b23f8009c080115f02f5b0802408000430800101058819000208178e70011d480c40801b4f062de4801a1e74f8001208010930026cc806002bacc003c0800053080025116a5cd00060801147030c408006656ef4001e080641501c2c8803a0800b03102fb480a20800b930e40c0802a080ef4d000ad48486049b60000e0baab630000048010080059500c15c802c08000470800061072125401008015052f6ebc80260800a5711dc208244080363b0009a8836c0808ad7000300801e0804bf1006174800e06dc580018080463d0054f8800621e414004608004a9154020802c,
  0x2008c00dc08016d3005f04809ca4d72c002c090979500004c80705f5cbc005401b47401040c62ec0006cabd40001e0518ec00cc051094009a4a04d80002080023300ba7c8172861ff0005008001150dc190804008d0feb000030805008063c10008f0804056091001080805387021300803808130ff000110801008004250107d08018080085f0405c0802a8378f4000e0809017001cd08004080052fbe8918800299c6f400ee2a9a0800ba080011bd4402481aa302fa000c8080399b02e6d081d808002650241e0827c12fc18000e08ea1b100004c800608e896f000040801e038b4c00061055a8002408027b3002b7080640ae858009008037f3001d2881da081b07700008480f209ec5000181a0980001201fd6c000608017330022f08006080006145ba4480060592b80034081ffe10005d0807401ee08005a0800be9002014807e,
  0x80015d080067f012445008408002f5043614800c08026ef09a56c8060b54ba400840809aeb0005c4803c0e62ec005a30f2b8006208003d10058ac808263a8300098080033b3342e0803008019490c1340801c25d23800060609540054080187d0057cc803608919370000a88038080276b005a58802202f60400623c613000a203327402080800e950e045482f00f3d6400044ac8d4000c0759cc000e080079d3f380080ee080022d04560c800c01e77400360800191cdd220800601f17c006016b4bc00a808000bf067614804208000974afd00804a0808189004c3c800c175cb40084936bd4000613f1c00034080232f081df8809e42283c00161d21d000020817e450002a4803008c4393000064805208014b700235881dc3831b0004608029050930cc802478a554005a080213500d4e8818205f384023a080927d00253080580800641007500806e,
  0x8189b300176c804e08163d9000af080181aafa0005a1674c40126080013d075b60802a14f2e40004080096b00dfbc80d208026f501cda080f6020b5c015240f550000a08017a516647c802aaa9718014066a41800580800511105cd8801843b918001e080229d00b94c80a2aedea80014429b6000e27f34c402643598d4003c08005290140948006080011b601a10801a080263f0029848042080b201001fb880b20dd754004a0f0ca001b60800469003b74800a081240900276080f8082f0ed0009d080100804ce10043b0802c0a6358000606396400060801d3f041aa08004a266a8015e189134045002cb6c00600801df904783c8040080903b0046d48032086af010000388004080477d001bf0800801d380004008370000180e3c7000720a443c008a080016700d728802c0800b290f908080100800101016620803640089c0024,
  0x80215900c63c80b40809ef500027c801a08141d3000a708204080001f08008dd089be9020a0a150c01360808e8d000af880840519c0000608044c9000474800c26c5d4000c08002a108005fb00791500260802ba50008088010162f48001a959c440064445c5c006e9b0a40003a0822ffd00086480924117780078027028037208000a70f11e480a008010a5001194800e063488000a0818c9d00078c80063dd26800320800b9b0f5b7c800a08012cd126f6080a25491a4043405831c006608004b1004cb8800c0c44b0004c1ef648002c0808e910001a080640814e61001848806e029ef4007606eeb0007808f52000128d7a4c000c01edd4000e027c58000452b600003e03230c00120802f27000620803622538c010042540c0072406cb0008008006410a75d0801c0800185272898823049e29800fcccf880002a,
  0x8000d34485ac803c08075070003448024080044f03dacc800c080130d0248fc80100d6e24001a042128005815703800060808f7100081c8032091198000a080215b00a5cc80021a3a100084080011b026a38800a06125400020800281139090801e08061e1007aa48018080036d16d404800608096ef000458805e0a93ec00186898d4009c7d71ec00fc0801cb5002f9480d4044914030a06e46002000aa7a003ee082f749000144801e684438001a09e77c0042080023b063470803c08003a9009268801e08083dd00044c803a0b2d280018092bc8003c01b9c0001a045124000c08000c708005570331e500121989700004080142f000d38802a063684004a08000e308000f1027fa100ca12fe940008080021d0b4fec80663324d0001c821bc80072063174003c0907f0b0000248230092901100003480123004a8001808009c7035eb8805e,
  0x50bd800cc1625c0002a0bb7e83000004801808040eb0006d480541fda140052502110004208012d1003a5c80840804cfd00054c80b63fc54800f604a70402d0969704034608015652e70a080360b42c400b63ba96800ba339bcc00280800097082884800c0802a5f0ab8dc80440805281008aac8012106b8000641465980072080b4650001bc80da08007eb840b2080120800a97036a84806a08003a901825880189212280024313410002654034c000a08007090a6dd0802a08003ad0fefac8006080007f05c2b08048056760001e0801d8900a2fc806e0800dc90052e880480b5fa9b000008813e11ec54003a593f5800c2067474005812f6fc00e401b9cc00440800737ae56a484a8153ccc03540d962c000c155f1c003208003f10e36f08024da18f8000c08ff3a3000010804e0802af100277480460800a210047b8804a,
  0x800b5107375880020cba7c003c030bd4000c02e96c007206c620009088dc80004c0345d80128081ffcf0000b8833c0202a0014a7d0224000c080ee1900022c802e080024103acc880780803f0d01a298803e021acc00c610432001060804d2703705c8012080d06f004fb0801e27e304004e0f916800420ec09400380801c730791448144080115f0042ec803a08021b5000b2880300273a8000c3c57f000301565d0003c678d380050080033b026908806c0df7600028139950006e0804b0d003f74822c0c1f8c03f835ee2c001c6f58a40006023fb800149ec680003a0808105001b0c812c080433700045c805c0803b5f0058e480c4080094347e014802008056390038ec801c0adf34003c08029a703f78c803c0810777000bf4803608f820003808810550000508052d45cbc0012080016f00f9d88008,
  0x4fbd8000c080003b06633080440213c800ac01aeb000860801609000ae4809c08043b5011f8c800417843400180836ea10000fc806e28d73800ba08069bb00f674821407dfdc00080e26540064080033d006eac803e01b3c8024c20f81001da0aa1dc015c084a2bb00008c80187bfdac001c081aa71001a648026288e30001c0c9a080006081c6370008f48012389e68004e9a1ba4005019eb14001c0675540036080093506e2988030024f1800a217924400420811fed0024c080720800d3f001e548302126c380016027684001e080074b015990802c021c8800660f21ac0046175d4000ea0803571000a2c81800817cdd00032481e008003f11ca904803e5315b0003694aca40006080493d002eb8804004cd28001402d0d00088170e8000260800c7714c474805208004b1009510803c,
  0x800083080028d03894100a2080142f000ce48084658824009e369908001808000bf080011b0138e90024080035b008fc0800a272d240080b71f64000a09e83800f642b2d4000e0a189000e807e540055a57dbf4001608008270409e0801a081b14b0000ec807eac6d30001c0d0fc8007806cd98003c0805071000cf0807a08002b3032494804608024050009f080740803c17000ed8811a276b7400be0818df7000858800c124fe000380d6e70005417d278004201a284001c0800083034014800e0800427080049d0038510046082824d00009c806622e3d80024089d9370000f0802a29501400bc0800397004b148096087b0cb00002880cc08367eb0001c0801c0800509080089b003679003e59a6a402d00817ab9002a6482264757a001ee04576c001608a6d8003c0965a0000c04dda8001e134484002a5c01d800620806fb5010f1c8046,
  0x80cfb5008cc880040801ba7064b60804e0718d40192080033b978720812c080364f01396880f808aac4d0000b8801007d8c80122113dbc000a02892000380b831000120800f4f000f5c806c080026b5c2a248018080676f0018bc8054080ac1b000224845008006cd002f5c807608028df00357080e408023f912dcf880500806d390004e8807e528b6c0040a4dbc4000602b1a00042176574000c4e777c00020a5b000036186ed4001009999af00000c80c8080d45f000aac8024b3d47c0028035f34006608080ad005880801e34aab400020218c0000672601402b60ad05800ea0801e2f02a09c82ca08017f5025b60815e07e314004208004452622e080160877bc00440800de704652c8048588bbc0052140508006c2d79e0005008018c1048940803c55c508008239b46c000808cd43f0000348070080045d09ae84808a,
  0x80094f0023c4808a0803145002d788350080141b1aaed8802e081dce10001d48032083027b000058807e1fd18c021408105850026c4802604c5b8001208005030183ac800a081514f0007e080180291f000ba080266f00fc5480728c74f800122bcb54004a0802b550057a0807861859000221a037c000e83393000dcdd5488005c080275f00292081a42dae9801e608006410039bc803a08136bd002868800cdce9c000cc5624e800e63150a4001e05cd200064052668002639dfc400b20800b5d02d7f880cc0800d8b00b670803c0801229128238804e08086ef001e6c8006080010d035eb08014080c66500063880040800a13006e4080480800223008c1080441eb84800460790ec002a0801dc5070188805a156384019e09aea8000c081039f0012c08170569ea000040802eb1000e288096080158f090aa4800810000290800049148ffd004e0800449006800800c,
  0x2e2a44000c8633940150080871f00030c8188080c93700014c81aa2453c000460804369020ba480f208000ad03917081920812bed0031b480160800053080009d039001002cb1e228002e08006cd2a7e24803608009350051608258084e1e5000090816e0812c5300059480060875d670000788008854fd800100a9ff8002c025640006001ba0000100992a0008c09e4f8003647c09c003a0813b11003dc8802608004e1080062b006645008403bb1c001c0800abd0131648026080263f0013f081f60808639009f24802c02e90c003a083499700037883900800239009ca880149f7ed0002e3cf99c0062990b90009c08006a30299088006023f14032403c8e400f603c8480040080152b00190880240800281005cd0801408002510d7a2880180f93280004292ad0003608072fd000d2c801a081375100103080460800161013a048006080518900f138800e08004b10be7248040,
  0x81c40f000cdc82ee36c178010c080034700507080025414e400060800065c9c5c0801c06cc1800060800071080007f0a2b4d00300802f6f00126c80240800097080028304c2cd000e185698000601a47c00460800f4d0149a080360800bf500c30c804e08005b3138918801808000fb08001cf0571690008a7a688007e01c7fc00102f229c011c24763403f6080060d00339881ba20d9fc00300821940024080c77f005784805c089623300008c80220af20000065cc7cc008c08003f503cf64802808062a500056481920804b0d002688800808014e309b848803c081a2730000a0801608008a51c3b248014022e7c003408270430000fc8012080006504c800806c10cdb80054080007105dd80808c080e869000658804208153910003ac801203f8c0003c0b1ef8000c08042cb00b810807c100001f080007f083c89005a0802903000da4806c08001a527b4cc804408099290002bc80de0f55b8003a08000d308001fd0128f5000c,
  0x34ae4000a080010703739880080800c9d005b4881c801a738000a34e21c0042080a6ff0063608002085dacd000044801008026150a098c800c08ec27900003c809e23dc08002e14b074009006e40c003e184430000a0837fe70004748032080266f001658802a02b4540006080bf89004a48804c02ec80003801a95000720805efd008fa48024234574001e0808003011558806415a4a0021208030cb0018ec8586077fd000600801aad002df080441874f8002a308fa4003008035330011fc805408041930003c480300886e4000a0552a8008486abd0001a08013d9058394803c0805d1900197c80360531b80028aef6a8004808000df09f258800e08003f1040334809c0f44bc00544bc04c00049e372400600808e1500069c80480800377390f6c801e080030501f9c880e00800709aa1ef88114031e20036410a958010a,
  0x652f8008a08015c50030fc80980800107032e54800a182b50008c0633680046080042d0083c48020080addb0001b480181e820c00a60a941002d80800fad004c6081421a5bb400060800011127d7080201f1930001c080005308002093f13090002028214000a6735c000560800ce32a0efc80280800a390158f483020800d8b0367c0816008008830906008026080fc7300043c800408098a7000444801a080013705667880720800c610076e48012080240b0009b0809a32ec5c002606eef00064044f88002406f1e0003c2be3a800660803dc90048e4801408d4f4100001480340b5ddc001a0800e7500a648802408016ed00209080041c5618003808024f7000b3881660994ef900000c80263e300001a208021fb0962648068080aa1700144482f865d7d4001408369d10000bc84bc0813bbf000214807206bf38000401aa300006228f24004818aac40014,
  0x800df3047c84801601ee70006c0f46c803d408029c303e5308436081b4cd00051c809638a5e8006e053a2c00402f403c00140800b1b00929c803408000c143179c806e0814cdd001a308018080058102c3e08034080671f000258807a08017410040048042080087102858080182f01b000640812f050015a8803008010af00e718803c08221330002d0802a0858d410000cc80300806079014c94802008021a103c784800a080602f003f78801a0930b0700001c80060b0828000a0431dc00440801feb0014e4801e0ebb10000a12950400aa08000a301a198801e536dd4015c080206303526484c608011591980a880388a4168011e263cc4001e0780c0000621cbf400480234e40026057238000a080058f58992c80080800a9300749c805a4b1300018606b7f40004056904000c08134ff0007d4800608000a304c60880960841b210001a480021125680028,
  0xba3c7c003408137c50012e4801a0800503017488801e080044301df6c8018057f34001c08022630df674801e08007bb44a9a8802c08011270ff4708004051318008401b8a0002a3777b400440d6dbc000a08001a313fbf08026528254001808007c3dc8974804c080663100075c802c0801c8100283480780a5a0c018403db6c000e372d10007e0801b2f000e748018080f11500344c800a73ba500044cb3e58003a0331bc07700802da100088c800408089b301001480380801c33143dc4800a01aad800780800935b674f8805608047b10130c4804025b93c00183fff3c002a0807295007f088008080811d001b288010080ed07000df8801e4322dc008c0d94440042080159b0a9f60801e04360c0012517c40002e08003c70075b48036028c38005a08005e7005004800206eb40009a1467e4000e050bd0002808047fb008d608002,
  0x8012fd001a608094067cc800360806971004cec803005c5a400420f62880038080772d000c68801c08000fb44e5c0802a0800da30042fc804404d4c400f60210f800520e0664000c08007550439d482e2081b12100043881e00810e8b000348801e0802861079d4c807a0f2678000c080138b047c50800401a358001e11820c006e08000611f2b90805e6bf91c008403af14006e0801d530021b0803c046568004008001f7ada768803206c4cc000a080430701a340815e081224d0013348282080008901ea00806612f6bc007e08037f700149880840581b0000a08005930047f48066080597b000ab080321f69c400a6080e453001320800e509ee400e208000a3036540810a080013731371482081290b40006080038b004dd0802c0805179017a38801c463800003ccf94f8008ac5879400780b6814000e0809299000aa8843608035b7012984829c,
  0x30ee8005486b89000b6082f4250003d4805a080062b08007610028f101ba01c134041c0808281000254800a0800b990141f08054085e5ef000108800610d2bc006c080e681000d7480480225cc003c08000832781e480b408a81c000808053ff00e974803008002e71ca584809608000670ea8a8800c080364f0056c0804c22a508000e1a65240042291fc8008201e624006e0a1981b00000881443fbd20001c044e08001ec6f8f400a8080cbd7004ecc801808004690693b481be08092f3002290800608046d500765480120801421035900801008001750262e0801e08080ff00063c825a05717003f0080164f03a0d08066080100320bfac8018080102101325c80a0b7ac5c001202c67000384de34000340802b7b003f4880981ec068005281fe7c006c081b57d00084c8030080235312e184800e22b83000420803d1b008944802810926c001408005e70347ec802a,
  0x85488000e0803c6b002f54800c024dc4002874b8b4000208a2f47000020800a08009590629dc80bc2d404c001e080016708001df089f0900580800d55443268812204434402d40466d400600722ac003ed69e8000168dcccc0020b42edc004c080029300bd24807a080040906a5c8849c08010030079b0809e0802275002e7c803a0802225000720802c7d3e8800160816f9f000414806e130b40000608000610a26ac8028156c9c00181e6f9c009e0800eb96523e8801c080baa3001a40807a080004308005cb04998500a24f1c78007e080050b0bb60c802208046810013f88030078af8000c036b70004216f6d40048080006d02229c80e608009050734508016080121f00222c8014080051115f26c805e105060003603db3c001a08005b303a7c08042080223901af8c803c18e5dc001c3b08a4004e03129000fc300d3800aa080f6eb0058948016,
  0x80033701c308806808010af00af48804e080061f0dc92480040801069014a0c800e0801ee300a1488082080001708001373bd5dd011c08003a910e67481842361e4009808001a308002f5021ac500120d19c0003a558bac0002ae24c8004008004450b9d7880ae080088341852481580805c39000b4484660804c21000630805a094434002a080026b009fd8803c081b5d70000f080a208006f70e27f4800208057a900059880460e3f4c000e080061705f38080245ba5e800607005580028081916b00016880322ac68c000408000619d695c80680870a4005a0800b150cfd4881000800833020bf88032082ad3300070c809c5fd3a40190080009d094e6c8026080062f1afe108024080032908a2d880100808dad00142880980805243010b288030080139d0241a880640801a35000a50802a0806713000d4480480801b3703806484b8488984009470eb94000c02a35400381d22bc005263d5a8006e080363101f7fc8022,
  0x26833400420ec9c000a00ec100005408053ab0003a880140801597000d3080462420c401c2080223900132085780800c0b002ab08024080210d001da880162fda8c006c02bc2c0002080023928f820801e082182300094c807c08016970662f480245326a4000c1dddbc00620800851260f48803a39c5ac002015ee24003a083943300012080560800dab00b34480ea080e6530002e080060658ac004e07cb58001001c93800c2080041926f774800a0861831000180801a082453900128c800a0801b9d00e3b880180800fa10116b880140800b6f003da080160801a9300f77480ae08026f5017658886608d5440006080139101b280800a080011900d884810417f4ec00041765a400560801951015050801008000652f3eb0803c080005308007510403f9007a039e14000a0803dbb0005d080141db1f8006408007b5110be0801e033b64003208000972e8680800a0804969006eac8042,
  0x80445300bbbc804a083fb1d0001a0802e641e8c0054919734003008023d50194dc80086c785c02b208009c70a27d8803a647b4400020275b0000a0dbbdc002a08095ad00b32880120800aab018a74803604306800084e85580034505920004e01acdc00140864f8b0001fc801602f0100006069ce400260fc9e800600c4dc8009c0801db70092e0803c0801d41194c68809a0d365c005048d324006008d043900008c81ae0802429034788808601ef4404b0150f34002e080020b0bfe50800c080a3550007c8800c0800347482ac0803609a464000c080201b0008ac801208019c702e78880840f96f000207ffbd000e834ea800006080005302f97c805c6fc4dc004e08055f30006e0801c09b0e800540803661007a4081700939e00072124edc0088080507703c99c80aa08016d901d8588004971c700026,
  0x803a5b001c208050624580000c0800a6f0026c8801e9c9cc4001264e218000ab2ab74002a0fe8e000500806989006100800a953004005c0801a89030be48028080163901b6e4803008003a910cc448014081e149000cdc800a0803c710069d880020807705002584811e0b8f38009808a6c790000b88024080a7c9000490800602e904018404b33c034a08014992a8f98809a080064100849c817c080062b115bbc8046080762d0054f080140801697012748801608000c71ad6b48002b10778003c1704e00024088456f00008880220e58cc003c0801229003e048140757f9400f6080a6bb000ef08088080b21500036080180805d470251d0803808018d1027ac0807e0802b270472ac806608006f7080089f002d8900160852f270001bc804208059b10028c880a40509800046080421f0007748038024644000c0806e030015c4831e080a86d00023082dc01d9d80172202284001e083a71b0000488012,
  0x803b5f01f0d4804808415f3000144819a08266f500024880300836f77000238800a34d37c004e080028d00d908802617f504005e080040f0bd4b080380965d5d000020804c08032770016c880184806a800140806ac10160708042881eb40010230424000808026050010e480400fbf94000c080635f0006248108080e02d00537c8158080a8b500052c81020803761000be08004080074b013ab880122fda440254c164a402522d18e801c80800655038f488084082bd2900037081540800029075eb880e434d220002408009a3055f688090080028108ddc8803c080425b04d4c080060848c3b00018c8012080009508000f10355510002071644009c06a9dc00160800013080009726d43900304d36b80096033b940020080032b00d7e48006990c700016080052f008e44802a0807741000c90806608032350085ec802cac8bfc0024081d0590001b481ae0800f4700e238815eabd8a402f2065c280264,
  0x66b0e8012008035dd00076880c0081b1c900052880622ed144001e080026582c4f880a005ddc800320800175080046302a58501ba0d1c40001208003f1042264802c04e52c00102cc4cc005a111210003882498000040803b39002538801803bb98003205de24021c029e94001c080061700362480ae27fbe800a40679f0039a0812d6f00227480260806c2b0053308016080c0ef00029480541123a4001a2941b80070132b2800420808ca7000b948068084502f00037480060800dff0e0138806602d26c001e080075502f3008034080094d004ab88066080138b219c0c80d208e3d6500004880a4025a2000d60ca7dc0042082b81f0008d080909193b0006e080290303136481860800de5040408802e08017b31583dc80180da40c00380800b9901e19c802201d868005004809800060801c4f04681c81380a526c01c20800959006428826e,
  0x8860500036082243f000324800804b49c003a1ad5a0000608221450001bc80080800517010c4c802e08000ef037218800c0d6650000c026448005a1f1934002402f8ec0090082f48f00033c8024087d14100014480e04ab40c00b40802335000a0480340b2adc003808bd93b00006481061139b800200808f1d0098c8858212d82c0036365ca800840808357005d7080160835a0100024c805a349dd0003e087ced700009480280800d8b01602c8012080184d1630808012724c14003008030550162cc802c0807207000fc48046104f88002401daf0000c01e528004e0aa79c0020081f2f50005b48016069f9000aa0d45fc00e26dbd680006b0625c009008000b308001b103dd7d0192047748019a080158301e88483b80823029000aec80200946dc001e080011508001c103db9900181f26080040080016702a588801a08038ff004afc8016,
  0x84fbc50002408002080074f2cde2c800a2e0ab8000e073894001208038d7051d18803008006c5007fa8807208011ef008b3c803008022bd02a70c802e1d392800060805003003c54808c2f221c005e08005db0228188060627d0800d805e128002c3de5c0004004b9c00002423664001208360610000e8801808006fbb99618802a0811d65000524807e399f6800180801f9d034b0880420b36b400a21148e0002a0802e9702cc14856a07c9e80144340ab0005e0318cc002a01de20004805dc300020807f10005e021a74000c08021e90124bc802a0803aa90151c8805a5ca204000c0809bb70053dc800e02ef0000820807d4d019224804218ed78001a080159712082c80228c1f00002624544c001c08006f70cdc44803cb8437c00a24647c0000208004eb27add48028889404001e029f700090,
  0x3aa6ac00120800293032e388044034e5001009cf8700060559a10002608008270095148006a66898003c084a549000040800a02919c00240802f7d00396c8002354520001652d81400080f643400160e863800440810993002db080a02a5730008a080068312ab2480e40804f7500168c80560306080150069d48016c0802ce9002730809674955c03387f73fc001829ed3c006a080082101647082540808f690024e880120806bbf002b1c80120802c390008208018080610900db5080041508e80042080113905a69c804408003d7195a34800a06f55800562e97a400480800167017c14801e0803ebf00901080280800d2b009d80809008002bd086ee0803802a8f0000a080094300b2d480de080025708002b3042ba107800805d67001ce082220800f470143dc800c0209f400020e91400048b66050004e26c1640012080025100b9f08058,
  0x800ae701930880060a3d940018080026907d484800c080024b95561480800264d400fa0871cab00006082905abfc0009c08000b3080017513cec9008ecba8c400020816f93000368806408183250001208024c3c558000204640c005208205b5001350805a0800071051c248062080102100261880e20b1edc02000d5ee400660802acd085fd88070256e78000825097800060c8d2c0034080016101a5a480fe0b04980126613cb4021c080058f37b84480880800565003dd4803c0997bc001e080727f004f80806001cd40000e08fc7550000348022035e20001e25518c00487e9b7c003e080848000c0802dd3099500805808001c9080035b026cd100060801d7d0e28fc8024c6956400e40807b5501158c81043ede5c00f0605bac0418633abc00320d6b2800940800419826f50823cb2b5d80004d5df5000869803ec0004,
  0x306c3001040856efd000298802a1c132c023812f984001a085a3000340800419017a48800e080067f058c848358b9553c00800800eed001ccc81120210d802ae048034001e0814545001a608016037884000c08298c300050480240800175080033501203d002a10000137e3d80805c08004eb08b04880121a9e4c002a0801bd70077f08034b463480018629a1800a472d610003c22adc80016080019908004b101e9cd00bc08013df115f9c80160809c5f0013988008b608b8004e09b08c0094081132700095480600801b7f04c47c80f6026e08000208005fb006334806007591c00d6a062d8021804b808009008021e50243f882b848ffe8001802fee8004208001df14e01c8082118a4000a20800827012bc480020b51dbb000008801608002b308409c807801e9e4001a080003d08000c10926a90048393278002e080b9dd000aec810a0898bff0000688040,
  0x6fb83c0036241fa00010080020b08002a500d5c1001869b730003808037070006e0804008002a104ff2080140812889000728809c0800d2d002e408048081649b0002b0840c061608010a08034ff012e748040098f7c0176082c0170001a8800a083efe700014480200803e87004304801831222c002e03904800320c15dc00be2d3eb8003c097560002602ed14004802c974001c080028d010cbc803e2ea710001c08003010800427009829019a0821ed70002ec80100838a8900032480b621d4c8002801c6380080c19b080004081c06d00180080d40800e57005f48814408003fd0168d084740800463020d98800608003c7056c9c804c080d0810003848066081294300088880020d0fe4006c287434000c0804d27002b94805802a0fc000603aff8001a4104bc00280802851001cec80720800e2f00d0e0805a080159100b79c802c1102e400761d73d8000c,
  0xd3d688004208095cf004014800e08019510072c88046dd1dec0030080004708008e103de3d00d40813ea10000f4823208458f5000450804413160800c60803e33006284808a083a51f00038881cc06a2f0033e080598900205c80060801edd003698803a034c4400aa080033b0757c0805808003973ca410803c0801f85079ba8807208002f9012c6c8006080a907003b88800e21fd4c0036d1dce0000a08013270291fc800e0803d1b005770801e0800161022a6c80522693d0025802f8e0027208015c500ab7c800c814c4c001cbbcd1c004e0756f000980809991002120803008a612d00008083c66bd8cc00c4080066500a71c8002085d22f00005880300811cc5002be8801208257a700086c8054080b30900016c802e0801b4f0751e080540453d8001e080025f01350c8030127bcc0014052094002a0ef360001c46a118002602295400181e4384008208004811382b8818e,
  0x80077305f88882e808007ed07da88802e0263dc001e0801381016950800808001370db3e080060be28d7000004802808004430179348180081b90d000b64801e08001152115a881321edecc02c60802b270006e8801803cf9800460801b2300d0ec800c080004308000add31b2d003c69d0a4000608094090029408030080e197003120802c666b7800480800be1002a6880cc0801d4b0ae9e08066080021dcef11c800c01cf9c001608059db0094b0801e25a3f4004a5a1600005416346800ac08001b702e800815e06623c02560800f07008c88800c08029a1001f80801a08011450c1e94805408004198a25e4808224cf600018086e4a3000030801e06b664002008001af0261ec808a080f02f005120807c,
]

theorem S0 : RSFrame.seg 52999669000000 52999669997840 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504511541114141555514451555555514511555554451455551455511555544551555514415115514554554555554515455514550454415555515455155541555555555554555055555555555555555455455555551554515555555455514555451515515455555555555551555555555515555555555555555455555554451555555555455451555555555555555555551555155455414554555115455555555555555555455554554555555555555555555551551551555551555515451555555544551555555555555555555555555451555555555555555555555555555555554555555555555555551555555555555555455555555555455555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999668991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52999669000000 52999670000000 52999669997840 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504511541114141555514451555555514511555554451455551455511555544551555514415115514554554555554515455514550454415555515455155541555555555554555055555555555555555455455555551554515555555455514555451515515455555555555551555555555515555555555555555455555554451555555555455451555555555555555555551555155455414554555115455555555555555555455554554555555555555555555551551551555551555515451555555544551555555555555555555555555451555555555555555555555555555555554555555555555555551555555555555555455555555555455555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999669 * 1000000 ≤ n → n < 52999670 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999669000000 52999668991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999669 <= b) (hhi : b < 52999670) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999669 52999670 RSData.cov b hb hlo hhi
