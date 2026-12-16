-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999811
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:34.521291+00:00
-- url     : https://prove2.me/submissions/ed3c54c6-2708-4f5f-b728-7080e1ae9b55

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999811. Every even n in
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
  0x7956c010a0822a6b0001a8804003b83802b408058a9000910801652a67c0020069074003608038e30058d88036c2de0c00280806629007dc4804e08002593426008014061918008202bb9c004e0804135003558807208004695b0ee480560331780022074d6c000608be1c50000188020026098000a0801c8b0afd34802c05011c005408002816e96848084025bd4038e080d2830032a08044080207d0019a885221e091c006004feec0018026b0c000606a94800660801d1b1558c4806c1583fc004208003c70114b0801c080012508003fd0114a9000608bef6d000024800c08002a5039d8c80089f43dc0040080453100093c8014080cdc1003dc4801c08bfd4300003c80300ace3c00a20800035173400807215c15c0006149d30001e0d3a0400140801c4f0116d4801696ee800038bc2d30000a080122b00591c801a1cf3781628,
  0x2a038000a19e234030c43f0d400600800aab00ecf48050080594d005e9c802a0862edb000268806608182b70015ac804c08001f325cca4814a08003590e916080480800da3005bb080200631300030034e50001e080013d73ce4c8070104c04004e212a4801160a10a403ca47ddf800020c2974000c75984400360800f25004630802e08184fd0000cc80740804bb3001874804e08008053f3e9080fa0f851400680536e401140811aaf000214809c0832a790000ac804e0829e8b0000b080660801a6900119c80720814ecf00322080a61d2f14001e08045bb00055880360811525001c8c807208029470230e880120f4e0c00300808fb300da6480240552cc0006019f5000780804a230297c0804e080a21300024c800e0805d190002d8810608000df1fa48481d60a17b350000108292412bcc01a008036bb00e5cc80460807c810002a0800275380c003608119a5003bf08022,
  0x5a08ac009e08033d3000a408180080068300d6c080b2dba4ac014441817c007e0c0fa8002c08223c3000100801e1f1d4400240800dc7003b2480820802a8b029298809008007f700bf5880180351a8007a1c468400ac093bdc00da080066500f118803c0800137087370807c08011a700b6b8803c080001d17a6c0815213f3fc00d8080343700178c805a0837bcb0000b8806492c190003869f200001c0800089023fb880240800bfb05f58080321ecd04000c86ba3c00fa02d69000e008065390071b081b42c503802a64a2a94001803270c0038083785b0003948070085ba4d00003c8044bf07bc00060270c8004665c51402220891fa300007880e00811d11000d28804e066cd4007808e0eab00005c80700245640014ccb23c0006637ce800300804d6b01ee688004082a02500021080200a45401000010800a5221d40032,
  0x832b370000f4801608002c501038080780821e450000908032054dfc02a408009d9044a0c826c049bc400040dff440012080011b075a20809c08395ed000108801e0847ca50003b480060803c6500066080080801271005f90806c6c333800300802e5b000cc8804609e50dd00000c800c0ac1ac000e0818a5d00033880240841be10000508066081345d00072480340b946c00544c6e3c0236080101f00740881e40c4200001e8a36b4002c1516c4003a12b44800541d0eb00230080f1d5001bb0801c0cd4e800561a9b6400340800067049b2480322293400072080169f046b5c81980805a13023d04800a0bb84802360801b410a74c4819608000e5120780804208057e5029004808c080ceb700265c805208011ab00cfc081a044f30000280ce3d000720803f6504b5948008081f555000fdc800408084400384f72fc002a0800af1a140b0801c0800be9022128801e,
  0x86bdd30000b4802a08000df0381d88138a47588020605a07c0010080be75001b9c802a0800821425298814c047b90008408014b100422883520471b40036072e28005002e3a800043adf700042085eb400fe02d3d0004808028f7012440800a080d28900011480081708340064be7214003e0806ff500159880760804c07001314801a0800cb3103898802a081ebed000334810c0801c55001e24800282a578000c01fcf0000a086038b00024c800608003ad3bd45080de08004b102b14c8140082ba690001cc80ac61c7c400140f5bfc001208002d720b070807008120a9000cf080aa01caa4030a08098c300052880c80d7c08002808009490044e880140712a00012048f7400ba080799100042881fe01cacc013c01cd04001808046cf000d44803008002090b52cc801e4a7258000804db4800040804c550256b0802c0867c80036,
  0x80a5c1005e2c801e08027e304498880f20427b40180080509f00d7e4802434e2ec001808044bd04e10480240e23ac000ab34a500050080ff0d0037d08010c2fd30004e080aee500183c8006666a68001e0800dcd003d448038086096b000104813eb878000028248a30002c0828c9f00012880820800ed536a94480060611b8002408006cd079200803c08000f15195e8807e05157c00300e0634025407d8b401c208001c1272c0083a839977000040803cb5000dc8803c080004f0bb41080560801b4701124c801c45470400060802821028ec0802c020cc800340802cff00078080d40800e7d04c4f88052230f4c001808006850494ac80420817113000180801a03839c0066bde680000a0834eaf00005480563670c0001008007cd1b64208032084dba90002a4801008004930032dc803035793c00860805c290031708060080dd230007f080240f8018011e,
  0x2c0cc0010080006d117b648008cbdf440024c2874400ba0af2d000780803ab7000c8081cc01b82800da0803f0b00095c802208009ad00ba308656080098f018f8c80100807e71001194802a08001b173f590806c09382800027930fc000a080022d024a208006833b5c001a080bb5b003560804c065b0800141eb4a0000408055fd004488806c080a3b70003008060025740009c0802f1100ad28804e02c58c00da296be800181ae47800820f8e74005008481a500031c810c097f81500000c80080802da10017fc803c5b82a4001c0806e170159cc805c1a109400be5bb73800780840f7f000258800825dc98000c08004bd012340800c0801ad7005138804e0800e1d6e821480520803463002f88800803fd1800120800ddb0089ec81540803cd10005f480cc080157d00255c83e6376108000c0801fbb024e308012028f64001869a624001c,
  0x801d63000c4c800408032c90083ac80120800be1129fa880a4101650027a08352df0002f484643addd4008a081c2a3000140800c39b93800060802ccb00abec805a080678000c080af9f00235080c6105574002401f63c000a0803d97004db880864888c4011208040b10008b8802a080d20d0013a480605b55f4000ed5f6f80010080030508006d90061f9008408001eb07b7e08012047784005008053ff00896c809abc401800ae08010e7000d8c803c0800653006b64808c10b8cc014e080249b010aa080aa0305cc066a080064d00e3e880140801d1b000c10804008016f7256fb0807830c8a0005004be80000a080163903255c804a08033790036e8801c08006830090608014080099b008818801208003d101ae84805a105ce0001e080036d25bf94801608ada0d000078800e04102c0022525b280068080026919a3c880060801ea10009ac802a058048008e7391940098,
  0x64f140168411a2c018010ed4400f60800b651073b880c00800cf7023cb88044081708d00046080180801253037210804208064c1006b6c801208034ff039b78802249928400c008002d7019ac4804a0805135011ab0801e0803ff10039f480b4080006b226c348018b9cd04004ea74b80009a02271c00b00801e4f06a43c80c0265a24001e194a50006609c3d400100c5ae4005047746c005810e6e4000c08070f900ca4480082d5f4400106fb9dc005402d35400920802b4f01d36080c60810a6f00154c860a0348c0002415dd8800680aabe800060825b050000bc80946e9bd400ba0f5e80014a205eb4003201d9a8000a04b3e4000c08021730105cc8044080229100737c802a08009a900758080224402d4001e08003ad01f2008008042b900048080059f45422080367e362c005a025ac0001e,
  0x812e7700132080140800955002ba8801008001cf007ff880fc08000710542a0806e2209f40142080864d000d80808c0802a6b001a98809a103e3c019a030a000178080018d016e30804a03218c002a849568001c0bf2500060080c49100033080ea080be7f00861c800e057dc00064a24008009c080085917e2c0828208015370304bc8020084dcd7000184804e0800cf100e06080220800ce30153e4805608011152a7330803c0898a7f000028802a080044300ee64809408004193c8a0c808603937002f20800fe900165c81a619334000460d7f64001402272c002a1ce298004c080191501506080f208009f586598480485a6f64002a080144d005108802e1a8434006c04c0bc008c080038f16a35c801e080082300359080166994d4003e0804847000dd8812c029930002e08001a30f65c480c2080444500d9f0806a027c6c002a08017b9000e88804408000650800833039041026e,
  0x802f75000ca88050d2c5080004080045d185c1080427fe57c00c208030a3001b98822c08000491fc2f0802a080152934728c81b004b06c0104036e54004c0801e2b0015cc8014080619d01336c8034080062b22283480140801693106f7c807808004550067cc80462badd80060080024b2c581880b0051f08003c08116950012508054080151100167881260805dc70077a4827c081378d000464800a0803457002010800c38a7980018080059503d938809643a84401620901f800c2080094d776824802a9e2ae00088582870004a6fe02401a2080857b00c9a881be080064703346c80220801e070063a8801a59ef6c003403186c006c0ef5a400b60819093001d3880760800b23002c7c80fc1f1ea40062108ad0002a08006d90789c480c00802795020dd480460802e19004890810411a6680070083f45b000108810a104ec4002274e530007408016e50768688004,
  0xa0d64900000c80080807a57009d6c80460800f4f2157008062088a9c034c0803e41010764824208032c900122081180800ffb003930808601ea1c00300839563000194800a020b5000023fafcc00068cbea0003a086e47d000024801e291f900018480d8000a81dae700090096b10008c080157f010418802208007cf010c2c80a408070a5003ea4801c080071f6afc5c804e080017f0269e8800609c264002c1f38dc0040084005700036c81fa081d3cf000c4082160802345000b248486817d3800ae264f4c000a08023f9000888804489a1f000100800061080007fb31ed1001e31f5b4002015b15c001608008a50054a88080951c58002836b118009682c6d4001e080070904b4b08086207a84001c3f792c003c02df6c00261a0158002202dd2c009008016d3003e64822a35db50000a0239ac000c81b61c0006,
  0x34bd8003c855d5000060807cf7000bac802403332400260800115026d708004080095545847880420319440036080b81900b0e88006080222b0361bc80060800de70854408056081ec730001cc805e305ec800800809d3d000e0880280804b31002958802a360abc000e529d68003c022ee000400314a0006008a120003c0801db7000f18803601e7140110081938b000404800608009590d74b080160801c45013a7c806034e9cc00c80800a8500271c80360803001062018837c0802f27006cf081b20804fdb0015c481860840639000100800c0801271011c38805808195ef001c3880960801475197c048024082a8390009fc800674173800023173b4007608008e10306d8804e601aac000604eba000180800d3d546cf080b6080030102a9f4800a080268f004290805c080a18700063880ca0ad66400ce0d3ec8005408002330561a080ea095c24005416f4140064,
  0x86300400320274b8002e49dd0c00320800e8f00bb48807808172e7000c388016080a80b00c6fc800eaceaa000120af88c001e0816a770004c0801e08004ff005b9c805203a9e0000608002651dc25c80aa9b2a80004692214c001409095cb000014800c08009f500236c80420803c2900817080640800593026d78808c0687b006f00800a9f00667080041703580066034bfc00180802ed300a02c801a08029210007a8806616273c000c20ab540064647f64000802663c00be080050b0d95008084080cdd90002e8803208016eb000a94801208008f501a0b08006031e94002e56cbc80018029ef8003c084d2cd0003608074d0494800100800b11003318800c0ae8400030475fe0002c096d580198671318076e4ad28c009609c7d00030c36eb0001c0800049080004f0c1729003e0807e550011ec804c0816bcb002dcc801e,
  0x5d990003c0801a3f19bfa8800c01ad60004a0fd6b40006080007f69910080fa0b2a34005c6f36ac0034080073700285c80060806a8d002ee0802a081341d00237c8038080047f26eb2c8046053790006829b3c000280802fdd0012f084bc09a75800260800aed0ecf44801c546564013e149c28002a06ab6c000202c320003008028db001f40802a0805989004e14804c01e8f401d0080042db1fb74801e06d5c8000c4192a00010da19c0002a08001a302aec4808a067188004a081231900412480f6080009508000fb98d1b90030085de810000b88024c3b2d000401d2fb000380af340001008000a308000ef1be221001410a7e800b437efb00040064a100050080549101c5b0851408527210002b8801a082d461000154801808f8b4004e080089f00b638802a080726700036480284a835c0012080521900090081b60802285000744800c,
  0x5cb2c003c080a331000f248032080099b8ee5c88076095e8b500000c80080813bc10031c4804608001010800137076201000c08425bf0004f8801e0cbe8c0056047300004208003b9014f848090080205110559c8024279be40046038898011408023ef003de0810408024f50070a880840960edf000010813c708df80552080f977002db480da080035b01e9808006080264b00095c800a080003b0acc20804408060370059988016080e1770020c4800e6b89f0002259ea04001e655ad00038080175d0054e0800c06e0c800900819e89001238803a1451ac000241a670005a74c53c00460800985093db0800608007ed46ad0c80e61d6f78008208002f901505480501699b4005402e2a400460800943032700803c060198006e10558c066c05f25400aeaaaaa8004e080008311137c801c65b4dc003e08009c729d80880223f45fc014008112b7000bec809a,
  0x801369023ed080be252b04001e04fff8005a9da394001a0e3630005e0967aa700000c80260800b5d355048806c08001850b2310803c0b70880052084b8b90001a481e0081aeab001af480140f5bcc01d866d074006e07c0a002c2037d6402ee08000670800139049ec1003203b32c000c1000043228e2c80180800419035fcc80060ebca8003c02107000400800a31002430804e08001f300a14c801a01fdc000243f657800460803001044424804201c90800500806631000668801e08004a306a7d4805a0884d7b0000c8802a28619c00300801279001504801c5da8e40038082295100010c80460800821003150804a026894017408011ef006bbc80281494fc0072b13fc0000e08053810005cc802e567eb8055a0805c05000484803a080fde5001b608008080098901da10801e08008a500ae748004083283f00057c806e056330003651ac040010,
  0x80163d05dcc4800c080043f02a18480300800287421d84808e08825cb00007880b4080303b00ad708008084e800024080013901977880100807eeb0029b88026dab61c001e44a17005c4082a485000bc8802e16f9a4003c080d6430003fc805c01b3bc002e08001b131ff2080420800f43008ea480540800af101ead480d401fc0c009001af6c012c080186700b984804009288c007208000e536c5d08026080024b0814fc800cda8154003a089a6a30000788012080855d00d7c480980281540046080012508001eb13c249001e07c0740032a0296800040807aed0010b0805406d96800b4080139f002700802ab0edac004834dea4006e24a9c0008a0802b270019b4803c56390c009a08007d3036a8081500803f3d00d02081f20800125080059901e685018c0a7238f00000c80380805ddd0113b4802a72f020000c080094d01160880061125740016080041b004d70803e08d6a0f00002c8012,
  0x68dbf4016239ca80000c08046090085988044081a23d0004a0800408022e1003528801408003d1015a30807808000b3067240806608003fd01139c800608095f9006608803a1274dc00320a16383000010803c080ae05006c8880160800c9500576c8008080d16b00019c802a1422380028080637700025880863f520c006a080050900949881b6080491f0005c482ac0800b2911ea3483fc0296ac001a0804ccd0004a8803c080015d08001cd14a49100180214c0003a08005ab6105e4805a080085d14d318800208019450c80d4800a89790000ba08093f7007f8c803e0800503007210801c2689f8003ea9fa24001c0804459000f0c805c0807cd500058c803c083f5330000dc8018b50d3c00300acf7c003008b844004608007791b2448801e08001cd07146c80441a374c00160ab108005c0803b03000890801003c750006655ee34007808321fb0000b480f0080000d565b6c8014080430f00107c8030,
  0x82fa9d00008480500809f2f00c3f4831008016af14235c80c80809043008614817839c8dc00060823dcd0000f0800e0800ce30290b48012bcc45000120b055400540207a400b202b74000480300f00024080063d0025f880122df87c004808004c1b9a4ec8008080136d087b0c802832a8f400ec08f4a6300003480184e1b74003c080143301853c828e01d7380142081fc2700008481b6021df8004e4f700400120b9598000e0812f770017bc8030080b993000154817e2cf8b00236c9355c002a080d469000cd0800404f278008c054d7000040803c6b04add8804a0dea04002a0802c17003640800608806d500017c808a3f2260006408122e7002718803e0c5d14002808016e500201c8020082c1950001dc803c109afc0030080045510aa7c801616be88006c9fef70008c08f13804e4080a7150001b0804e085cda70001a48018,
  0x8002e7059ba48006074370008c0c2af8014808b1aff000018804e37878c00360c270000260808f650001fc801008053ff000444804808324df00012c8008a73b640066080082304f17880180677f8004601fe9c001ed65ed0005608005bf003b9c8076bc836801880803bd10005c880761f6f2c001a5da1c8005a021274000a611ee005ea02cd2c0072468158013208020ab01e044804208022b7001a008046080085d03af1480420856b000264a7f74002a0800dd50a59b0801c08009d907bfa88048052b48000c080017b010410805c08001c9080046300f3f9002e0a80fc004a0801c4f01724880b80803be3003618800608033c10004a48030080004f055374800c080783501a1fc8018360b3400e00839a40178880b54013808001b702880c80180800c3119940480782a63b4000868a16c00480800907016d6c802208007cd7603808042,
  0x8009eb00834080840800fd90016c880200800b1b005698800601c1740078080092b0caa4480460806e0301f3b0803291d9bc00720805d13004e28803005c128000c08b570006a08023a7031434804805628c006e0802beb000530815a08000a701fb9c809c08006a107bbdc801a08002e3561710801e1f1b340016080f421000138802008022870620a8806c0800985008b30801601ceb4008c29515c01e60801795055dc08216081e35900025c80ba080016f0314208184671f2800240578d0003c080382107ca588168081316f002298800632bd4c004801fac4001a0805689000328800c0800469005320800a0800ce532e2cc805c28ad8c001e088676b000068817408343f70000708064080011b079188810801c9680002081723d0000dc80700801e25000c848032444bf001000eb830009c0802380012264d2c003217acb0011a298b74001cba7fec0114,
  0xdab0400060b1320001360800241006564802005413c001c2fb734006e1d054000467f72bc001802cd84001e080042d18ef58806208005ab110c9c800429ee54001a0806c050002f8804e0496dc015608026ef02ad00830653b67c000a0800a6f004aa080240802a0100985880200811545000a48801c0803091040ce0806c0800f53012888801e9e99940024086222700009c81a03feecc01de69dab801280840f2b0001d880be080314505bbb48044080247d00f91c800c0801709010c04806a645e88005a08034f102abac80028e51f00006080004714bb74804009a11a900000c80066108a8001e43734c001a07ac7800400800a8106ee98801e8e07dc0090b955540038db2d9400f008196210004cc82e01453bc004208016b50017e880200803901013f28804608001c92d41c4808402975400540818d6d000abc82b2052f3802dc,
  0x8915d300002c80100800065080041b053fad001e1468b001623cf60c0102080098f003108806208045110011e4803a02fd3001760f5b4c01683b1854020a3936200010174a80006208002e3005a2c802e4819e0004e022af4007808058c1005ea480b606f45800600800407022448802a15dbd4004806d0f4003609e4951000008807c92ce20001eb03bd4000c080017f08002590580a5005608a65d30000a0802808000a3305f70804a0801ee3000784820404400c014256c190000c080560b002fe8801808066d1002a48803c08000c73c7e308048080015b3f9120805408060e9017478809c0800e87578640803603d344001808075eb001494804a08030e50223908028080010f080037101c8c1020a0800a6300e8748006bda1a0002008013ff026720800c6675e8001208157a9001484808a08003ad05cd5080b808008694d8920809e0801a7b01867c806c0800e57009d1c800408034570013a48422,
  0x80cc8b000380800603f2b40040081abeb001e84802c0fb294001804736c00481b247c002208009a9001b188036020e8c00069905a000026210ec00160cac500030702e7000780ea420020c1386b80094080732b01476080f20c6e7c9000004812a0801feb01159880485d2fe801860801ca500357c82de2b4b900024055378007c07389000200800713051a9080180801b31007ea08046109bb4003804e6ec01660800089080025701eb2900149535700016060aa40014080062f055384804808001f30098cc801208004c7008098801806b25800220800d8b1a6b1480360b75b8027208007cf21333481140fda8c0078c3febc00220800cfb001218822a0dc8bc00340800d0f85e984800608000530300c08036835f1400500ae83c002e08030d703b178804e01e624000e073a6000242dacb80006,
  0x80e98300057c810408179b900016c802e080016f00e100801e5c5c740032080096b1aad60800408001c91f12c880143338b000120800779008be4827608009f50d9460800ab46f0c0512080a1fb00020880160293dc006c30492c002c0801f1b00608c80240ca364002808000f10c0bac802a3b7a200006080010f2726c480660800527031038803c08019ab0078f0800c08034ff000468804e56c5d400180ac824000605a1e0002c08030c704ad38802e49aa0c00a808001bb072f3c801a26d03800cc0806e7501a930800a37fd64003e940c00000408020a103787880120803299002424803203b4100030c29b1000580c67200072080815f002c6480380c845b5000004802a0803e81003ef8801c08001371636808032080b32d0093ac806608000350dc37081f809475a5000020839c0533980412063204002617f168002e0310d4006c080153d06a0ec8002,
  0x800737012a98800c039720006e0809787005d1c801e109e98002e0801a6b0061d4802a0800dff169428805c08005e71f48a08082080040f00656480b6106db002ac01e3880046080f7f10001448006263d000078028e3000861fbb74000a02907000cc08327d300013880c008002e306be08803008003d700466880dea99e9c0342080a597000378803208207950013ac8010bf7504007408096d30001cc800c0800655045ff48012080161500145080043d708800329c5a340022068220000e07d354003c080606b0050d4803020245c005808037750007a480200809445001784805e90aa40001208001d3080021d00d105014c080067f00a984841eb9efc8007a2c22d4006c06aab400160804f1900555080e608001d3058e94800a8bc1d0000e08015170034f4800408000c5020c6480603bd4d4004e08e718d0000308008084464b0000a080660280cc01d8,
  0x8211c100035c8094151adc003825b49c005801b62400080925540064271014005a080232700c288800c0831c0d0001b0805c0800b5d017cf88022081562500041484b647de8801201107a80084080014b017400802408005cf002c88800e0800593012e5c803c0f518c0184083b0cb00060c80de080031d067c2080440804531000368803c0800be9001ca0808a0824e7b00076c80708138f4010208001854598b880020804c0f000f7480060d18d80006083bb1b00013c802208015bb23b008801a04f274002e70a23800320809e8f0009ec803c0c9bbc006612721001ce840e24004c08009d9001cd4806608002b3037e90806e0a891402a06ce4bc02d60800b890cd07880a0080352d005a788018320958000608001070399cc800e081908b00011080040806fa30003a880207ea3d800120fb96c0028080227f0562448054298b24000c08001b104d2bc807e,
  0x2e1e800a40800ce302c98083d602cd9c02840800bb9010e7c80c417d774003608009432fb1b8805cb3b8200018080b40b000ad0803a6d8b1c0042080a3790011b8800c080044f004ce0802c067f280004080023b00fa808006b08df4009c08005571ac46c80984267ac006c080079d01a57c8030097774006a021900002436c4c8001e080058f005ab480e0214eec007808002ab08003710126f50078034054001002b6ec00322d3958001c080078b055260801e08000e542879c80667690f8008408000e903e73080ba03a35c0024081f35d00045c802c7e779c016208008cb003488823a01cfcc001c0808eff0002948054031af4011604d48800100800d2b00178880cc08018c1000c008012100003d7b2c1c802a0800a7501cb488104080462700058080464e6c240062083119300005080b808004190330c0801401fe38006008011c5360718801e,
  0x812b6b000168805c1b7fd00012051fa400b208001b101d2988038080098900c66881a208036d1025b9c8014221c14002a080723b01545880300800b99004078801e0800f3100ad8c8012080017500a078800a051aa400360485b80146080002f10f7d480540800f29005f0c800402d084003e08005271635a080580801393012f308036678804004e08000590589f8801408001c90800a4900820100403cd6800008080019106e39081ae0787a4020608249c100075884ae1520f4000c08001851d694c800e07c0e800362bba340066874c4000960801367384f14802a60fec0002e0563f4003808103e1003184800a0806d9300222080300800239026280806c3694f800c21b68bc008a8e9150004678f27c003008020fb001374800208009c705192080060803e2f0015dc802e0801b4700934880605f38680048080095f004278810e08000c1a1e1ac802a31e8580018,
  0x8004a32d66a0800a05840400121000095093888801408008e9089000804c037ae8000211b2dc001e5bb4b8003a0800125455e2c805608198650009e8800608007090029a4801e0800859006040803a086294700017480ce08101a5000bb0828659a9fc022e03a2d800060801837001d6480083ecd64002e0609300020080078d94ceb0800c09fe911000008807806b8b8001c08005510031b0812004cd7001d637f95400880c06e40032075b3000220bc49c00020800c5b86d0f8804e51b32c00c00801fff158204807220f5b80064b198a000680801079005db0800c23601801a80468180152080835d00ab94803c913c94001c08000c708001b104e8f5000e06d508000a288e7c00a443daa4007ca95a8c00f608015cd001ff881b001b19804a608007f708f69c803407428c0002080008308000fb031461003a0607ec0012,
  0x805fb3015d3880621832b4000a82e630003e99fee40076823938000e1a919400061850e000280804aed0003f0806e0800ef91a9b9c804001dbd400301489bc0044029dbc001004ab2c007456ba6c00d6c8c3b8009208000ef3599cc81548d138c000e0802b1301c870807c08000efcca278806e0800de773240c8084d97204019006ed0c00da082cd1d000740805a93863c03180ef614012c7142ec001c081428100072c801ab16388000a8cf2d4001808001c9044d24802a275880008a07c4c4005a09887c5000018801801ed6800242c1540000e96386c00ac604bb4025e06eaf0005cc5e1680060155a3800427d3b94004008c40c00360801105006678803c625650033c081fd690000788278080221b12eba8808a3bc0cc00e802f9dc0002,
  0x28b0002beb14d94005608004a9080066500327900289812280020080064d00de38800a080229f00093c802408004fd01035c803e0802dc50997f0800408001b10121c88012080033d08003fb0087e5002011bd2400ae083f965000088800608000d3077d64804e10b70000661df1ec0030a1b73c010c07e7d40096080004f22fdd0830e08645670000d4802a02302002700800edb04c4c081ba08015bb072bdc806c08001370324cc805407b6e40062088e565000028801c07d5b0005004cbb0004c0804bf7015d68802c80e0c000460b583c000c02f3640084168d7400240330fc002c7444fc000a08001bb0b71208008080069d44ef30812605e964006008098090011e4808e08394e100022880b627bf5c006a080e22d00160880fe16142c004682bf60008c1c2e98022208001910bcd7c8400099bbdb00000c803c080286703a86c801808000830ba2c4802a,
  0x330a5c00060233700054058c68000e24d0340018024b54002845bea400020800a1f009328804c04ddf00080025c9000c0080cd810039d081180805c0f0003c0803c080f067000d9881580224d8003a01e504003208021dd0007c080060803b81000ff4800c08003df014104809628979001720804159000564800c08750c70000548128035c0c02dc57df6400de08fc2c5000010806a0822e5b0008c4804a061748001001aa78003202d04400060801d87000bf8800a08000f100ff9c8072c570c0003c0806ca9000318814c08074b7017110803c0458a80028814db800080800347005d288024139190002e03726c0050046dd400ee139848002a02f544004e080163900dd28803e08bc00b00006480340801b411a7c2480200b1f8c02c208001fd0a55a0817012a6400114080204d001e58806405f3d000a8,
  0x49f38007a0b84d4000a10001c90538e0800c0d9998004e2ba37c00440912d8700004c809a080079d00255080245a4428002a1472c40014b1cc2c00461b9ea000cc080050b02434880560808fd5000adc803409689c50000248122020470049e08157c70013dc801008003e50048e48032080019902acb0813e0804ce100b25481a4080370700286c803c10d6240046080026b0800371020869000245516400280800b9b57a6d481445b1bec00380804d3302f1ac801c01c17c000208184c3000e6080280802e01010590803252d17c00640803821001c5c802c058ce400461144800036043f5c004a080006d03128081ce080064d11c194801c080810d00096c806c08000f101890c8048080026501b9fc803008009c78e1d54800808001b10f25ac813623bb4800ea186e3405300806f2f0005b480f408059ff0004d4801809d59c000e07ff000006032e54004c,
  0xa043c000a080002f080006b13680103aa10624c00224fa6e8001408006fd080092f0022c1006008067df000280801208096fb00025c803c080065b00954480069681580046cfab6c004e08e9f05000030803e0800a9731d6a480460608b8021208053410072bc8286081df7700016880a208021af005cac80809426f4001c084a5c0032080788b0024c880040802197001fb0800208d46c0046080285b033000801e08003592b5054807408139400a270679800a6080052f1612bc802c8bb18400241b6de400660800dab0c58a080a81f2ad0004208015410ae85c80887b4ddc0108080036d999984805a0801ee3002b38807408041e7001a908030080df2b003f50807064389001b6c73f140018c20c4c01c408637d5000164813e26a01001ae081fcc1000f54806008001cf05bd7c803218523000721a915c01500a844c0036074b0001b012f5e0007c,
  0x800c5b0205a4800ca16ae4003e8370f80034081fcff000120809e049c24000c08468a30000c48268080006521375c80140803dab0007948022236910003808008db02f120801608009052ba004800619d5f800a2080b98d005f64802a0a2e7000440800841005e88803661cbec000a401e080080080275f001538800a09baa2f00000c80660422880036060a14005408da74018808010690023d4807e66e5b800306037480130123168008408000290d7100837a080010104f904822c28000039f129480500805d5500d7b4800a0801115002d0080260800f7f1854148024115b040028082f29d00036c8042080078d7d6478800c08004fd02a180802a08001e708002a50214d5000e36847000c402287800120800443a1e65c803c7906a4001a08042cb001c5880d8081daa30008c880060800a6101fe8c800a05a348001208011470556d480ba08010b13308d0808602b6dc0018,
  0x80019109c39c800802fbf40060080471700361c803a080007144e8488042080046900660c806608532cf0000788002085685700002c80306edc8c005a0258a002a6085dd4011e080b76d007f98800e03268c001008012fd003b1c8068080085f001bd480100800bf50eb0bc802c08000e303824c80520802a2f005730801256f0dc003604b4e0004402da78003a080051524c59480e0080006728ad44844e6a7ce8001401f520000408089450028388054051a50001a0800067080011b0a3e4d0006080c179000b50801e080147100e1d480041ae284006608002930bcca08096152fac01080803b110010bc80541695e401ec787a94017008052bb00068c80160978d8000228df54003c85bf64001c0814f81000dd4803e080368f001fa880240800277024aa0800a2669f400720801d7d02e00880bc284ab0008208ea1c017603b44001620800347b83fdc8370,
  0x8014b10070e48046080052928131080ea3ef2bc008a080002908000e91f126900020af934006c080215b0251e480a60800175607e008078088b0a3000030801808080db00fea0801e02bb6c004208237e50001208032082e9a9000274802204dd480048081276d004248801808001af080030500e1d9004802fb9800302456b800060379bc00180801915001674804208004b100cc7881a02c288800a22249fc004e08000c108002830b34e9010e0808e7f001b1c81bc0801c2d00171480220804f2500acb0803208004bd004f84801002829c001e03ec7000cc080311901ce78806e12f424001e0801709000b2080160800853003c3c80080801ae301f0e480705b3d94001e7f8078009008083ed000318816801a23801f82e4298032612344c0004080017f0151a480480802d61004e0c80862deed80042080305900080c804e081284d001a788010080218501ec18802c081fe590005e08088028ef00042,
  0x80205f070204803c080ad4500467c802a0801f491775488004068b8000b649019c000a42f90000129345fc0006080078d011d9080120a1a6c000c080013d0364a4802416146c002a08005b3022c3880300801d21002058802a06f65400fc13448401c808054d101b684800c08000fb02e704803e08002f5027518805e0806415000414805608001910fb74080280f43b000325e628c001857c62c0024080ada500163c8196083166700007882c40800119d94be0801478cf28009c0803d030105808054059648002201fc8c006e082c0d5000088802e080051b00411c807a0801da5000938809408007cf84e1c08182021c4c003038c54c01740803d7502af2c80cc187264009057d1d4003a08000b308002870701e9000c0800191021c908012459cb40066080325d01efc0801208062e901d6dc81a60800a5700313081740805083010868806c029290003c01f5f8013e,
  0x89a6c90000fc81e6080356500124880c60801cb5001b2480a20801db7007d2880bc080095500cc40802408000c10ff78880400800a8b49c63880541fff5002be749f7c036003ce7c003e38ca98000a080002f059b8c80120801ab109af208096080aae9001c8c801408154930016c480060802531099500802408e508000c0800115025f60800c08077ef000418804e2e925c0042080139d1812e880540800773176140803c02385800062a4ec400040ad50cf00000c80244f4e14003e0801a170e46b080a8376420000c08b3ecd0000288030080b1410089388016135e340032c48ad8002a0800aed35ed9c803c074854003c0803fe9000ebc801c080006714d0fc802605e850002408015c10518a880d82537f80054406f300186080d4dd001e4c807e38f06805ee12a9840024083ca4000486da740014080f445002c6c8004028224008a08002bd062e0880f2,
  0x805597004c2c801e080bdcd009498801e7199f40036080a5a300051080300800c070075f082ae02cdc400240804ed700100c804c0887c0b0000b4805a0800edb5d7e60802a08192e50018fc804e033090002c08021f100d6a880220801a2300315c800c080143300201c803c08b56730000b4805a1cf890005408082df00262881c20dbc84000e080112d001768802a080050b00966480a808193f10001dc801884a18c00644d3bbc0008080094f005b0480be080319f00762080c808016bd0072b0824c083620b00030880220abe52d00000c805c080544102a80c82e0c7db5c00360807c3700543080301fbcf0006c191838001225401c00860800d01003938818c08000c10800175013391009c080063d041ba8806001b00801986981e8000a081e1ed00072c805a0800f4f001560802408043eb0003a880080393380016043f14001401e55400ba1d3a8000480807b3b001cf0806a0801c8b1821848024,
  0x8014e3182d98800a049efc00721800007080009d42e4c1009c081196b001398804a02a43c0034151224016a083fc2f00003880120377bc00d06dd8bc03a8080094d009b34818e132ae8005808024b501bcd8802c783e00001008001070a6860800265d1e4002854bea40038081d5910000c4804c0800043080025f3abec5003252fa6000b405423800245bc610003008327bf0000b080821bfcb4006e080136d0014908018080135d005800804656c1b4003c080dcdf002ba48084032c640104377374027408023f300132c8128081ade300028481b0080010708009a900e615002a080009d553f00801e080edbb000524800a0801733006e10800601e8c400020800199247a2080480349d000940801709190848804a03607c001c0800b1117f9ac800c0c0e340072080095f32142081581e185001e037b8500010080346d00a2f0805aa715940042c646080042,
  0x800ae505ce6480360801bf703d048803c09b6300024150a280010080015d728358800608000c1d9263c80840808a230002648044080006d080010d0d1985005e081e0f70000908012080c94100315c8030080044f008e44800208055e70046e8801c3808b0006e08009710164a48046080283f0134e880480854a2b000198800c72e760001206090c00740803be30007dc80ac08003d10821f4801e080359b014280803c080004f0522d880147d58200076082966f000354810a0814345001c6080d0253440021c01ad7803960800dff5a15cc81860802135009e708036081e46100063c804a08016cf001a50804832c6c000780801cb5002990808a0802359066f348024080172701ba9c804e0801b2501ad6880960d61cc00060800989033b2080180800595277af0801608997c9000084804a07bfd0011e08092870092c4802c0801cf3000b6c800a33b688005a11cdb4001a083a2650005e0800608d6235000014809008026ad000754801e,
  0xe6240004609db60100000c800c08001bb021c24809c0802a9700b69481da02a6f0000805cf6000a00800577002d60801ec5966400444d1304004806e31400100f194400320800acf0180c88064239ac0005019b3e0001e04d674000c8bda1c005822fa7c00320824dc3000bf88054037670000a094bfc900000c80320803d85001bc8802e0800985002fac805094715c003c179b5403cc06e35c037c080353300125480841128840012abf0480060cd7b08000e0800d7900158c807051ea24006201c65800b4024a000010080025fa6d7608018080796901a2508092840c1c0034210f0c0012d680000050081129900022080220804c2100158480300800115040e0c801e08002e31a38808014080d685000fc8801c0b3ca000060800551002a2480a40809bdd00038c802408fb2a900001c87d408025d902cb7c81a4,
  0xced960013a08015bb0029848168dc74bc01b608ae3000702e46100116097e64001c04c524002a0801e8f0663788002080473501cd9c80ee080020908002330076990048081df890002e8803c0f9b100002059b34009a0830df70001388006081663f00036c801e08065b9003e1080326f95cc005e08001a3060b10805c08026f500e858814e080424300069c81be08002a1122f008030080aac9000560800c08b9143000028801e0801bd9021c8c8030080063d00f274808e0800a490020d082600f5290000a07b21c002a080011508005bf00d729007a1987cc00f60807dbd002d58819e0801ead11babc800c08587400b4055e44010e083ddb1000070804689766c0006088068003c0801edd011b2080482100f0002403b8c8002a08000610f14dc80261256c8006a080409100057c8072225b70004a08016b5000d5485d4559f2c002c08080ad0050bc802e0206400080,
  0x81d30500026080a20800313015b4480586db714006e080b6ed00b47082a03d54f0003608a1df700001c8082080015d0919e0802408002ab0206e8801e080cc43001be4815c0801d4100330c819e08055270032e88182addeec00ac0800c250160448156080621d0029a0803c1c80d8004808078bf0015d8809c1d286000020800c07007124802a196318001208013ff0246ac804e080089f0b5d38805a0800e4b0475cc8004034f8c014413083c024604279800320801f7b002ecc800c08001df029e04800c080178d00a004803c0d801c0006024860009408030ef002bc880320800bb7005e0480540808617000784801e0212b001fc7c5858017608148c3002434807e076cf001bc08004b10fa2c88058080125301bee8804810000830a789880741efb90001c080759d00031880240800265058590805004d6500010080010f0800377023731000e04238c001c36300c0008082a0bf0000648076,
  0x45015c002c659cb4000a072648006e08006ad004b2c800c0a984400c0080065b003784801c08000b508000df025b0d006e08006df011b70803a08000c724486c80a4080008b0605fc802e093e677000018806808001371d960880281af418001430c1d0000c0924cfd00003880226993840024080c5a100135c805417cc4c00542aae3c001e081022900066080f808006d30340d081b6080785900d2f4823208006530299a080780baf90006e01a39c007803c2e4000a02be300066080b7d1008ae4803e0936f802da14801401460cbf9800d60e16840012080a82900a0f880080803fd3009ad880180392980010111138002c0800d01003a40804008000ad03d740800e0b2aec020a0b381002880803b89000800805808012cd000ff0801808000890257a08026a33774003408034f1038e448024021174002001b4dc001c0da7b40026,
  0x143400001202cd6c003c0806ac900021c80080fedec00ea270f8000760822ef500102c80b40800b6508154c824c0851df30001bc804208000c52c25f0801e08000d308002cf0114e5006213711000165250fc004a0265d001560800425005e4c816c01f9440140080050b2ae53c8040080026b0157748048082b9b10001a4813808008db122ebc810a081af53000148800a08007d3003a14802a0805d3101df108002080020b1c32c4802408043f9033c44801e0800a9f1a634880100800067036438801ec24f54009608005158ca6c0805608325d300008c804602d528002008017272da0588076080683b00c42c800e14e340002e0fae9c023c11f17402c4082b040004080069d03dadc806c67b99c000c0803e0901bc54808601d1e000f60e836c000a083b20041a4af214001a08000d308000e32c9bd9000a44154c000802039c00400823d0d0000cc80c67f2fd80072,
  0x800aa907bae08018112c50079e080019901f68c800c02accc001808004094107fc800265a6080016b463b4004285aa780050030298000c0800be984634080040800a1f015c78802608236400120801115020558802a0894f7300001c803c0805dd70003ec800c080107b1fc10c802808006fd02451c806003f96c000808004bd0745c4804208031d5044b40807208013d9002a64800a08028f704ca888002080085f47390c800c148874009608001ebcf028080127b6bb4001203a978000c0800ab5009e2081240401b8001208182e100021c80080802f57004624800601e74801d408009d93c7c9083ca1566b4006e142e8001023cc5bc033c080d2e30002248016080619d000348800e08002590098248082535158000605ba7c008435517c000c310e5400060a488000188bfd100032131bfc004009a29c00020801421001ce88034,
  0x2835c009608004e100a668805c06ecb000242ddc180052080017f04d79c8014d15f24000a0802831003e5880300800277369d988078b73d68000e0803d21001634803a080079f01c0988002083611500077c803408006a31aed9480aa0276f8004608005110c197480360800c6d002610800e5d22c4008855b12c001e08001cd00937883cc530f7002780d8ce0017202b0ec003210c888009603becc0096522d00001603288c0074080b657009ed4801891c91c0024080077929f644804603658800440800fd105486080480803feb012bb0807208a0db900007c8024080334704e0ac80180b8ad1b000004808a0800257019ba0802408011ab007e2880048e05f0000c08002bd007ea880381c7c0800b808000a786ba58802c6bffc0000a083b03f0000548002042298000a11817c00300800fa30283ec801a9c94000042b84ffc02ce,
  0x8002ef374a24815c025cbc0036090ef5b000018803e080004f031774801808003d1af804c800613dea00022069aec00020802681002cd8801e080187f002ecc800a0804d8101e7f880e00800fb5001438808246c9bc014a08000d308001b7018ff1009e0802d07070de480121031f0003a41de34001aade798009c08051a3000730813e0807f6100022480ac080dde700029481f80810ec5002ab4826c080098f014b6480105f328c006e10a798004008439510001988006cf068400aa025dc8001e080082900a7e4801204df38005e2000007840fcc80381f801c0066062f20005402ecb80010022998006808002571015b8812a08040b7034b6c80b65f86280010081e2a1000078801808007b532a828816206be1400b619b2480034080087100ca20801a1f913c010802ed84026408007d351607482f4555514005802613c00200800a3102f56c8064,
  0xec9dc003c080290300fe4c800c08003471219ec8098084437d00004c801e0ef488001e1d2ea400ee08009e31d24408074080e4530062c883ee096f2f500000c8126081c451000090815e085083300029c803408027ef06a02c803e34331000840806997012ec880940803a630004e0803084cd80003e1c922c00280221ac001a080ce99001a80801e082d4c70001348046030c48001a08002090b2d7480ccd1adac016c0bbc44001402297c001e080bf5d0019d08010416c10000c02a738003c08009550cc600802c90c05800120800eed06eefc80340fcaa4028403efd4037008065f30011f482822832f0001808017270cd800806830bbd00018034f00001e08031a9000afc806408008f50287f4807a08012b90069388022080065500aaac809208162350003a08046c187a4001e380000361877880440850a9500013080f616b1f4000c08001251b06d48028,
  0x7f0d4008a028848037e08010730cd59c80561fdce00094080275500ad2880aa0960bc100001c8052db90c0008a0ad0dc0182082929900009880300801e9507d198806c030d90004601fbe40026d796f8003408017bf00915081700800d3f0148f08132080059300794c8042080818005808180730000a880060ab8ac0062c68a38001c0449d00050080164f0610d0800a08014b72a51fc80780808df700182480e408001910268ec801807c4640210b1ed9c02f02fb9cc001208013373def5080160f398400260801ddb002dc880163e3e14007a08011d7040798803c86c7e000b408256c1000068803c0800e5d000f8080281acc7000bc080040901c988810e165854010208219050001b880be08004c102619c805a08006d30090d8802608005e700dc5480060806d31000250800a372ad400aa08008830a1df8805e1206b400020221c8000a,
  0x800a130017dc808a0c12f000120801ea110143c80a21a38080080080206507bb08800c08002bd08831081427804d4008a29bff800bc0838a190003e0803c4b7ce8004c097a70002c03881801240800029093d5080783e79c0001401ce5800360850a1f0003c4807608037df00114083360800d0f002b2c80140800f0d04fa0c805a038a38000642c91c00640801d350092f4808a026c1002400801933029670804e10a8bc00320809287001070804e08017f5000dac8106093de1b000018807801a0e8002608000e90d0bc4802a0350f8005a0807f8d00087480301000029cda35c804e09df1b300000880780810580144090b3ad0000108064924d380002237e5c0012080022d087340800a0803edb02751c802408006d93ee61480480822cd300047480e0080332f000ebc8036637cd800600807af500087880e402326000249a5ab800226cdd7c003c,
  0x801525001d8c800a0800b470afc9880664fd094006e08001e7008c00803c0f05c801ae97334400660a21e00078080041b005bb0803208ab02b00002c80160800101046620806e0807e6b011a64805a09f71df00001080100800035080046905cfd1005008000436f71b0802806414000140800133028e888028080120d00e80880443d474000a239083c00480801c19001e5c800c082022b0000ec801008003a99513fc8126097ddf7000018804a08005290244fc802e072708001a08033eb01492481ec08023bf00248c842008d0ce700007c807e080275f00dff0802e0805b2b00030c8050080009d02946481b69bec28001608001330a9704801e080d3eb0005a0803ed023bc000a1ca79000149c3668003008002a50150b8802808008711eee988030083f583000408807a05936c0028045ccc005c08022bd0021dc803405e9a4000608000df086088800c383eb000780801aff0043e0800c080743f010e488102,
  0x801dc501eb64801403976c00221031400048080080501b210800237b9ac01c0080094305328c80182452ec0038080454101183c80ac0850da3000054800688936800360802fb3007ee4806c080983b00c33c802a080064905cc708138080591b005ca08006080228700873c81220801c8b010c70804015015000068a5cdc00085cbf0400fa08149e1001d40800208000a341c7ec801e138f800058306d50001a080005902c1bc80240e71e4002a080032b00e80080a20a234c01e408d6085000054819408002cf01f9fc80be095647900003080263235ac004608005a700f708802c0808cf30003a0803a080009d08000c5aa57650042297948008c080fadf002dd080f619fa44001802952401ae918c180284074a50001208009f511388480280807159006234801403604c0034350f940032080023b01d5a8825008012cd32170880aea320e4016e4be9d0004a,
  0x80022d00ac2480d20df9600324ccb45800280801af3002568800608057d1002754808c08016c300538c802208003df0800709006f610030080003b0a9380802a0879f91000024806c080003d08001853cb25d0014080de97000514809433ecac000c0800a49003d2c803013d5ec00b60800713014d20801c0800cf790fe588018238ed80080081c73300101880dc08007c92a5d00802a08963ad00009c80382fab3c006a0b098800546efac000a40801615000ad880c6082fd59000154804e08549a10002b08022052284004e08000252247f0c02ac3b2ec0012080007f03121880261eaa6c00480802ba301093c80580a659c00c00816cf3001554806e0800985622a5080a0080130d0e2770817608007cd004d5482ac0879cc1000074804609cc00000208000fb0157fc80b401aa7c00222f8a1000180800ffb0244208020a07c60009a08002e33c08c4800e08042e3000790839443e678000e256c040010,
  0x8ab2c00160914a0003008000292e80c08066080058100af748012cef1900020c180d00010a996b000c80800dcd01fea080d6082245d00068480542b6f14019a52251801600804d9b0022388126080c1ff0001ec8060699bdc00c20801aa7081e3881f008305270005288212080946900de44801c0806be1003bac806e08003f13077f0804c031c980050a11ba8001208004490ffebc80a2485d10001c085088b0000a8809e66d7e40018080240505d2e48054080062b0d748c805e0803ba502824880b008033ad00bd28800a08000b51fd3ac804aa402c00118080085f02241080ce094c92f00001c80dc01d51400a40801a230031f4803c0800dab04a39c810e080100f0d636081a40822b800ba5ed53c001008009354b55a480300801b7f03399c8008080043f19e484800a080018d1f8d8080de12495c0026080056586fa38801e0e176c009a033ac800061c184400bc,
  0x6c6c24004a08e1b2f00001081380e3900005e080384102b8b4801808e83790000248002080066500deb0803a080b5a30059f480f016e72c006c02153400e00825469000914812a27c0f00050054af000420801d8900b4048010131dcc00620819945000b78808a0802bbd00053c80e40802e0709e3ec802a080030514d1d8833c0282e0002e0800fa1002d0c80180812afd00075c80320808da7012c10801e08002bd00c074804612df08004a080156700653c801608000e942c0d8803c08016c326d0f080d269c294013e03d8f0003008002811bd230805c080e9e70009c88082081a639000ad48092080c277000130826408026290021988012b83f8400281a9724001e29062800ae0815145000b948140081170d00011c81c20c6f58002828423800120800d79022f7480541ab71c017c3a40540130088073b0000e480e008006c506f604800c0d9a740022051588000e,
  0x4118801243952b000f8080acf700076083fc036148006401f7a000f2080a3e7000334820a4a9bb8002e41d63c003e080028d01b2b080340836dd90003a8802008099470021c8801208025f9000f34801c080068301ea8c800c0800d21001614809c056ba4000608001b100aef080c80809793008620800a080020908a77480383fb86c0018073264000408014750b490c8018967f1400e4080554f02196c805c08072a300430c802e082ab51000af880249b02b000aa0c130c010e08018d904f9a080a60800b29001eb48054100002bb2ec6c80e409cc9c0060082f69b00090c8068080d721000c1480d811cb3400b808026dd0013bc838665121802520800a1f001bdc8028084c6c7000054809c2e0c4400241000139024b948002080722f005f908010117a500014235cb8000a08a34830000248002566cb00022395b140072876be8007808011ef004848805a,
  0x8010e7463928800a0801db701929c80181013340002814ac000460802ab900288c80860937b80018dd1a48000ac2baac001e08b4fdd0000a8802008215210002088052080a0f30004d480625800002aced60c01c08694cf000138800c08008f9011a30800c0819913000e5880080d09a8001297369c00ba17cd10005e0800c5f11a8ac800e0807d75009fc880420802a8305365c80164c0ba8005404734000b40c382801f82dcc18012e477df400400804f3f00063c800e08007730034f0800a1e564c001e0af3e000b4081b271000108802a03d7ac053a290bb0002c5a4658004e08001a309dbd4808e08003e5004fe0803808008ef04de3080041649580008265a980022082ebeb00015c80780461dc00180800943406c2c802c282794002a080325900f12880b808016f70455b8800e0801445322f8480840801e89037abc804c080033b25b69c8062,
  0xd61b1400b0080468b0019cc8048080025700b39c81125937480012080051705e914804e96d81800780804a0300ac08800e08b1817000044800658d63000a8114e60000a08003714a207480540727ec001e080022d0467e88020080089f119788800a8420f4005409aa91100000c807e127dd000800800409003c108094044778009e0e389c0514240a8c001a7bda30001c0802359003eb880240804b6d00105080e008029050b197080160800a4912b5a4802608001c1080064d00dca9000a0805cd700798c8026080215b02e888804053fdd8006c0800a7b002ac080740b9a58002e080191500285c8018a90bfc0066080007108003770ceb81016803b3d000204307300012080ce65000f8c804e6bfa500138039bc0002a0b3224003c0800bf5250004801c08be84005479553400ba08023f902fee082000800b571e0da0823808006850044708282060e3402d2,
  0x8028c10068c480087b77ec00060800e75022340801cc3e118001e186114003008006d9002364800886665c003c086109d0000ac803c08c6ca1000044800c080201d0e4ebc8016086e8c7000198803c0800665028ad0801220000030800061d802ad018004d9ac0030080046301e08480081238ec005a0fb5180028bfd2b8019a084877b00006483f6939148026a02b9b4007e0800185062498800c043b7000040808dcb000288801a75bd04001c08098cf0002f48018083d3b70002c4801e27b3d0001a0276f4007e08000ad08000b307f10100ea10182400ae08010f10105d08028057d80004e080575f000dd48018cbf04c009c0286a4001e0800f250369c0804810dd90000808003cb1bc56080220800e27008d248024080016108001f70d2ec5001e35bb78006c0800757da4f00800c034ff80168c522180302ae44e400fc5a29740264081a0e1000304801c,
  0x91f4000d008004450178e0809608008712175b480260812f71001e5880040821a0002008111df001be080721f21ac0112080aca9007038801e30cda40078083962b000624802016834c003a044238008c082fb0100026080f61c7ffc00ac0805a11001f2c8026121870001e04bd3c00460800c612de92880860800ddb1742fc82f44efb3c009a08000a3057ae084f403ab88001e0801e07005e24803a0800cb5010de880240800a31d0aa0080060802f29000ce4800827f25c005408004a301b034801608000ad05a75080447c034800240bb340000c3ec768001c0800d4f06d3b080783f810000382effd0005e080041b041a548066082026700007880800801a2100659881300ee00802ae0d35dc00340800dcd0013ec8002080116905b2a08030db7b80000c3be948015a0561cc036205e910013608002395b3ee480e608003f1520858802e,
  0xaaa7e4001603bb20003c08072cd001ff8803e0801a3507d1ec803636d8400060c7e880007cd6ac88001830ae48000c0802c39075b4080c60802c23008d0c810a0847ee50001608124462fa80366080025f0800287059e5d015608003fd01a460801e0814b850002f48066478068007e084230500003c800e086bb4500004081d40805243000e1880a80800dc9015e7880ee08012791b801c801e080444b00f210804a108c94003c0802b990014bc801208004a90e9980809a08406a30000e48024080290504322480780ac044000801aa44006602cb78002208066890010448186080016108004550148c9010a046834001808005f3002d7c806409be89300000c8116027cb00114080044980ea688004080df730001808002bb8cdc000409cbc400a49555ac001608003c705b5008090080cdf1001aa0809201f8f4032e08035dd0406e081640804c61000448800a0d980c000626a6d8005c,
  0x2239800500800683008f68800c082119d000230802a09a692100001c811e081f3bb00018082d20804177045b14801c0768e40074432994002808010c1186b6480360800095080083f022201002c088212d0000b8800c07f2d0004c0800e1d0a660880148ab0b000b808003f100ca208096c63abc0042080072701c6b080da080af3300311c80461a3eb0005a08c7ab1000084803608002511b3bd080f09d5330023608179e30026bc8022025d4000082b47100030081f33f0003d08010271e30003808003fb0125c080520800683957a5c801438a47c001e08018070012b8803a2341140030022e3c006e0a06f5d00000880e808000fb10f9c882940800ce50013b0800c08c185b000018806e06e1ac002a08050fb01aa388196bb8dd4018e26df8002fe60e64c00c801af5c004208edd2b000050807001e030000c080009d547a2880380801297009308801209bc78d00001c800c,
  0x811e91000168806c0800089196200808c1f1fc800180817ee10001d88034048630000e0800359062824805a080da5d001a80800a09195c00b4031764005a091b30001416a4980126080c8db0005bc834e642a40009608004070053a4801608006a3251fe88140192f080084080d16b00016080c608000e30d6934801c55f52400020367b8002210000a721ef64802608021fb04628880643063c0008408024f7004f98802402eef0002a08000c108000e902ae95007a0800053080016f034bb9000a0800c61009834805a0800209a25be082c0080025108002e300c6e100c438e158003c0802e7f00426080e4be852800304e6948006608006d300d4c4810a080143b025c18805e08000431533fc81220bcab801d808017b3043098801e080d57700207c80140408ac00c40802b690006548032081600f0021e880580800557015c18800e0c4bdc002a0806d390142d8801e0804f7b001d0c807c15144c001e,
  0x806ef3004250801801c3a0013c080277f03340880c60806a3d00363c80060862ff30001b080c008006d35ff370801202462400240800b03023994800e0800685229d48802408030e500c88082ec0829ce1000b888132322f5c000e0801c730299f880120813c5d00143c800c08008a501369c801c0f855c0002080026b0082d0803008077b90131508036089b6890000ac80240800d0f001e8c804809c055b00001c800608028d5000b008004060498006c08000a708000ad6b0b21021c080d811000348823c0803a2b019ed080a208029bf02dafc8040a1c10c00180803d8504caac8002257f1800240a1d1000dc9825d8009e4f285c000a699d380024c1266003aa085a5470000ec80bab2364800460806c97001c8c805004370c002a01eed8000a08001bb0094d480a803489c003e081106b003278804808072fd013b3880ca1903bc00300ecdb4003208ee2dd00001080dc08277c10002888120,
  0x8942f1000024802a080062f0628e080080800f07057110802408c6f800065d4724000c080bbb10005448024b4ba8c004c09bbbc00260c89980024080025f08a0108006081000f004abc8046080046903b11880900808d0b0001c8800e72118c010208019991d2bf8802a08129e30000ec812044c29405a4080023b0234e4828405df1c006008023c9041f84800408001f702c9048084080b8c7001af480080880f5f00016c802208000ef08001510da6d1000808001df080058f00dac1001c33db48005a082d2e100069c800c080621d003f84803e0804e05000340801208001fd2cf09c800a0800a4923f028802a080037706a13480241e6ad4007a0800e095190c880700800773585708801a0a055c00ae080022d3af508800608002f513712c80d60608d0005a1b3e340140146fe400962923f00010080452b011130824808004930524c0808a01ee24020808005290236f480440800d3f0012c480400801c8100309c8002,
  0x45994000408002ab623bd48072080074500cc9080aa080602f00201480420f5c78005a9f8d2c002a0800d8d01e5f08018334e400040081b6770000c0863808015c10257b0809a0bdedc00300801fe700507c8074144c6400820807f4b002c7081a0080b1f5000ef0807e14bcac00040801b7f000a74802608009ef01c4c0801e08007f7024c94800c080c9bf000a3480240800907004d44801202b180002e01d21400300363cc0008180d9400ae080148d001fa8801208cf33b00001c808225683000060801e3d171714804208b689900006080420800d010031ec80da08016db00839881740f668000be08000890285b484ee080067f04b27881cc0800175080033501aaf10110118010000a01e204005a0cfc48004402cc60001608007c97113b48008484124000a15c9f0000c0847c5f0000a880122da7640038080163d10cf6480421fb8e0001008000250800035082c8100c6,
  0xc84b0c000c0fca9c000a08008ef0219f080320800f310b858c803a11b6f80206080680300107c84b4bd057c00bc1f96ac006008410f900025c80a2080812f004f88803008165bf000d8880105227c8003c08002cf438d50802c08005ab00779880427587dc000608007090030e8803008071cb000ba8801605f94c005a09a128000c0934aad000030801203a8cc001e49683000960802ea500300c80bc03a7fc004608001cd00b76080ce080e3390046fc80045bc3ec001a457da800e4038c00011408ab52d000088802e8e176c00260802f2700065085500811cf50008d080382850e0002208208c9000bdc807e350ee000a403e2b801540806fbb003510803c08009890f4548805004d7e800160800f070038348018080770300ca74804808014b101db8c8026329b6000045e81680080080a55b000398803a081c6870009e4803245db400042,
  0x46088c002e080857b0007808134090698001808003ad025fd8800ab851a4001e08025f700175880262cd65c0054718154003c08754c300004480180803991005ca4805232a168000c01cec00008080079d023410800a080028309b244803c0805d40096120f4800026913ac00c60862729000028807c08000b508001a503d891002c09a5c8009c0813e0041e03231c000608032a7013e788012042c24004e08000950d64e880260d9e34000408003370862ec8006360b5800189f5388000205510c00240817a8b00233c80b808002bd01149c80ae1773300236076274006a080022363fc9081562f4a4400e6080010d07c9188006112e94000608142750027208028153090005607c18c002a024a70005208005cf05b524806008000df08001bb02bc1501380459e4018608000b304ae50802608091270060a4804002da5c0044,
  0x122ca0000223cf9c00360800cb9002e7080160831e40086052f7800600801ee30398788064080009501db50800c0b3658000c0805cc300030080740802b4b010a6880400e7c780108080092b03aba8800c0800c6d005af0802a911bec008409231c00602fca2400ea080442901548085a619f974009808006fda4e3fc8012080008b51eaa0804e737c3c0016091a28001e07ddfc000c08040eb0004bc807a0801e130019d0806c030da8000a08000df08001fd1779b500120803be100294080260c887c00fa08006f7080b8080320803bf5005a3480b810000f12d6dbc801a27cef8001e083013f0009148070080118d1103dc8062528ef80034049890002602134c000c238d2c00d20801a2d003f98807609e8d8900000c809602b1d001be0651740010080ba0700182484f8cad70c005094f6cc000a6c573000301dc130004a,
  0x841f2900004880240802345015060806078b0a000780803085000ab081b201d56c0036082d7ab0008e080a24446bc00b2080044f080062300607900960714fc000610dd0000ced9643c00b8093e1c0014082b340016080004308002392b6ce100720800eb119d49c804e11fd60009c0464b80060080006b053c5880240800d7900c120807a648224000608090b90015a0806a0803c6500078c809008a45af000084802c0537a4003413eccc00740800b6f0019dc803cd4f4a4001c08001850584dc803c61017c002a08007452cab2880e4235800005a61e7ec0014134d3400b4025dd40064080443b0017c48158080fe950055c480f08d91e403dc0800e8706a5cc816a058748000c080044f3787c08054080aee5001e88804808000350488c8807608003fd0538448018080e6110002dc8060080016108001f305385d005002f76400600801ef70025048006080316100b2c08070,
  0xcda3a4005408016db003884801608013d9345d8080389c0b300096091541b00001480760802681004968803e08008c3002d8c80ae09b5f47000020800a080fee90002c481405bfa9c01ea08859db000138805408093b3000210801e095659b000024800e6e05d8005a080279b008254801208001011758e0801608206f30009fc80b00f2a4c0060080642b00031c807c4e0bdc00060800e5d0223b0800e0800a970015ac80160216d800fc08028d9038070818e080062b0073b4805a085480001c08002232543b880d23dc074005a04bbd00014080591700cfe882e00802735013d28800e0820c090001ac802a0403a800c06de84801860803109000644828208016cf210518801008007db0153d8803c08214450002d080968e9fa4000208011fb006740801e0302cc0034080b44900239480125adba8001208005cf0adb74800e0b2378009408005c9002b5080440804a7d000b18802808002410d60388048,
  0x8071fb006414801e080017f0800515018421001e0800d1f0a295481d008016b51366e481c0080501d011484853c05299c00b208aa3d7000078804e080114700330c804208011ef366d388026080005908000c55a5a5d001009b6340072080ac3700793880080802881096118800a0e7cfc00501d42b400180baf24300000480589186b400a80800c73004704800808177a700037c806610f97800e4080ae67006260800a08099bf0004448108431bbc001e08007b53fd7408026081c9f7001dec801808015bb24cc7c800a09e370006c053bf800120800359008dcc80480c165c005c06812c007c0802f0b01425c83cc07b78c007aab0aa80016d9376400300800e750314648030080011b0138e480142a371c00701144ec006608052c70011b8801a080013d080035b01778d0036080263b001078801c736a70002a3ad334005a0800c2f00e688826a600f240230094844002a26b0400036,
  0x318030002c0800d010124b8805e77c37c00140800115080085d00dacd000a0357c0002a0698340020080052f063304801e1d5bb0002a222ebc00a04ae824004e08000ad080025101ecc100260800d13049e4480342c304c0002086b299000038805a080472f0018f483880807e73000d748018080144d00e8d480c0080022d00c9b4803008007e10863c4803801d15c00362e6b080010117ca800de080469d00855c802a0802b690026288024353be0006e1297cc02160808f53001b38804e0818f05000104815c080ca0100184480fc02b64c0004087fcc002c08145490010c4803c02947400166af608005009074650000288040093592b000018800608000c505b5548072080008b8b3188801acb49f4000a08000a3048f30805a08006ad11934c802a083940f000588801a0800593026fa48004080222b0282cc8030080243d06785480360806cfd000f6080180816d7b0003f0801e42e34c000c,
  0x909300014045c58001e15c5bc006c0807b8b000a648130080d74d0002ac80ba0800083052da0837408003350442d8801c09d3800024080078d01e498802a080346d03a14c804e08160090017288002081f46f0015a4807008002ab080064900ddc5004462c1f4005408008e9004e148036080049d03c44880103dd29800b002690800b40800a8b00956080f4080025f08003b9006c79029002ca38019c08015f7006420802028d6e000180809b35002f908016080321d001be480025d1700025e0803335014efc817ea22628014415ef40001a080061f47d574800a080ba7d000618804e0801319004884801a345dd800220847d4300018c80140be6b4000408077b900453c801a080f23b00290080c4159588002c0800a7f0169608054d6f95800280800a1f10996882ae06cbe401c608013c30144c0805c080142f0378288006123a0400640830e8900012c82120800a5701171081240801b2300bcb8815c,
  0x9f1c4c001e07e8f80022195774005a08003475f9040801208888130000b4805c02cc0c00ac080033d1a1f8480184b87cc006817c32c0016036ea0010408046df0079288136080021d013b8480960800355a704c0801808001390d75b0800e0849fab000074803a0be500001208000fb1fc104803608001d303c3f08026080074f3d4794810e14651800120804efb03ab44800c0802b4f02d3ac80701f608c0056ceb4c0033a080280d000804822e080440b006b7080389f91000016080095f02d12c809e087051f0000b8802408013ff05acb0800405e0c8002c2a2870003a08000b312eea48002088228004e08015cd0026d4802a08013d5000d588076080081519f08c808a08088cf00916880fc357e10000e08d237d00003481ea087dfed000120812003bd6000b0dae60000960b2724003c080009d84d7b4801808359d70007cc804e080085f001a908048083dd890001008028,
  0x24b34004408007b5008da4800a080015d07ee2880120800bcb003774801a020ce0000608007bb0321a4800a08001511baf8080120809e170002648032081df5f00017880e8080002520a378c05c44d370000aaae0d4000608c74e100003080480802467097a4080480922cc3000030801418c50800242e3fc00016b41734000208001b13ea9b08064032b380030080033d00b38880083096b8008808a0e9d0000a8806808104bf004c788022080a93900060c8080080060701a02c8018021bcc0184081a5eb00045c806208089b3000a28802201d33400b008020fb027a4c809a0800281080031301ec6101b808029f3012310849c080baa300154880440800ae7001570808808023ad00e8e0800e080a98500070c803c1f40e4000a0800503003d3880262b915c004e01fb10000a3afa6400140804d05020fec80ac2cc25c001208068630030d8807e080782500267c81f40801c5512caac816821a7d40018,
  0x2bd1dc006a764868003c08037070007e0802c042868002e7030d4006e08001f70800709008fb1000a08002cf07644c8014080268f000b8c80180800985018974803602318800300800bf5345a58805a063fec002a080035bb19df0808a05b7d403f008010910032bc81d20800ad95069e880ec081aa710000a08054076bf800d008038050163388066080221b0d446c806e0f15b0001e5851ac012c0812f050003f480a81be96c000a0800481088e18804e08005ad0b26ec8012022fc8000e080102508930c80060802da1000650800a08102fd00060c807203256800980800977009748800a09104400540805b4b00069c802c08000e9222134805808013af012084802c0800293020b6c8082080122b10165880c808467270001888030081b6d30006e8801c1d0e2000080807dcb014270800604349c08c82b746c0042035f100014080062f3f4f288048080974300b1f880300800d130021b88022,
  0x8010fd034f54800402715c001e2ac468002a08050d5005244807808000f110e30c802c080351d0005bc828029148c00fe047030000c080563f0061a8807c080007f4659c08024c707b8008a08013c3000c84803608005ad003d0880600800755004908823c96a3c001fe08021b3048cec805402098c00b40800449003bd480d63a53d8000c08036bb001b3080360800481008e148006081f7db000168804416c55000346e4b28000216a9e4007e0804d65006c8880400803ea10005b8801e26d45c00b408022e50018e48030080010737b23480500851ec000c0d3bd4002a01b808005805ca7802040806b5f00b4c080a28f210402880f7efc037a084b5a10000b8800604277c0018131b0c005201a8380026080017b0141ac800a080002f080018d0586f9004808003130055c8800247a8b4003408005db004a1c801e080655300d68080360805da30005f48014,
  0x800edb4f09b0802c898568002208040b1000a5c80245c9a0c004a08008bf69e018801c080b069001c20800c08000f10148f8802403f3c000200802ddf06158080120791d4006a08082cf0006d880680378f80006080097101259c801c0822a1b000dec80200802b8d000bb4808a0800a9f06f6a0802a0aac0c00045dd0ec001a080048b062f50803a2b9d940038080eadf000bd4802e1e94b000300800853003210801e08039eb00135c808c08ee81700001c808a08005298d0b0880a808019a9001dc88162724004054c080cef50007fc809008604990000bc800a0818b35000dc880120800b990677dc800e080a4f30007b88018020948002808007c91f0278801a08002e700f5a48010080e44900111c8066c83b68001e0802ac50037d4802a081079500010880360800ac1060864802402ef74007e080271900ac08800e100384001e0928f00004080109d00e1d881880800eb1008408800405a1b00032,
  0x92bf80018080067f03046880360805d9501938c803808001f3080031d03a415002e0800d8b29ce80800e06448c001ed2e84800940800047080007f07c501000208003df0068e48072080235901a498802801f75800020e566400367e4b08006c0814a4f000b8080d808ac7003120847aa700007c8300080258100469c80de2ebef000d8124e4000780666700022032f7c000e080011501a5f0800a08005a701437c8054083248500006c804230195000480800d815bb8a0800cb51178005603c8bc00224d2758003214924c008201cef000d2b74a040026081e6370008c0800c08017e90bc4c880162dcdec00ba85d478003e08028bd003cbc804e6a5ef0009a08009fd0048cc8042478c68021e0815e39000b5c80ee080049d4d3fa084aa080089b02390480121d0238003c080003575ecd0805a33aac4009634731000441a7598007c,
  0x80206303b00c802a5b5620003010e700002a080130d3f601c802408027b300148c8048044c7400247324e400180ba5d400241215940136d81ae8010408022b7133660801008002d704fc80800808003c7005350802a080c1c30035cc804ca6b33c00200806c970016fc8052080046317fd60801a0800a6f074f2c801e080055d02aa30800a05a564001e9641a000860804c4b000ea484e0ab6f2c009c08c2b2100001c8018080846500115c80162e5780001a06dc54004030c3e4004208534c70001688096080064700387c803208001cd00f668803c08001f3013240807202414c002e080543b000f00804e08057ef007a64805a0802e6f0006f0801a080d3150059e4806a3a49b800120800133010e2480960800cfb003d388186080c8d500153c82847cdf14021408009c702cab4817a7bdae8004e01ae14003e226030004808352570000808010602160003c,
  0x115a6400060820885000ea0802c080016f04e3e8800c9ab43000100813300050555050004e0801727000fd4800a0802519000a80802a08005511fcb2480180800a49008964800e0800e9535e5a08066a28384003a0803d1f00fba080ea04271408d2080006d2e54288016dd9b440020c494a40046080075501b510801a08021c110c55c80220a2858000e04803400540df9240006cac2e80006c3af84002e0801ead047b8080083601700018425240006c0800b8d026728805408000611f9fc08006082272d00017c801601a5980006035f64002a0800a570081d880120865a9d000234800c3349ec001e0800b1b06513080440805e2d0057b8800408052b1002be0806c5d17b801ec1d9d3000f207df440190080032901f8fc852e0801f0d03147080a8080017f08001b701974100020259cc001608015290653d080060ba9cc002a0800305921b70803e,
  0x2cc54003c05b1bc001ea49a9800480801393011f48802a081692b000394800403a11c00480802683088734800201ffa80030082d4f90000c8808a082fd4f00004c808408056ff00079480040d764c00060802f0b00403880180815f43000e288018080025104321880e01bbac80138081087300021885ce0800bb900477c81680363e4008c08008e90090ec800ad7d5700002044654003c4fb37c004e08005d500dd18806408063c1000e10800c080f4030010c8800808114eb0010b88052276ef4003208ed5c3000040801002aea0003606b424005a080077301188080aa0801e01016ba48006080667300d7e0800425a2680012080057702baac806c08001010abe04801454a87c002208022850008d080320800ed50df2d4801262fe580210080006d09410883fc41e39003400a2b7000e00801c4f0c743080220809f7700048c8018084b29300041480666857100012,
  0x80368f051538800608000e909257c805a09717ab000028802a06b4ac000c65de540054085b91300023c801eb1ffe8007eb23f6c007e0cf850000c3e121800120834d6f000104810209238ad000010836c2189080040080296902ecc88038080031d466ee88010081f55f00025880260805a4d016b4480160649b001046dab780054080024104106080187deaf000340ffac8000808025d9008ca8802e0805c05002784802408000890843b4801e080b477001068800c0501c0000208139130000c4800414595c00420800161026cd0800e06e56c00420825a650007f0805a01b78400fa2468b8028452c5e000900801f510088c0808e08272390005f48008029e94003c075974004c4b984c01260943807000018856603b8ac001cdb69fc0014058d5c001608bc2000361d94540036bc5848001a080313900d484800c,
  0x356e8001409949000840a9c780178080016f08007eb00fca90408080013d02cc58822808001190b299881a408034190005108012114294001a08006d3016ac880aebb417c004c0875f9d0000cc806e0815e3b002098808808005956499c8803208001d391681480362ec798001808000b302b98880240a5bf00028029e20000c083e8bd000438800c0803637000e70803e0869ccd0001c4808808071ef00981c80c208001eb0800455014ba1001803c310003401b918011c0813115003e5082a60800c11039e3c81de080017b0226c882e2080007f03d41c8054085271b000054809c08043eb011de480720c948000b0080043f036220805a100003b05b28c801608205ed0003c0803008018eb0392a080060806b410019d4805668ce28008e080071f03df44801e2f439000620800655b889a48048157114004c4105bc00cc1645bc001414dba400124800002a27e52c26e080036d010a4c804e080c365002aa88068,
  0x84047700055c800408065e30018fc800c12099c006e075518001c08004cd9a97d083300da19000d808022bd0aae80802608da37d00007480760818697000168800e59893c006a08020470124f8801208006dfb3a0b4803c01c7c40020643124002209ff7fb000018800638b404001e0e9d90006e0806a87002ecc80282c784c000c339e7c003e08287470000b0801c8a54d800149c7490003c08015170095688012080144d0036c48018919304000633b738010e080165504665485d60a4caa9000010819e08037f10006ac8144083329f0006d4801e080580f0087b0806a266a8400360fd9b0001e0808b5d00053480082ccdc4000a08011633e20b0800c37e828000c1b59a0001408012fd27b8588022080031300794480240803ed7000c0c800e08122ab0015b0800a08002b303c264805a05524800180800305007e48804250c0ac005a0800d030124208054,
  0x8024a1024714806608018d70352b080265cf464004208020a109872080468b6ac40074093674031e114a30011410482800ca0800ae500e39481343fab3400b404fe440034080033b19a6048048080096b8a01d48044080405d002bfc80160800f4f51b59880780680280024080027706204080900800e712b2660800808002cf01e05082082ce20000a4088a480078020938006c01f1b0006a1b9ad400067cd730006809055e90000408046451d94001e0800f0d02dd0880960808cab007eb4802a149e980080082865700008880d8237778031279d86c001c080341b000ffc803208008db484768802e0807361008e74808a0802c870013c88048055ff8003810af680016080022d3fe7e4801e082126500015080a85b3560006c08069c1000a68820c4d59d0025608006490062348014097020d0000148028092ac6100003c8026100006529f500801e,
  0x8008a5002bc8800caaa9f000120809f8900bc04800c6d60ec00440800ad9a6d6e4804e0800425035110855e08040df005d1c80060fd2c80004594ba00054248b68001e8a39e4000c0803463000c6c804e68f02800240800089022500803008000e908e0e0800802d9b000784b56e0005a8ca17c00222212980054275400001864afd0008a08002f905085c8044080217d000ea48004b1897c010a0800287010bc8828e3e8694001e01dfc0001c0804a8f00223880140300200004081cf8d0001f8801e0e187c00422ab3b8005a0806ebf00e93481bc03f2f4016408013ed0010048076451d8802ae77803c00360815db10001f08084081f20500084880a80800b5d003848801ea10dbc0040080305b09471c8006080016f15c45080360846c330001ec800802a79c000a2c8bc0000c04afb80026080061700422c8070,
  0x8a3a14001e0806713002178801e02d354006008006b94a5ecc81a4100002925872c83920a1d7000960809d5b000214805a0809469001ed080ba07c61c0006080545f0003b0801008000e9694dd080180fc2a0002c1ec748002a08029ab05503c804ea9fac8003408004d500d4d080080800b2300142080820bfb74002a0804eaf001c9880080419480022834b4c0008816b2c0012080205f081980801019a8e00024080013703a458803e5f0bc404383bcbac00160801b4705d300803c0800175080018505f539002c080108502bc90805e081aa2f000e6480ce2c57f8024603ceec00180801b23001354803a8da398001a0800623005044802e085f9bd0000488042c704ac00120a75b00032141ecc003c08049e5001bdc80180804357000fa4808a9dbbb000040809c35000ee8806008000ad0800305019a29005408214970007e080e408007f7003078801e311f4c005a,
  0x80a5530008f4806e1b2788002a07a654001808012fd29f17480061e8c080006080f2570004c480160800e35063bd0802a7e2d3c00501ec16c0012524678008a4976cc009408008dd0074ac80b60800aed3b15f080a8d09dc000480802b6f001810803c08008cb001f188040084cedf000048834e5e01dc00021230e8000c7560800022081975f00009c802039e5f4002a1addb8001c33171000143bb2080046041e74000e08000b508003d104e221000401bd080156080014b8d75fc82889bfafc01e00802ea503beec81380800bcf002f94802a08002e701b1c8801e080208900075c801a11ca98003c08001010a7470801e08052ab003e8480181da094001e099a5800300802c69047a68806608235c7000754803a1fef78006e080038b00c8b480549bda24000608d06c700002880340806859022770807a348824012a0803b710005b8823a,
  0x800eb101341c804a080d5b5000a3080de08000350a0e3485400802615001eec8024080085900b9cc801008000c50d86e4804878ed9c001e301980000808007550045b0800428243800309971e8015e080410900091c802e7348b00006579ce4007808306cd0001d481ee0812e9f0002d880040813e9b0024f08026080068500f014809004927c010c2e994400da2f7218000c258ac00012080088398632c803a0801e07001f98803e085338d0001f4808e080619d001050806e107d44001c41c364003e080051b03010082e231def4002208fdf4b000048806e0bfa289000004802e08004a9003fc082e208005b3007e9c80de280000308000254c52c1413e08001cfb3b0bc802c4e69dc000c0819e910001e48006080184d007be880160801e2f002f7c80260805fe3000370800a09548400c03ee23c003829fe0c011e13bed000680801ad70230c0834c0830bb10000a88020080770500cfb8803a,
  0x5fdbe8005404d250003e0802821020ecc800a080022d271e60801e08015cd045f24801e08002e70204188116080064d00386c809cceabb4008808217ed000834803c080931100021c81da08012230013c881867283ac001a0801bf70931e8800408009c706e4c0804a08035bd00ade48040395f34001a080c487000868802a08000c108000fb4d1bed01ea08005a70b71b082dc08025430007988038540d28007809ce65500000880d677a6240014080023908002f501618d002a0802e25003770803c080008b0296788006b42b0c001e08007eb039a30801e0800337032fb480300874eb1000034806008034ff02912c801c08875e30000cc80f008007c9027e048080080025781048480480806b75001dd4806608cde530000808022dc17b400b41e56ac008c07990c00ca08066b9000618815e78f0dc0012080a6d5000338802e5ea7240030080007f05b29c80fc0800709057b7c80627d6cf0002428b058005446af20002e,
  0x1e66800187d2a48001c150e70001208001b10fb25c803e2238d0046830818001ba081e6fd000bc4809c0e094c002c080017b1945cc8138080109146676c81c808004c700b734802808008530a1784803c080006b080010d1d5fed002608007b5005b88805208245bf000474806c08009e3001c7480140800d2d829fcc802e5b5348003615a65c00480b2b24000e080232f034310801c08041bf0209e880740801cb5000ad0801808009a300fe008016029544002608006a301f168804604e1140024084d687000054804830edb4001e414fd8004808023ad0504a880200801a35003e988328080103f02470886a40800d21015580801208001c101061c80481d1b74000a08000b50440b88014acca90000608135c5000964802e080013d1e14588036019e6c0014038c8c00700393b4000c0afdc4005c08034a50095e480120800bcb001e408028080195b0a7eb080060628bc0006,
  0x80094f01b98c806c08004931f6d3c8030765cd4000c064ba4000a08002e303f0c0801808002cf00bb5080067f388400540800511007be4801a489ba800946a3c80009208005b312be0482760801db301249080c404e04800a81b3a380024080024b0abab080540934b9d000018805c0873685000050805431046800060c87bc0084026e340070b806440474290d3c004e6014700020142e70001e080018d099cbc80d617656800360806df70008648026080095f00d430805808002c501cbc0807e0d2cfc001e08000ad2d1098800608004c10578dc802002fb94008a0812e0b000c08803402ebc0000604ab7400540cc96c009608004d546002080440458f8025c0815cd7001b6080080801105005e9080240b6b280004080b07b004a408030546d20006c701da80068081002d000fb8801e07840400107ffe0c0002,
  0xf16c8003c0800c110b1c30801a080038f48d83480582af2340356b9af20005823019000f80800e21001a8080600803e8700b4408088080062f01b3f0800e0829ad3000a84809a2342a00078b4df50000615222c0006080024b281748802009876800dc6c3a20001a9acd8400183d2b2c004802183c006a01aec8012e0850b5b000134814209dde8008a1ed38c005a4b45f00080080023b0109f0806c0807207002908814408007c903e8d08088080064d8d0d808438b0be3000cc0826585000108803e08046c900c69480180806da5000304800602fd40005a080065b004994804601b780000e093eb4001009c41c100000c80240f846c003008011ab00c03c80320809fdf000e6880420809715000b7481a20812ab7000150808a080001f08000e908a0fd002c04b2cc02d031a92c0076080275f017508803803ac88002a083111b0001548048,
  0x86b29d0000d080a8a27ba00028080003521f1b0800c01d1a800262c64ec00120811d4f000db8800a08006830022bc816401b75400e208000c70146b8803008001150113e8808609358401140f570400fc08001b108002c50214e50450333284003a18ef28006e080006503266c800c08252af000cec80280804445006b64803005d11400080800dc700baa48004623f1c0012080011b0409388050080004f0b9368807002f748008a080032b74c94c803005bf2c00840803413003864801e080189b00495080020a5ff4007c09bbeb500000c805a04cd4000143218c801ba080266f0cf0e4803208021730797c0803a082030900024c8002194df8005e09daa0300000c802408001e700ab548044080041b08e9fc801608016e5000a50802c080063d00c7b8800a0b826c000634393800fe01f2c401140800b8d63d51c831008001610dd8bc801a0802051017de080480634900034,
  0x2f5e4c00820801337001a10807808020b100300080120800b8d0042b4801a03db3800d20804a0f0009f480700800e9500120c80260388e802b603489c01c2080013d03b74881a00801297016978800c905dd0004608011470184d480200599ec00de02ee0800c4080001d2b5480800c01cff80014080a795002240804606e04c013408007e108008ef001f7d00ea0811357001cd8801c0800043052a40801e66d0ec005c03273400460dcec0001408018c7170858802808009eb0018a880ba084e18b00003c8018080c4550005348158080240b018b24823e04d4a8001208000c501361480184925f4004a080026b0463f08070d6b0f00050082780f0004108034221ec8004e080004737e72c80540802beb082fbc82720800095157e8080120800757005f44800609a910004c0346980044080518f00f47080c4083945d000048804a080049308498c80c40800239039474806c05af9c0122,
  0x800c8300546080140988339000028801c080036d080044900420100141bbd28005a09176bf00002c802a080035f13fd30807211791400540625040064086757900005480200877c35000104801808000fb08001d312ac050012049568004e08102230017d4805470831c004e082c78002a03b7ec000a0ab120003808001cf02d73080d2080026503d75c805408e41f300002c815c0800c3183d58481242509140012146ac0001208016b501c14c8036d6c470000e878b04001808004071c6aa4819c08000f104db8c80e40802ab90a36bc836e08001010379d880040800a7b006f0080243c976802a20a5ddc008a08104f90001a0800a08004cf0b2a4c801a0801a11002f3880160800eb705f7e4800e243ad0001808002ab02d76080780a0e27900001080220800ae7003204805c02b3dc004c0803d0300102c80360804dfb0003f0808a080473500171c800c08000a708000df01ed1540560811b6f001f18805407dfb0001e,
  0x26d9e000602c362000542b1528000a7a415c000608080f500787880180fb5c800741deac00046217d34004857a44c00b00800295054ab485b6a57008005a08000ad033b9480300800abd02ecec802c1a19740078411ee4004c08dcb0d00006c8042080007108000a3053d6102e8045810001a0802e010005cc805a080368b00627880960800ad90021dc800a02d2b800360806cfd000b34803e01cc00000c82d03800120800a63014ec4801e2d95d8000406f78000740800d21009e98802a080ac610098248012080023908004c7006c21007210f0dc000a3a7e08001a0800277010a54802a0821a3100062080280801c81000f308020da38f000181deba0004008075d9006c60805008001bb189bc0806a0803acd04b3548480080091dbd7914802608009eb0075a08010143280001a1592bc006406875400cc0b18f4029a023e38012c,
  0xa7289402280e26dc001079c4340018080150b002cac806c080052701656c8012197e9800840692d000080f3fa00010080008b080028111fdc1001e0e108400381a9e9c000a080d069000780800e07a05c0004067a04001e0802717000a208078080fa250012308032026a9400be080040f02feb0803c0807a1b001a5880780608e800060813b9500011480563650b001d857a680002a0805ea5001404800608008f9280e608026064eac00540841dd300028c80c40808f4b004fa4800c0800595267bf4802c0803f790005d4801e1593080028081c0030001388008080269f0177e88024066d10004608007452d1854823a080e4c700387084b001edb000b601bae400461e3408002a08005bf002c6480200802fe70089ec80180815ec50000f4801e0b1e56500000880481000025080002f409ef9401808009a900cf88808208012b901d19c8042061530004a0803029002ac4801e,
  0x3b804001c2a650400240800d03013dac8014083894007202fac800100832aa1000138809c08f0d0001a08000c1091eec809408220ed0012cc805608000e90800115031ca901fe0802f270006c482700804717004fdc8010084d7f7000054804216ca8800da08192e500230c8264191fcc018608000e539e36080480800e7500865080280803ed7001d40801e0800515008f6480300807a9b002184801808009050691ec803cbe2ec40014080127302f84c803007ae84001608cc8d7000048803cd673d000240ccd0800500800641d9de88800c08050fb00e9b0803408638ef0000a8801802c5f8007e98f004005001ccf4004e0800aed001880809c33cfb800040cc8400060ab1c80002465e4e8000606b2ec0018080316d000d74842e7c4f6000120800fef00ea34800a2377680044080134304cae0801c0b8938001811b218016a10d80401c8,
  0x8002e7364bc0807a080881b0003d481da0800e210c5fd881020e1e0c000608004930b883880160800a49001d4c801808014d5282fb4802ca8971c000a0816399002ac08006c17e5c004e0800097abe718803c069420009e0801381000eec8162028c6000040805a5b002fe8804806673800a80800d3d056898801a080001fc30d4c803adc161000960804e5f00f68480780801a7d007bcc80840850eed0001448302057bf800282fc988002c09fdc0001e0801327014414802208063050006c0800c080470f027a68804e4af2bc00480c4efc020c0f39640034046b540002bc59b8004c080254b00192080748b23b8004c4d7f600014056b58005a020d640034c07adc00f0080629b00027c813e080003b06fcc081d008db20009a087f24002a080dcc7000348801408000a3495070801680dd5c000204f6c0000a0809da9000abc808c,
  0x8e6c51000010803a511254005a08015250037388030a62138002c08005db002cf080d608047230032f4810402a004009c080079dc9ddec8010bcffac0036196848003008002ab7346b881e601a454000e278a7001680801b7302dca081fe053bdc0016081e04d0002e880540684f00006080041b0046a4801a73ac3000a00804c9300591080260801c3301a0848010080091d006a5c804e080353302b66880242607c001820800a85004a0c818002e83404ce080f58300016080100aa700001419cfd80046d6a70c00121a9b9800621cbb3c003a080f80b001fb0800c02839800660800a9300d6bc804e0800281030cf08030080108703eaf0803608002b300bcdc808a08032ad003750800808005d5087f808022d72674005008003b3004e14804c20fc04007817016c00fe08044db0008188012080025184243480460805dc700061882de0cdccf500000482b6,
  0x801d7b0015b8801e60cebc00224d332800900f649800240803d3303dd7080362e056c005c0800c6d056af48016144660003e08205570000f4800a0805d670083708024b0f1a8001408021130459208162080006d021554800a0800bf508f20880380809b450001b885e6084d67700012c8072080625f00e0288024080001f08001fd09ff610084080cfcd0058c880060806557001494802c08621fd00016c801c029bbc00fc080083f015834801e089848f00001880a80800089080010705eb79000e08067ab000a0c8040d5ec04002003a00c00340801ebb00405c80301eaf8c006208001e7080036d00ca710036080065b741824803408000c5022194802c080fe4b0004ac80240e500c0012081d69900012880425870cc0024080116300127c806c04c5c4009c370c64037012858c012e080019108002dd00a96100160801f9900087c808c050aac013c089427f00009c80c20803acd004ea0803008006110404c08078029ef00180,
  0x74a300038086af010000a0804e21911c000408016cf009c848002117578004e08067df00070c801210f0b8000c0803bff04912080600808e01000ca0817406b008007c08028bb04da0081224235d4004e08000590904a0816636fe34000e28ad28002297c17c00780800dbd006e94805a08001f70079b080f20804a1d03e404803c08000a338c1ec8058080035b02f754830887862c0088087a8450000b480122cdc0000200cf440001208358d900013c800a080028004204f13400324374a000a0058da00018024e1000900801d41002d9080020848a090002ec80aec95b70000608000c70fd1cc806a53fd900044080d939001268801610b7ec05360800d01288d708136668b4401f80801cb5017574806e39f1a80006080015d028f0480540802665000f7c8042079c400012c18a4c0058080009704007480260806661008ba08084,
  0x8001010173d8807e0833bdb00037480a630633000de08002c50aded480666c9888002408004bd54c360800e120dc40010ac632c001243fec00032a16f9c001e4984600042080917b006164801e99bc2000a00800d8b002be080180228900006bafe3400320800cb9003800813008068ed0016208050179500005408001a3013fe881aa038684050a08000ad08000e9015a1100ca0802803057c2480982487bc00700735cc00064e1740000208a31c00483fb29c004c080061118b85c80681a4d6400460808bd900808880061821e4005a0810429002f5880120801645098b8c8056080147115642880e4027ee00016080017b028ca480140c1050900000480180c1ed4000408590d70002dc804e08004cfd823b880260802a6d014764819c08001b108003df02f275024c01e45c006e1f5ec002fe0801ad70008c4801e08007d307e0d8800603249c0036,
  0x80092300193480243a36240078082630300056c80eea5198003720806c8300068480264b30100010083b30900045080240800c5f71ec08802c607cd0000a5348ac0002105ab800220a129b100000c8018b6aeac000e0800139064aa8803a1041cc0026080e3fb001028809c028b7000303fae70002402b3780006087d4fd00005c80220e5158012608008e9b9937c82240808ac100724c81a4081f86700008c8054080657d006c2c808a02d1a001987b72d00058767880000e0805d19004d748294080928d00d8dc8028353214000c02526c001e6eca48001808000b5080013d1014a90018092d375000018801e08000e902ebfc8008076a5c001c05511c000c0952a4001e0d30e0012c08097150004388078080138b1577288008083eb800060812713000124803003ce5400280af4f400ba0801ac9000f1880d80803b53005ce88338,
  0x800ceb67562480122cadc8004808026810008e880080725a800660856d3100008c80280801b4712c3fc802a050aa800300800ad901b6488014080161303ec60800408000c50277f88054034410003c065a780038080078b00347880d808004d508005cb00467900ac080003d20c580807a08012b500622c802e0803d8500b130806e2a0044004604acb80066082991b0005f4839008163d900243c80080b8d14002408e56db00005c8090081a02f000854816e0546e800ca08c0a2500003c811008001af00ce44806c09a7cc00be21d680009e0802f51000d248010082f48f0001ec80420800f0b05cee0804801f710000c08007732de4a880365b22ac003e0800f31003a7080540801ab10063c880060800a212d3c8c805a458878000c08004c1091210808a08051a70006048046617d300084080169f018a988042080c1490007a482340802e37002c9483ae061fe0000605760c0026024f58005a,
  0xe191800260800e8f001694801c8d1be400060810217000198802c08530950000e080d6080c37f0065c4813e0a2378000c080048123f3a08080205120002a6b902400960300a0000a31277400063fe040006e045014008e080c77f0026e880cc08071050093f0842c0803a5b01fc68812c08005d10fed00808a080002b18d56c8012080ea190010c8800608000d321b2ec8032142618002419ac30010ea0675c006cba349c002228c158001a0bc3ec008e02dca800d404276001a20800329007c7480f008034bb00fd5c800832a56c002a204518005a0e018c000c08005cf00ea14801e0aad500006083693b0000bc800c0256ac001c192bdc005ac1a1c00194080079d562f58810e0bcec0b000004826806261c014c0805f99009664801c08014cb004c74801abe2608008a12413c001006c834000c,
  0x29e2c0038081a7af000a1c802e0808e1f011ee08018d9f050002c080011b0125c88028050358010a08009e3038e4c80f606155801e032b88803060800dcd4109d48036080007104e0d0805210000252a833480080c5794004204856800a0048d0800260801837000a7c801651be20000e080bacb003914806609dd780004429bd0004e08028db004284800808020ef0046b48022080042701aa00801e08012c100a464803c92fcc4000801a0ec007608001c1c279f0803018e910002a0385a4015808054910033748216080042d07bc4082b8b4a9f0005e1b1a04001e08000bf08001071efd69001e0800713764f0480180800c2f002b148038080249b0025fc801e3e254000b808d2833000030819a08000e904332482dc08016190038d4803c0801a030cbc24802e080025f121dd080140800a7b04e958800a07d94c001807a754003cb9930400080b464c000a,
  0xa6baa0019208005bf012494828202210801cc0800557086d608048080246700f7508014cc3448006c080035f00c7f0800c2ae318003c08005290800709002c81000a08003df0d0104803007a3c40006080006719a100801808003a901359080e6a74754003001acd4008e0800139080017500e95900a21e7dc4001a080005308000c111e6310124089ae1d00001880c68ced9400e43b7e1c006017ac2403c60801951046c088026084c5c0070199efc00080b1a7c0024027b8400ba0800d69011b7080180810f510001008036082bf0d00073c80100813c1b0002dc80ba077100000203dc1c0030072b1400f00800a57025ea4800c08008bf001ba48034080195b0008c4801a020698004811c6180030080175d00b06880040800449006b10802c03a32800b49e4890011884ac2001380e6cd00032a4c0a400280215ac00144509ac0094,
  0x83e7e300003c80b6080476f003080800608028030022548022080227f0058b080083f80e000162a21fc008a08051250005a081528f46a4004053f484007a13e238001e0329fc009a08225eb0014b88014a90090000a01b024009845fa9c003008007cf1220d480520808233004308806e08016a902b3cc8108080f7810045f481ea08e1fe500001882a80a823800280800ce30eaac8800e01d2dc00220801f1b0041e8806c0803dc90276f0801808020b900a1a08026080780700de14804c082a80b000b1c802c0812dd5001cdc8028083bb9f0005f4802436f594002408002d700fc9c80143ce674000608000bf19465080a8609980005201a964003217adb800580800241d79c88804a080977f000ed4801e08002ab009b08825817d0080084080023900f74080be08001a304a4548044081127f000764809408003770d2a8c801457f1ac005e767970003c28bc18002c,
  0x8006ad04ba04801028f38c0056c5ce6000423af99400fa674238016a094d529000034800a08002cf0894c080320842ab10004b4802a5361680022080011500db6c8038080019902d28c80280801931002e5c801e0846eeb0001c88042af5dd4000c3e195400960800a9f2b1580803c086b64b0000a880140806371011320804208014b11b51bc80045403cc0030085be490000b480800800419003c7c809c08079ab001b4c805e0e2b000278051590005a0803d190003ac800402a93c0012080356f05e17080420800a1300177c80960800083080013707f38102720e869c001c080038b08003cb011f35004408005c900701c80480ab4fc0016735720004e0805d1302418c8002080004306f080807602889c001e080002b212dd88038080014b010808800a08026350048fc80560854efb0000b8803008010f33cc7b8817808019fd0009788018080026bcdec788372080018500c5f481be0804ad50016a88084080032b009dc0812a,
  0x8011832d236c802208000c1073ce0816208006f702d6fc8032080120d0b19c880960b6734001c08000e9043ddc80020d4e10002a0801a6b19eb5c803a37c75800066c98f400320705e800421757e4001208004557588308006d787ec002a022e7000a8665a400018080033d2bd8d0806c07feb80052668e2c00200e732c006c0800c910c8f4480ca08190070002e880c808084cd000da880be08003d73d8a4481a4080065500f1d4826a080ac090006c08060080cb99000a80804a15f6ac000c69d9cc002e082e77100025880e601dfec00ca3c24a80056080035f08006df008d1d00363d9100000a0808ebd012a44802607b8e0001e08004ff78eefc81fe08002951219e8806402efe00486080047f998f9480381402b4000a08001010800581013f51004a0bc2d61000004806409a014001a28628000041cef48003e034b5c001e14bf40002a,
  0xa5f3c0000e080007f25d5ac80240d5afc009406e37c036208044bd000d308064416d18000e08007370127048048080644f00a6f484500804a4500cf1480760bc310001ead3cf4000208001990a8af0805416a978001e6ee61c0028080da2900024c80de08002c5005dc080c2080061f006ddc804608003c709f090800e1ff174001e08028130046e880048a177000200800047037d9081c80800829101080808a080033d00961c807004aed4003008086e9003a748150080f5f9000cb480060800757029b80802a0872d1f000024800808019b5000974805e0800977003c6080720802065038e44802a03874800da089bcf90000ac80880805cbf01e4bc800e080ecc90005488310b8ec18027c080098f03dad0800208041150010f4802a3245480048360338002835ce08001a0af3ac00045f091c002608009051bdb10804650810402ba081520300091080a208c80290000348084,
  0x2375c009c023e4c07b608025ab01ad70801e08002f90141ac800608246bf0000c8801c08085f9000330801806f96000660806e89001d94807e087b31f000078801803bfe8003c04bab00006080eec1001dc48002035c200010431940001808c4f0004808000430d4a008030080a05b0013e0800c0820a550006a8801808000c108000e5125cb9002a080040704fac4800208011c5013d00809c5282180040926ec800bc057ad0005a556694001c06696c00065d94c80008bab068002e03ab6c005a02f8080024080946d00ce10804a06722c02d608830990000b081900800443004ef0821c079a5802100801b0500d9388038049fa8000408005e70398408104032ba8001e1a84cc000c03734c004008095ad0003b480140800977aa6b3480160690f0003c08009230039a8805a0801c45006b94801e326ce8001410a18000a0,
  0x2d6ea4004e080f071002f8080300800acf07022080340800f290537788080080018d08001f3022fe9000c08003fd012520806631471c004c1f9d1c002065075c00540bb64c000a0a14c000180800d2b0047d0800c033978006e081cbc700042480de080003b08004c705e8e1002e080011908007cd01623d02be08008c300d9f886188be13800cc04b8400050082fa410004a080427c252c000c080023306353c801e5692d800060800ceb00e26c800ab05038004801ccc8004808006fd07efa8806e080094f08aacc801c0804faf000a8c802c08003550090d480244127ec000c0431e4002403fcc4002807656c00020805957001d60803491d80800260e090c003c08001d31253a48030102cf4000c0bac5c000c021fa4006a25c110002008045f7000f508058080d0cd00192080780838b0f000090801a01f7cc003c08007eb1927ac80c62e1de800a2,
  0x800a314ff6208020080058f2728608030080269f014380800409236b5000048802a12fd5c00140800f5901cb04802497327c03f6080921500047880107c5df80002081413d003a6c805824a4dc010408052c70203b48288080df9900037482ac036c1c0024272b340004063084003028977c007811b854003e0dae28004c0800e21002430800c0800517031a888008082fd49000278804c08001cf01203080ae08014450011ac80380802fcf0017cc8004080017b3c0c84801808005a70130bc80260832c000360800db7036ddc800a081b18d0000c0803c0c90a80042080844100030c80180a14e40060021f0c002a08002512a7e0080020a856c023e4192800132080c91100024c80e43d6d9401a63a313800600d07c80244080161b2d1a4080d20646a4009e0b67e0006002d9a00004081666d0009188042080127d35bd7c80540c708c0068,
  0x128bd400c62a7290002c02a1880004080098504de50801e1e719400a40808ec7002144800a02cb98001a17a88c008e0820195000708801207b954001a0802275010610807639af7401ce0808aa300a0388062164f5c015c08001611bfe54813e08007bb00421083a8080094fcbc3608010770c4000180800b5700b2b0803808001df02a260805a87d55c0072080085f00744880061dd79c00a008082b5000bf4800c080085d04ec54804802ffc400cc080033508005bf00e5a5003c08022390027b4803601e4680078924ee800c80801499064448806c03cdc0000c08096d100e37880280801c3307a5c880660801f99001ac48030080220f00b48480120800527005d48804a1b043c01cc156f9c02d8080024b007414804e0802395011530807070c2f000060dade40054080276d026c4c8030019e9c002c08017f512f80c8022082bc21000900800c34915800e4,
  0x80024b0189308014c15e980006039c5c0004135b04001e218b380042080040f180b04800e08003e5009248801604293c005c08003290b1e4480300804eaf015dc4803c0800b517d6f5480d6080071f0281d0800608051230222cc80140810ae900017c801c0800e750082a480aa08207af00007080881de8c003b413d86805ac08006b9006f00804408172a900026880060803c8500221c802a08010c11e11f880160ccef400980801c2b00082c804608042430050d080540801fe70c8f88800208009e302c894800a0c4d10000808002ef0800679007a61000a080d94f000444806e0b7910001e0805e0d0024dc80340802e0308e8b480f82f3e6400040a04bf900000c803e02a09800e4076ff0001208012230898648096080029501a2c0801215b87c011421d91c019e08003f15c70988066ae4a8401860800f950022608016156fcc002a01c32001040807fc3005728809c0804d8d0031608322,
  0x16082c0066028ee80004081104d000120803246dbac0006107a50005a1299ac00100e5e0c0050080c3850003d48034080690d00150c8030081d60b00021c8048080002921836480780802ba50056ac822e0800581165af8800e080047f00c8cc807648f930005c080b92f002f688040321df800a401dd50004c08c28b50000488020804ff8001c081c8610000c0803c080be0900088880205d79d80078081170d004538801671dcb402e249dec8005c09fba19000010801202c204001219f918001e0b052400060806e0003c080a97f0001a8808a080055d0056bc801008020c3000e64801e080007f0723d88006080179f04da848026021220004c08003cb02179880de080591702cc7c8008498d8400ae081f1090001608288100002b8a36d08354080e83d0014688346744834002aafcb780026091080d00001480340802a6500075c801e0811f630014888024,
  0x80159b000a4c8016552af8001408002e708002f9011621001802a41000120801d530016f4803a085b02100025880bc112120012c08053fb01cc4880540800269020860801c776988004e080025701527c8042d148e8001a080062f00314c80280811731000e4c81fe8bf128008a056c4c015e0243e8000608000e301f3e4800a080beb50003d880081ee7380066080023b04154c800601d6f00016080042d0800883003d5d0132080025105a72080b008010c90ce300831c0b5428003e17e2bc002e080042791e5d080963e096400ba0801d990052b0804a08377e700004c801e080017b06098080ca0c2a24000c2e2a7400140833ba700084480b4080569b00047c801e0b96d802d6080009d279694800408025bd04bedc8050088291b000134802808043a902a0cc8002a8c1600054101e480018080b7470025b8800a080003d080004faf731d014c67fba400a6080041b0062708186778b0c0368,
  0xf9b94001403278c00120fbe28000a08003cb04b564800c020ebc008c1a6f8403fc1fd47401e00800dcd033d6c80280800bdd004464807e08006d3029760802a08046a90079a4806e0800a9901897081241221a8021e080236b0252f4803a080382100c678801a026b84000a080c9cb0020708020080055705be508022083951d000204801e0800eb10053d080380ee84000340d3c38002679151c004014f4e4004e515bb0002a09fffc006208137e3000218801c08108df0014a0801e080002b080006b153ead008c080174100dfac803c08db6fd00006480ae026488009c0801e6d0080c081b6080095f086854808e0801d7100a57880782ea298001e35f7b400c2084d4dd0000f883b2ab0fcc0036082feeb0001c8801a08063c10015f4809a15fb1001dc0a9cb8000408005ab00cf908012080a62500327c805c080010d12ce4480b4080028708f9848028080025f00a11c80a4,
  0x6147f8001c080cdd30001b080200868ce10001d0840e03a11401f20800949255710808a26d3340048131e2400281cad5400480800f0711c364800c61014c0038127fdc0064081b03b001dc480680807a9f001424800a08006530055f880806d065800640800c2f1b11d08024109ab8002a2cb10400b61d1e48015679204401f21058f8004e08002cf080033d015d9d006c085f6ad000074804608a78ed00001880a20cb7b400180831aa500006c805acbe2f0003c08080d70002b8801208019db0c24b4801208123370004b0803e08002c552d68c803a074b800428083d4ed0000d0815a85ffd40018093fa9900000c80302f346c00380807eeb00720480662091d000a00f0ff000020854ec90000c4811a01a258005e080009d04c2cc8014080017b080020901033d004050ce44000808049df000bcc80220809b350031808012054a1400080800f67021d0480ac,
  0x2261f4000c452244008c080033d004864804c0807051000b348006080dd350007b08050080156b003650803c107758001808072170027b880180418a800b40800b15012d708082c07aac00e60817a370004a0804ca7dee801920929dc017c3abe8400dc08000a3080024b02f97d01ca0d3a20022808014330cfe90803a080283f00858c8014080076111c4dc800c03c8d4001c329514000c08021b50e50ec800e24b33000040228d80024080d50d002ca0800e0801073078554805a080b3c500481080160800e3b7817ac828a0802e3f004f10819c07c8480056080312d02305480de03b6f000e80823e0004e048b34002004d27c0016040f0800240a9bf000b408b9e3700007880f00800083080015b21892900c0083012b0002b881ec9d81b00044081e0070001488094a9d94000020800115172354800608007db002c5080160800095080051b0472d50008080a9bb0033c48006,
  0xbe58000100800aa9061da0802a028a1c005c01de54007c0802519010d94800c080038f3bf57480a838d6540024080dff30018e480120841e630001f8809c169a10002c0408c8000c06afa0009405710800120800a49007134803e080931f01035880b212c924005008005c923a76c805a11f8a0003aa2e0dc0254acd39c018c23369c04c21e6ef80006169c4c00401bdf5c0042080009d0b22188042af45ec002601d91800180800ffb0275f8802a084cc9f0000d4800408006110089648084030cb4002a0800c77083a60803c93a8d80008060ec8001609348c004e080153d07161080080801f9d00178080a03936c0002c083bc7b000508801e029854006a38e728003c53c8e000480801f85000ff0810e08035ef00684c835008006d900d72481c6080a673003a38818e0800e2133287c800c02f2f40058,
  0x3126a800321142840076c495a8027208133790001b48060080034702c11480a2080127d2d5740801c08001a308006110149890072bb71fc00120800d8502af0080080800acf006d1081420e7d440110080353b003d6c809c080025f08002b300abf5000a08003f501b30080020807187001dd4800608272e10000b08054084cbf50004188268080ba2b000eb880b00800c61093e7880280808b570001c8807e08009ef009eac801e274890000eb330cc00b808002cf0e3a3c806809fb84001c01a0040014d2cb8400b808001a308002bd00fc25003002c03400240828ced0006fc801408450f50000bc80520877da10000f0801e547464001403d004004608000c5080010f0b400100860805c3900091c80e41c8d3c047209139800080cd2c8008e51a11c017c0465dc005a08000e9080029301d511008446d668000a080194900117c800c55830c012c08001bb010b0c80187590840014080032b004ba48006,
  0x852f6d00003c803601bb1000320d6724000a080b48b004c38800608008cb111264800edc0450001cc28458001208037c901de5c808007a75c009ca45594001c0801675007a7c806e085418031801e2d801da49006c00460800d79003ca8801e0804d29002dfc801a08015b50054c8802208308690001ec8042240240003c4946b8006c6785700080080080f001c70800a0805539006b94800e4ae7c000c40877f80048ce4be8009e5e5ed4015c08010af00d33480820bfd90002409243d30000488024080008b08000950302a100ae09c642100000c801a08005a7160490801c01d38800fc0811a950001e0802048a9a0001008001f301d58080360e580c01ec35d4bc0012b6f0280032ce5d8c00460800fad00463883b60e4d24001e149a800058032eb0002c0832731000058803c12a000002e0c70740096,
  0x4cfbb4001a279d18003c08007eb00e7e0801e091bf400542499f400880a196400fc08006c5047bec809808e414001c08006799804fc800608001bb00c0c0801a50aa54001c08040df0011648002080106901f3708010080035500c030803088773005a2acd62c00160a7e200026896444002808127b700030c804a07829000c60af64c009c0800b93001724823a08022ed003ba8811a08004eb00634c8076080029502dc48803802f7980004080359902982080060934aaf000024806c08000ad015e4c802408036d100114c801808000e34d3cc4800608083a7006048801a0e2d3c000a080c019002f10801a10758400360805d19004d508064080009d07c338806208bd5b300007482943a955c00942f333404a61e47680028080023b080026b0084a9002ac9303c000603ccd800560412b4005e08071e1000cf080ce0808cdd0010648046080051505a6d88006,
  0x80003b188d7880126a0bb4000e080042708004fd00c84900303357e8000c08033a1000a10800ad6b27c000808001190266748052054fa8007808019ab0008b88030084dc8002a081357d00114c804408041f9020c74800a03b35800480800347040d288002ad13ec00ae030a78014a080273502d1fc8004080097100c45c8110083233b00005c809c01b65c00a208058f101c1e08028229170006c080016757cfd8806c08054370013e080c80846853000070801802726000162c33c406a42ac1cc004c0319d4000c06626400141027c4001622e43800e40804b6d00e820800c0807ef1000b58801e86de1c004e080e6c5000f90800608005150195848002080356f0042e0800a7fd3ac002a0802ac5001668801208026dd0c957c8078081ef7700155480680a90340022a3209000b40800af3004f9880aa0b452c003c0801b6b005944807008002dd194c7c8018,
  0x80065b003378801a08007eb0ffbec804208374f50000e080121687cc00100462540054080bfd5002f348006080101f0735488014080472300200081da08007c33f8ca48016080006d13bf608768080091d1ee790800e08010790023ec80580825dbd000084804225a40000200314c0009408003c7a58e9880185761f800200be7d800585aee08000c0803aa5005b20802c084f32d0000688024080012501a6c0802e0aaa3c000e3b6498003a0805d4f01effc800208012fd05ad90801c0a30c8005021d508002e1389fc00ba08000b5080026b06fa3900560800a6fcbd20c800c080fe41002d1c804e1c23e80030081e3a900068880060bbed8d000004803610e83000060c3f2c00e45d9e8400ba08088930071f8816e0811aaf003e9c80960800da300dea080048b5198000c0fca8000300344a00032081275b0016348124080e053003e1c811021805c005208008cb0254d084d4,
  0x65271401b008006a301a9e4847497c8ec02080801aa70fd25480a20806cc7010530801e080546d00117c803808019ed000f64804e08036f70026c8802a02fe7c00040803b8900de248090204834005a3548b800024156040040380000390fbec800608007570035e8808a24fb0400f0283194002a080004f03750080020806a750009bc8058080368f063a74802a0815b15000678803e5f3644007e03cc80001e080098500391c803a080006b0800097cbe231001e0804ecd0019bc80360f3438006e0ca7145000004802841eddc0062081116d004df8822608066f5000b7c8054080564b0016a4802c1d1bb4020a08018f50057f881a2d960bc016a704cc0013807b49000242745f8000a08580c003c636cfc00180994d4000808090c100a564800a025f080002080d1bd000934802e03dae800d8074d7800300806187001ff880ecc4b5e00004,
  0x17051803a2280db40064081544f0000e4801205c748002a0800fef0ceebc801208043eb00a3b0806c080074b1a7b888036082a7f30002f4801804dacc002a7d06b80014080044306ab80801c081683d000108803c05eef0002a42390c0036080092f051870801a080a49b00896c816c50325c009079488c000c6ce2ec00020805827001c888024304d80000c01b4180078080521500197880ac026fa00020080f40d0006208018d0c850038e08032b301fd7c82945bcefc008c2f2bd4001608006d900304880844c95600002ad2684001c083534d000054801e086e95d0001988008080a18d0010b88016089f17900002480ce080013301f5d0804808002230bc840800c29d638003008000e5080025101ec09000a0800eb700c4a480a40806073001d2c8022080107b003e888050080059300b398809c5a0ad00028080006508000b503c601007206a13400428b10b80056,
  0x80007f04cecc800e7e233800343b9010001ec814d40014081b67d001c7c8010080d565001734800e0567b0000608043a5002c248064080d537000834801e1b6a20002a09159c00c6080283d000780805a08004cf0103ec8008080361100cbec805210a298002039ca5802800e2638004880cfb800860803ca700928484e459363401c208003f12384d0800c080cdfd0013c880240974d0001408013f3001198800a147b1c008c75e624000c0800c6d020314801e5a480800ea9bd184002e080095903bad880502380480016080d09f006c548024080045d0050f480060862a71000288809c01c02000cc039768002c0806155002ef080a2295e14001e08026f5024310805808027e30045c08018089aa75000030801e080ac5b0016a480380b8c4c002a36e6b000ac0800de700175880b61a1c340102a285a8003c08611002dc,
  0x8316030001b0803224949400104da0cc002a080003d177bb880fe01a9a40414cdbcf400469911b800980803635019ca88046081e8cb0017ac805a080491f0091c88026058f9c001008000e500fbac80122fa3a8003208031b10185a4801ed27a4800640800d037f03208044080155f012cc880fc08003c713c96080e44cbf580112113fc401da0800dff2e0c8081807b3a80009c165fd8007a0801a050027ec80360801dc5025c18805404e14000042555b8003c0801159011c408164044558001008008f50e4be8807e5d7f14003609f93000380ccb00001c1b10f8002c080259309919080480802e1f00ba2080d0254dc0026c72464800280807d1b006c7880320800b93297ba4803c24a10c0088099c8a300002481a001de9400ba675cc802b208992c00520806b750053108038080079f059200811e02b7040018,
  0x8001df00eec080280802e9700b6d0803c080033700499880e00800cb928d4288054049b5000b4045278014e08006230046bc8426080088309a8c0805a086d45300006c800e038570000a5542bc007a08069f70006b88028080166d018a38804a060ed400180808ebd000a54801808014a10b39cc802a0803103007cd0808208016c3157d3480724345c802dc08008efb48d90802030ff10003009f970001610365c001a082413900013080d80812a2d000400803c03e5b8001208006fd0f884c800c01dc6c0024080002f05927c800408020c500771c801a0801e3d000988802262c664004408009ad001b3480e208221b1000c488014083c8050000b0804c4e2fb800320d529c02680808a0b000a8c807a06f1100142067c740132080ba170043f880300803af3002a48801408009c704d560802e080013308001cd01af95001a099c50004808001f7080044f00ae41004c164e9800385eabe80094,
  0x80164f3045a8804e08046df000504803e0bd970001c0802abb00121880fc022b00000e0800ffb0044ec809402184c00c839ad5c00d2245a98002a0800ce3059d7c802e06e3e8016208005cf2d180c80b008005513aa1c4802a08004eb00382080280818f37000270801a080dff100016c80223b40d8012e08003fb003cec800a0800b4702a978804a09fa04007c16926c005a09244802f00263d802fe09d38c00da0803d750009b8802a080159101106c800a320370004a08003290046e480060806443009a1080b208007cf00200480e0081230b000c7480ac08004bd1e61a48030083753100054c80120800065036330803210000433740ec80120b57b21000008800a0804e2b012aec806ea1a088004604c9bc015606a0e00030081f3490000c0800e080d7cb00069480300a2e23b0000148028080015d77aeac8014098507b0000148016c0552000260809373000d8480300824cef000124811a,
  0x804e7900eb74808c0509fc003a080013907d1908018a26a80003c08007eb03c6a88012c6ec1c002606a928001e21091c011a0530680070080cfb500058881980730080170bdd9b80012080089b01fa84804614fe0800de087924005a02bdb8012e08027b3000ed484621f9df8001c03abc0000c0808ee70004f880067f7394002629fdd000540ec278000a21d3d400120e61900002083fd5700054480120988d7700002880342cfca001c40801229012e98805808000d31f6548804e0d7b2c001e2adb90005c080e02d006628807008000670d3998806208000e9080013901981500520221d00006080868700b25c80080805c4701696c802a4645600004080017f043278801e03ffcc00140888a4003c0803c290004b481180830b4d00005480bc41d61402140802bf3000eac806023e9d400620801a7d000e688070,
  0x80044500985c802a08074b70038008030070520007608004fd010a7c8156351378013e0802f0b064cbc80f8212ef4000a080151107783880240809a7f002f408026080115f00118c8084042b540004021bf40140705884003601ecb804f8d41e4801001590780072027da400080d844c002e0e8b18002a0800a1f2690948050082261b0013248012090904500002080060874e5d0001ac811407cc7c021a080010d12cd08803e0ec73400160826b6d000b70802408016db0b27b8803208b3cb100001c802e02a61800422caccc0012080b683000420807857bb50004a01be0c00fa08045af0026b880200c85d800940800b8d47910080bc08018d917d65884f8278d88000c080006b08001192786810046080013708003ad021685001a08189d700014080041da0a8000e1f1c6c008294de08002a0805c0f0038f4802a08ea1ed000030800c080022301c878804e,
  0x20b0b8018acb44bc00200800df300283c80660b210803ac0804717049590800817764000343b773801701352680082080020901f20c802608069d300024880600af1ed7000008806c080087101d11080640820f5f000c48806c083a95b0004b080080ed5200118100002f078cf0800608001d300af5c804e20d108001a08011d100101c804209db10002810698001fe0808a5b00801c80388c03840036080384b0218c8805e06837c001a080cf9b00062880b8080bb4b00b178801e0cfaec004808005cf45888c819e080854b002c4082fc04ece80046080b1f100347480b4081246900033c800e08012410412b8800c81fb6000040328c8007e0395f400380804aed040984800c08111e9000224801c082bd470000b4802005f78c002a0807a2d001168800662c38400d08a702c040808025bd023b2c8026083a9d90005c0800a080015108006a10181bd001a08090370015888012,
  0x812973002394805418ac4400a4035e3400ac08066290018b48026080052f00623880582e8fd80014610d00004608017411ce51c801e2bbdf8004a0825d6f000734802e08005ab080068300322900a4080074b005e0080545d64d800600862280006080037109bdac804608000bf08001190e100100140800b150520a8803a04d8a40020035c14001e4575b800821202640018420eac004e08012c1002bf8845caccfe0046e086389b00008480500236ec00580803533004b3c803c08000b508004d504d6ad0050036d6c00300827240040080004704fa7c80020801307002048806a08000e30800617024415002008f1a4000aa1745000268682ec0048080132d000ebc80844faef4003c0803d6f02fb1c8022080115f0ddcd0802408005e70734b8803801b238004827f8c80024027160001804a9b0000c08011c300c818800608112b7000154806416a97c00fe,
  0x80a0ab00173480800f230c002a0804955000460806408003290a87c8805c02cc2000c005ff6000ee31595400ba0801acf16791080d2523e84008607862001680fd73000640801a511059d8804808005654bc07883b01f8e6801920841f810001cc815caa039c001608587290000f08002031d3c006008021e5006ed4800c0ffe2400586d6914006808003052663fc80282b79dc006cc0060c00300811b130028a4803608007db0024008062098404f000014804e3d3760000605cf74005e082e20d0000a8800c080018d015cc0808c0985ed30000288004080eb3f000c60802c0800fa70022b881cc4637d000c20828ae70000c4803408005270056ac800e080161b009ff8800601f1ec006a0a48080152275e9c05c220a06000203d4120006001e820000a0c042c000c08032cf017f1c8006080090504d0b88038074d280046,
  0x6a739000120801db3003f64803c068adc01a802c34c007e0d9f680054080027700fe4080800803e65000dc08094d2d0080018076c3804160802851073574806ac295f8003614d2c400200801b05000e74803c11b174001202306000240802c87000d888024057cb0007808001a5053de0804e42dc34008e08003f106466880a40801565000c2080f608000c50288d48016080fb0f000738801e02121c00020800419013c78800a07b7a4001a671b000012037f6c001608045310011d080120812c6b00024c804849398c009808196d300028480e208010e7011b68802c1a21f000de08043a900052c809408250eb00008484b60d49a0000208050d5000a64832e33780000260b7cf3700000480160cb9e800360800af3001a34801a08028d90050d8801e080064700af6c8042080006ba8b948800a08173170007448032080244d00efb0808a0800b290024bc8034,
  0x80097701fac0800a0800a81010584801aa312b8007208002693b81a480180803ec3002fec8040d3b81c0050080038f009974803a05feb00048088bead0000c080260809fa30010f4803a08000c5027a80821e036efc00e808059990035dc808408031670011c4815c05745c01aa080afb70004e080f60800e0900872482d008005090d18a48062081a797001ed080665c200c00040800a6f2290bc800203df18003c01bbc0000a08001fd00bf7c800c0b5fec0050080236300077c802408011451a508480362ce5400030082d200052080fe4b00054c800209d6837000008803608003351ba81c809a4d314800f808a61db000028824c03dcd0018c083b8970002788154080475d02313080260f5044000a1000089ccb13080140807a690022e8801c9f3f30002a0815493001b84802408053810006b48108080017b0152c480660846f970000a880ce08004090037dc800ab71998004a6e86ac0042,
  0x80397d0050bc8040081bf3d000ad481500499a4001a08010e70062c080460804db30354e480540822237000114806808a7ac005e0818875000a80833c2986c8000e08152210001948004072504020001ce1c0102ca77a001aa08006d30a438c80a60800509134340817608002a14183fc80180804115000ac4801021d56c001e0800b1151e658800613b2940020080187100415c801018a1c4000608052c9013410800e080a4ed0001848054084962500022c80ac0800d2b08310c8060087aa0500003c81ee08072670040288060080114724c188800408429130002708018080010f080050302fbe10050b3aa00002e0b6a9c072e080079d044f38807808e538003a08000c102225480120802209001d40801e08059e301cc74803208003a94050e08028088dbc9000030800c08092ad0070f880080d2448001608002f903f5348048080004708000971bf17500147f1b0c00ee080027700ddb88122082f4a70003ac804e08092bf0029388024,
  0x8004bd411e108060080166d001dd0802a084663d00003c834a8c1e68001c08000b512bd30801818a08000a8095cc6b0000308026080111514341c8256080085303f6a8808c081cbdf0001a0802e424c2c01220802d9d04dc8080821ed80c004e08003130b00a0802005b06000189bec3001800535d00102080064d08113c80720805a95000658801008010c10c1ae8803c08003ad62c730802a0f77640006080300d034650802c08003770068c8800c08d0229000020807c08002ab005868803c0395700090080013700fb7080560826ccb00078480e808099850001a4819a080028101e460804e08003c008e0829b19000348802a0836b810000fc801eafbf7800c0059298053a0850dcd000324801a0801e17069e90801e2a7964005a0800649022e8080280800a57002c7080060801eef00659480506688dc0004080c89300354c801a08053ab00aad8801201c4cc00068d0a28000408000a722c6b0803e,
  0x807087000b7c80845d2afc007e080f961000510805434d92801c819960802ae037d4400102e3bb4009804fba4001060536400fc08bb6db00003c80203220ac002a1718c00036110c8c0046934cf8002c0800277205e10804e08000a3052e2c800c0800821092204807612ec1000020802c770027a4802a08077d5010408806a080005307cfec800208433f90004a0801e07d5c40030080b8b70012d4803a07b2d0006008ac13300003080f02086b000cc029d480098031718024408058d30010e0802008531610000e0802e02a4bc00a2080010f023640800e08d274025e048508002a18b264002e034cf8004a35db8c00d2080049d13b08080640800943025fc880080f0a780036490f24004e0abf20001608000e90677948054080dfc7002acc800e01a210001c080199900c6488122080006508000894a987d0052,
  0x800f312d3108800c08000a30339008054118e180008430708006612f964006a082a30100070880080384f8000608024c5000ed4807c0c723c001a0800ae7011aa080640801a4d19948880420801a51034d648012080118d0182d0802a080119b01d1b4800c08059d100804c803e080a229007dd8807847bcb8009005f82802ca74b57c0166080088331bd9880d4080166f000a10815c0247e8007241026402a6048398001208001f30399a4801606e8f800301f678800184760b8005a0c728400120806079000db080420800097034c2c8006087c8af0000c0800e0aa5ac00280800d8b746d2480d464c88c030c30ab740046080015d080035900c19900180804109001188803c080009508000ef028da100444f4d0802280800295013f4880d00909b850000488048080c037009a688006080095589a2c4800202a2c8001e157604000c085e17b00010c800608000ef081268800a,
  0x94348001c08004553d6e90805008006ad0493908028081b7ed000d208020080baf10018e080300800061080026b04970100400800c7719338080325a166400100800eed003624805a080010f06880880ae0805189000ef4807e6a2b1000e60800d810ca9cc802201f9e0002408d888001e158c04000808004c1d0049c80420e8a4801e00872cf7000038801e080098902f2fc806c026a2c00284588ec0092080254f0a238080a60282cc00420800fb50973b080f80806113006140812c059f680208080109300af3881b8080097730c568807008047a5000e8880180826a950000d8802608075eb000e0c801003d76400061198e000540800a6102a6a880660ffb04013adad208012a0811f0500048c800801fd24001803e884007808829401aa080079f231d608046091f2af00003c8162080118303ba3082600281f000160800565002cf48050080983b00a024805a0801b3101d930807c,
  0x7275c042e0bd9d0001808000a70166a0807c080aac50010f8800608001df01113c804a,
]

theorem S0 : RSFrame.seg 52999811000000 52999811998330 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410104114104144150445154045044145145114515514455145555545554505554115455555555515555545154505144555554555555555155554145555555555555555555555555555155555555515555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999810991808 0x0 D0 7552 = true := by decide +kernel

theorem F : RSFrame.finOK 52999811000000 52999812000000 52999811998330 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410104114104144150445154045044145145114515514455145555545554505554115455555555515555545154505144555554555555555155554145555555555555555555555555555155555555515555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999811 * 1000000 ≤ n → n < 52999812 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999811000000 52999810991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999811 <= b) (hhi : b < 52999812) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999811 52999812 RSData.cov b hb hlo hhi
