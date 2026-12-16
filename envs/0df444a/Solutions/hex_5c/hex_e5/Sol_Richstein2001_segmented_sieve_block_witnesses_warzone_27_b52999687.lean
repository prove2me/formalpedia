-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999687
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:05.991482+00:00
-- url     : https://prove2.me/submissions/24a9df04-25f4-4a1b-ba0f-dd80cdd74e8b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999687. Every even n in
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
  0x1fad4800140353b0000a2e2d44003c087272d000024800c0808c890035ac80a4158b040010080cd09002e2c8086080015b08001b70c1b5900720807e7100412c800c64ba04001e0800199080025704a061003c0811de50001b880461ed32c000c081acdd00063c8026080025103482880340818017002550800842950000d00800e5728de208032080a0e500280486d008021f10d971c80e685edd0000c191378005a083211900050c801e083a991000068806a0b609400142ee6f4004008020ff00bed48044083d921000314806c0995d400180801307011fd4805405c84c004808037f700051480720806521000620800a080164500213c80080cb2fbf00000480520801e25009c488012054a8c00203a6e64003a089d7ad0000c0800608012b300258c8002199c900022080047f026f64801208002950076f88002082f1cb0000a480280add0c001e08219f1000a68800608008ad1e9ccc815808015bb1a89049542,
  0x21018001a890fb4005417b6840034aa36f400920804111000eb0813608057d1013fec803c08d4c8100003c80080804801006364800c08093ef00062c8012081e2090001c081000802b8d0702c0800e080051100d31c80ea087deb10000708156080033500a87c81d4753b6c01600801c090ae0cc8374080178d000d648042278090001c0211f80020022958003a1baeb400a208000df08001150295210012cf11f400323bbdf8007e08038dd0006348070080015d00ae9c801e285780002c080440b0073b88028080575f001278803c0807e73015de0807e02c2a400260c0ae8000408a6f2b000030806c08006790056b8802a05adbc0006084b679000048803808005177ed50880420809c650019b4800408f051d00006c800808024050015748066023600002e0cbb7402d811c20c055608108730001f8816201b5040014430fb40006032750004202f92c003a,
  0xcc824004005171400920296200156080aba700085c821a22bcc0001409fd2e7000008805208029f30056f4802a0431a00026084f2110001f4803401e87c001408006d9058abc803a080006d18885081700636d000101930b0000e08176d70012dc800c0800be920c7a480c047bd0c003a08028490a69c880cc080051b2b0ad0818e080285d0393bc80fa08003f1007e008060082324b0000c0800c036ee8001e4e9f6c002c090e6c001808004190800493011a8d004608014cb0b0868801803ba180012083c49300003c80a40802fa500b2b4801c080289700f414803e51dc2801f084e658025a080f2bf000fbc8024080411502ef34802808003fb00ddc48050080135709709c80de272e00000c82ce88041a0801bd1193d6c80a608140570011b880180284b8001e083dea100006c80300800359b9283c801e08002b3dbc3608020080158f001120801008af00001e080b93b0017f48036,
  0x16104c0096080ae67001cf8812c0811cb9000b1080925e8fbc001c080021d2d0b348036b67bb8003208006c50040cc803a08001b1031470802c1e182800180a908e1000008800614d6d400fa08656930000a88114080007f03048082dc08867f70000a8800c0805c51001dd08006081ffc1000294801e080504700bdd88036042e4c00321c5b9800720357a4009608007c3038698802408068590077c080300948337000020802a01af74000a080019908002c5015d0902900800d2b011cd881421e462c00c61534980014080011b0510e0801c08000e3080025702a229006e0811940006084100007c16a0b800200be168002a0802f29002854802a0b34a0004008009f5026ee0802c080016f08006b9010fe9005808006f700430881eca00a40001409c399f0000088046dbce1c028a0805dfd010e888034a71510000e30709c015a080d5650060c080c8072a70002208001fd0218348014,
  0x2f3d8003c7371d002589acbe0008a0b5394021c10801c0384080043f1e707c801608040a3008ee08024076098001e08087710001a4806235a0f800460812d250008dc803e0800c0700db108012081205b00097c80820801885007ab88006080260b0162cc801208028670035b8806608024cb00078c803615d5c000b44e5238003c04956000181219b0004e081540900030c802c0800f43027cd4802208002f978b2f88086080028355135c80fa08001d30a4aa880c02861e8003808003cb003c2880281ac95800800800161045e0880660803c0100349480ee08016cf0142b08038031760001c08078d900175880980806ebf000458826a0801ae316883c822e0816b49000cf8800408002930d7700801208006fb06ef1c803c08021730027b4808a0800107021ed080680800e870a2980803a06249c00f8032ce4013e250ae0002209294c003e080e7530031a0800a0806f0d000864803c,
  0x1ed80011608700e10000348154085374014a0800bf500bd18802008001a502ad58807c08003f50b86e08006080103f082fa4804e0803bd1006528802a080037320fcac80da08006d301805080a8c081e00126080025f046c7c821a0804453000f6080247b0ee8008c080082900200080240800edb514dd8803a080050b018e4c801a1408d0000608019a9000a848022080007f0dc440802c080094f15654880342f8e00005407d32800900804c99018918807e1a01fc010a094e6800a80e615803b8080022d00c438c01aac80640022178dd000ce06629c0012080103d008b3080b8080188f03ec4081ac0676d8001808032350056f8800a0800d1f00408c80a80c4164005a0dd3a0002407ace8005c08013d9039260800a080274d0009248066080e7df000540806008020c5000d80801ea7a12c001a080042701ba10801008008c3480f3080720820af50004bc804408000a30a581480de,
  0x84cb31000030800607effc004e080229f004f088014071900009c100e9800400801091071298803008001c90b8a8880320828d0500008c805a7e8330001c7a67a80032080043f00587c800a08082df005e20801e080501b000b34800608003370849488008080179505d74880060708440016390f30003c080e071002328804a0809bb1000b6c805e080070900262880360800a9fa061f48038c195ec02944eb88403063cc57800ca18a53c03201f7aa4005e080b92f002208803c08008bd001e308048080015d027f6080260812f8f000b9c801008413fb000054801a0800ce302b480802804e9300012080176300bc0480200800a3120dadc802208001d3590e0880260801163005e0480946188ac000c0801d69008f1c801a266f08006608002d700931c800c08012b3005e1c801036654c00480803b1b05904c800e03f6f800420803ab70008fc80640800a75021534802008015250d897c8106,
  0x2990f4004201da60002c08002e3030938801803b8e800420d5c9400580937b0f000024803203d280003408000e9080013d147c19013a037bdc00060eace8006008009c7009bc88094080a5c1001170801e0801549009684802a08002a517aa20803c29c1d8001e03753c003c138c9c00620f6d3002dc08022670023c880cc04db6002b2c8b15c001c08079cd000a74803208044170078e0802e703d7c001a0805bfd00c9b0800409c1cff00001880f008507010000d8800c0801c55000ff0802a0d69a4005a8d72a8008c587b70001c08166190008e8801e080006d069b0480200802807000ee4808e08023d50a2d208024080007f074838809809d4049000008801c080082106ced0801e2b52dc000208001150d3570801e22a57c004e0869bdd000028803c080a6c90004608012571b3409a203a3e800ba01d344000a080008b0c5fd0801227723c001e,
  0x5d10e0017a06fb1c000e05e070002804a70000c60801d8900af748026080b11d0014c88096080490d02c2f48012179fc8000a0835ee700066c803808054350002b4801e0809a750006e8809c08000610d1ba0803004378001900842bcf0002a08356084b9130000c480d807393c003c0819a1b00136480426a8a48000426550000180842d000080800259692bc080280800a9719e150800208012bf0029e4826a080044f026b8881860c8654001e0800e59356bf0801c19b37800180804043000b88800608002a501035c802a080268300061880181182d80014440770000a080118300123c809c037f8c002c6ec534003c080836f00025c8042096af0002208000ad10977c803c0803f8b000bac801208ab091000090802608001eb1224ec80961a1b98007073c09804880802f4d058e3883ac06e970001e08002230537cc8002080f5b70006d080280800c258fd4e0801e,
  0x8303410004a880be10c134000e1479800028080037716899080320b5de4010608002510ea9c0806203863c0046080decd003870800608003df0048fc800808007b52737dc802e01be58000e284d7c001e08008cb2316208034080007103aab881ac0b28a001ea01ed440246080a231000180826a080016f0111cc807e66af50003277e754002e0d49d00038037780003a2c99ac002a2000005de007880120448bc00020811333000550801e36ff4c0028080061f9da81480020b6000005a0800971766b4480e80800611086acc80302b0bfc000c24f1d400680800d8d0415948072085392f0001d081fe03c97c03d0080011907f6a4800603c0d8019e03bb2c003e052670000c0801c270e3bd8800c4e2cc000580269100044090f56100002880782bb038000c08008bd002480801008013af0812a0807208005650696e4810e,
  0x19e4400120265700004036dc800120846efd00006c80148e910c000c03cea400180805c5102c78c801e080659300ed6880363f5384003410f74c00d208016a90adc40801402bda8001208014a1000cd4800c094e4e900001c805a080e22d0001588166080552b0108cc810a080025735b5f8847aac7824005804a91c000c0800053080040f02bddd004408a60ab0000a48016081d65d0005588062080098f17a56c800c07f18c01bc08015bb059c6c8088bab73c00060803c17065a188002023f54000c082e44d00046c8018080195113e17c801e77b36000221589dc0020469b7c00e20802e030a7b98804819d658004808004fd0186d88026319484003a08000ad61663880540dc170006219fb34005a16bce800460818b1d001fec81b8080030101717c8238082701d0000b482420658e8007e01c874010c60d89c00140887089000034802a,
  0x1e6240002534d3000285bde80002408002dd18e1d880c8a273a800520802f0503eacc80247fb0b4006617d270004802b9e0000208004c1028e648090022d3c04c8080018d0120ec8042081651f000cb8800608034570343ac80765e4eb0000608031390056ac80480804f87005dfc8072080bdbb0003f080182e8a80007295db9401100802ac5057214804c080016f2c444480500801a2f000f1480962617b800fc02bae0005252b5940012068ef8003022eb880072124d0400240bd3e4000c0800853017c1c804e08000c7080026b013a8900c2309aac000a223c800036193d64004803f00c00300a64b3500000c802a0800b7b0a16d0802c0802b99001bc8803c0800593004000802208006c55fe41c819a080033b0062a8808208002830120cc82de0800b030d91c881b408082d500066081ce9f76bc012c08018c7270e3480364224000026,
  0x804f3f00044c8004042abc001a0800f4f0d1c90803a08000a308000e3026935000e02b5e0004c08001cd05bbd880c827dd1800100811e6f001e18802c08001af5518008018029fb0002a3b8f84022c384d5c005c080357b000e8c80100260c400b479be4c001e06a2d8000e01eb8c001608ecaa10000608030db0000001e080177703cd44805601c258003409fe7000120c3264004a085390b00009881063405b4001a01ede8001c03d380000608150f10007a48026082604b000088812c080509f00095081fc0fa2a801760ceb34026ab6b018017e099c3bd0000248056080002517a6b0801808c2c00078080285d00ca10806a08009890fc51c803007fa340018081432900081c802635e8a0001608070a50151ec80ce2d068800d2080700f0014cc8046080009d346a28802a080444501c3a4806608005d50029e88032084d8970003f48028,
  0x3486c00020802615002e588010100000bd75a28810e0801a51001284802a25912800ba10ea44006834879c00061243b80084045f10000a4400ac032a10114802702ad9f800143b912000300800515003ec0804e0eac2c005a100003d2398d0804608001150cb0ac800238ce60002a08023a7001b1480223969d8003c08001c109d4d08032085d8c001e0807ea700a31080a008235bd0007b0800e01d50c008424b494009a080247f11b038801e0804cfd002a0c82d608010bb001470800808a99c100002080521162d40032082a9bf000158800a0800c4101f41c80ae01ce480084081bce30001e0800884d930007808002ab005720808208009c702175c800208021950273f880540ed7900072080384704f124800a0805e4502329880187a9f28005c0c4070003c0cfba80096086f18d00016c81d4080314500100c82441b479401e8,
  0x887724001e080120d191f108048081008d000900801a1d0e84006623ea00000a801ce4002a080017f02dc188024080031d030b108068329f80000408c96910000488156104334004a1926f8006c08015050066a0810008018f500d0e0822a080064d011a64801028443c005a08000650f3288800c08008bd1357e080360873673000054800e180002b0915f882aa080024b20d6548048092c43100000c8006acde08000601c194005006650c000a02ae8800c8053018021a080001708003d10af43500382f1fc400040711cc004408080d70178cc80b208024a1002640803e080d1570001cc800a080416b0008708014150fb80040179898003208006110165648018046e0401da0800529621dc082aa0803091085c74809208009a3da9d28803c969fb000b209b52c005c13bf64004e08002f900cbd8805e0800c8900f71480aa036ef80012c9a84c0034,
  0x4d39e40066051328002e0802507000a1480783d30ec0522de2238003033bdd8007a087c9c300007c80603087340016080ed3d000558801a080010d221e0480040800b1500237c803208009490047f880060802bcd074fe4800615d760001e08018eb0b8eec803675b1c8002a082d3cb0000dc808a080246700fcb0801604833c000e33bd9800420801d39005b548292080032903f7e081b0182040004e085ced5000084803c080186704677c802009761c00182b31cc007616ee7000ce050e64007208003d715d430803a080077900245480080d018c0048084dbf900017c80720801183001d18801c080a3010002a08006080210d028d7c800e1c6bb8006c08000b501612080c60c22c57000004840021e28c0038123f440034080c9bf00030c803c7958c4003c0800a1f01ca34812608008232d4f80811c080035503bbb881ec080458f02c8d0801205da640040,
  0x800be9008368804608007eb00210c802605fce0000408001bb08008cb008d4900300822b4f000438804e0819c130001148086397430005a08e2bc001251c0e8021a030294003c080099b0033e480140800ab500fdcc80480bcc3c00a80800bc343fcdc81ce082841d0002a882c455c0600246082daa30001cc80124fa7d0001031b6f0003c72130800120811bf1000a448024327204007e100001d080008317cb5100500800abd001d3080580819b9d0002a08012080e33b000564802a76b46800420806be100024c800e1d4a18004c027cf0000c08004550052f8801408003f101d330801c0883237000108801e8afc54012c0815e3900018c808626a7a8010e08007c91a4124813c0aaacc029608003770195c880340803901019dd080064a65d400320800aa92c884080061248ac001c0802e7f003d44800c13416c00420800259d981e080540802e0d040f68803c0801d5d0ae3c08026,
  0x95760f0000148012b14358000a1062fc0056244f5801020370ac021066a904010668722800f608000830f07d481ee0f7460004602b64400260dac7800be081b5ef001be4808c0d1254008aaea6600040a67be00044081f55300098880941a64f00014243c28006a02193c006e11caf800a00801a21003df8800e0800f6b1899f480160804a41000c30802abc67b4002002618c00180803a51006a848010080102504740c8030097c71100000c807a029858006c187d800240032b00033a10242c002c08020fb022874807c0868807000084804808006f110814480a8080226300f51c82420b6c3800dc08018ad0596a08026065a340054080258d001e94800602b3a000160801a89132504800808c4de3000044802ab09870003a0807fcd00054c807e59ad20001a0ef36c0034080035b0de2948026,
  0x800119058c8c813e080478700edc0811c359108033a08015f70f132c835c0801a69000e44803cc5897c00402742cc003c6f081c00440800649067afc801ca3e0fc0002332188005a080010d210b748084ce0e84001208001195d56d880400841fbd000498802c0800fe91a4950806008022f7003e9080d003d650008046e5b0001808044f900a060801008002d701194080120801837012ccc813202683801520a7f0c005808041bf0005dc800c0800ffd0058a4805c02a85c00720800515018e9080a6080684d007e6c818002b044041c080d0ff000d8480120835ff3000068800608000470648ec80c402808c001e08001df124b48806e085f297000154803c45fed4002808002ab05cbd480480800da30019a4803c01ce9c00021c5bf800ba080085f37cfe48064765f840078080051503f4bc80020c4348002808f9f7f000018815c3480f0001e08001b108001d307d58d008c,
  0x3b4750000808002cf0168808010028920002408045c702479880080803f0d0037a881240e6dc000b63742dc04fc01d5bc000e08004eba6dd40800a1ac43c005a08002690067c8805a080378d00339c800235e34000280811509001410801208000d306528c8032205e38011e080078d452b5c801a080260b0815988088080013300f078802004df1800340802c3500114080a8085afc5000090802602128c00460801e3d0163c8802602fc8c0250026b7400a208187f70015a884b2080179f004cc4800402fd6c000208fe16b0000288078080008b372f588058080bc41009d68803260b14c002e0a7778004a080148d3600a48022080100300414080ce0ec3b4007c0837fdf0000cc805c877e5c002e08000b5080023301d449002041d6f8003c27212000100516c0002a17d6e401100d804c001610a3a00014029878003a4645bc00e4,
  0x802b550660e480360569d0003c2788f800a4080f2ef00377080a2080002f08002bd35e33d001e080023308005c9008b11003a0804fb7001404800e0800815003b80815008416150000e081fe0bc67df00000482d6037a3800403de5b8001e8dea54000206da38002a1ba504003a01ee10000c1e08b8002a08014450f626480240801669000fb48018080007f03b28c803c080025700e58c8012080ea4d001e3080380254c000100c282000b4035da8009c080001d08001cd192301016209736f500000c80c805406400040800c7300cbc4805a7d1c30003608019db10290c8030080240b126e3480bc03e20c000424f1a4005c0800095080018503274d004c0ea27c007a080014b181c6080420291c400ca0806e15001f68807a0800d010014e4801013c614002c080052900f52480a01f0404012e10c6c002d6026c140016393c780014080f9e900034080161bf1bc0042,
  0x82de2f000364806095662c010e49c898003c08012230399e08046080004f1681a4802a0d74c00006613d64000c08165890007bc80d4093b8c04f8080560b00b21c804601d5c8007e080013d0229d4805008003e50ac7748034023afc001e0806b27000858800c09ed6000a808005154c0ad08042080065500f17480a251cc78000c30e1900002086aac001c080017f015c3c803e08001c108006c50090b9002e02e98c004408029a701738c809c05e0fc003a0800641016cc8803e080d09f000464801008054fd00198c800c08006f731cbcc8008081d633000a3c803a1209f000a408004fd167348800c08005bf005b7080ee08013eb00935481b00800f4f02c994826c07052c00a608046390020d0826c043738001e080016100c92c801c098d9c003e080f0bb0004d88022c5b13400540800647016d7c800208006550bcdb8804008211870000a8813408006bb00731080ee0404ac003c,
  0x1efd000367312e400060b7ab802aa08001fd04ecb4823c0807a110041d480160800aa925a820800808002cf131a70805a213a64006008002ab03bda4809ca0647400040278040038080025f007ba480280803c3504a61c806c0328bc03126c4e60008c080139d01658880062701040060080102501b79c8058aa9a0c003c063fb400540823b3f000a448012080161502bae8812c0801a050b95508044081186d0034d880061a72fc001c1a484c004e105c48004405d1c000604e650000601b01c00064080038f0aeee8803e042a9c0066080051104d47080040800ddb0d77488036053d6c00441c01ec005a080020b010b808018118330001e08db01d00001c812c08003a9028cf4834607c6b0003252157c006408003b9007fa4806e08532d50001d880700800727026388803024ac38003e088175b00002c802e080178d11f850800e,
  0x81792d000614805808005cf00defc809808272fb00013480c659b17800280801f6701a4a880f00800e7d08aee883fc080448f04b630801405708800120a425400480805ba30008e48030080080f448cfc8072080493d0008b0804c29a88803e04e4d1800060800a85008eac800c0812e6b0003d48012080a3d500e09080340800061147198804408007d3029c0080160802fcf041a3c800c0800b2304aba4805c08002230321c480280800be92a6d8c803c02244c0018822924002429865c00265bdd28005a0804f850035a480065f756800f40803139056fd0801a08248d500037481ce080010f028f00818403fa680132080042702fa9c800e08020e700708880460f4a6400180804067014d6c80080485bc003a082d8e90002b8802c0800a310068e08118080210d00c2d0827e89e84c00d604e10800260803929012544801016563c005408010c9028224800608004090785b8807e09f00c000e,
  0x84265f0001d4800c06d7ac001a9aa1a0004008000c70467a08012036fb4003e0839cc1000340815a0800a210fbe1480c00803f0b01c61480080800dd52e32f4809403fd74002a13b000009e1886ec00425d1cc00210094087b00002080c40805a2f0165d8805a0a263fd00000c80480d4544025808003e50565a4833e080015d1dbf28800c02383000060c73e3f00000480420e5280002808005c9010a10801e08069d300312c81260801de107d868815e080f931000e0c8004080111500522c801e0c6468004808007ed00f8b8805003177800240857f0006408005db00ab1880f20808b2100721c82080804ce100048c80440806521000b2c80d6080929900d740844623438c00242204ec000602cf6000b21086cc00240800167019ee480180803fad00240c802a4df850006e61033c001c0c7af40014bec48400240801a2f00e32c80184c3b34009c,
  0x23f18000b8080336b00ad10823c08004fd43ba58800610106c000c033c7c000658746800a202452c0028084c10f00003c80084317a40034102cb4000c086dfc004207bb40008cbb2908007e08003b3083aac801008016c3004704802008978c012408000c7014c4c829c100013907ed04822c08022910d583480f003ecf4014a0800b470ab300809206306400060800083080008b14005100b2080004908004cf04f2e5007e0802c23007a1080a8059be00026043954005a08012fd131aa08004084a2210001988008080006b0605f8800c080bfad0002b0804c3d7ef800e008014a10ad398800608001e7059ccc8048080100301d3fc808e08070190031e0806e04da3400b4043ccc015a08007cd02f8c880d20813265000c6c806601d74802600b9fc801680800259010dd881c008008cb007668802c4003700066080022d0072a480ae236768005a98fca40004,
  0x81104d0008e88012860f0400200806bbf0036c48090b9324c004c1cfa34001e0800607027e70832001bdf004d818000070800047773d0100c008008f500288080060800fef0049bc8098080029500701c800a08521230000f0808608019330020a4801c0d76ac00780800713004c14800605ce500050087a0ab000070805a080cd5b0054d4802a053188007c080009d08000a304e6f1001408029230007b8801e0803161042134807e042c70007801f900001208005033bfa1c800408c9f9d0000548006081966100055880422402c400ea74f73005ca1a5d4c001408017410b0054801608001f308003f5009e890020080577d0219e8800a080a6d5005574800e08be1390000688018333fe80042718d0c005e3c6ca8009e080360502752480d6080121d00114082b808001750c99f080028f329c001c8435dc002c0251bc001208002c5063898803439fab000500c4ab000400800ffb01209080c8,
  0x211c3400a8086a6eb00002c80126d3f30002808077050001e0800c080059300b4a88002064ebc004008007eb016704802ac594f000442089e8000c0749500058080099b2e65608006080015108002410b136d0008080005908003ad04de4d004e08003d700f848804608002810594fc802a0d9ea8001e080e8e50001bc800202ec880088080101f1b3ca8806e080028704220c805a022d0801d4080045502050081620801b65015a9c801208821830000288016b6b59c007e05ab100032067bdc073ecb7a30001008105e90003f0800c466ba80008080a4ff002c18801608001fd037e248018081dd5f00081c804e080010708001a50454b10030080002fd5fed08018080025103e4c0801439b948003a080051195b944801a0800c072f72f08004080398b005d18806e0a557400522890c80044023a20002402a748002a02ff6c000a9217b0001208029e3003dd480421553580060,
  0xaad0c0004a08007130608b480640802777003564803602e0f80038518108002e15a89c004e080198124a410803216bd1c000414649c00200805413019814802208010a305c22080381aab5000a80808fc90041e0807608006d3655f2c8152080023b85a87081f608000df011e2c82300803bad00076c8214080e22d005f4c80020801b23008068802e16434c004e0803ae1000660801e1c74b4001a0f5750007e059aec0022921ab000302e53f0002a0800b8d01f6d480143e71c4007c0ea03c000202fdc800b4d60ab0000c01c1680006090374000a080078d2406488098d11ed8006408006f1056f40c00c08004550f39488204080010d080064701296100d8080106900a530801e04310400300e427c003e08030cb0640d8803608006790351f48142080006505791883601b8b08029a08149e900030c80080800265050c54801e080090703c3288042,
  0x8006f1b5473c824608001cf02aa808096080f36700047482f0474dcc00fa080009501de808026080109300ab2c80580a5bac02043a907400240ade440008084d38d0000bc800cd8cf34002a0708680138080b91d000878800612aa84001c080041b080065b00552d0002315b00009a66735c000e62ed90002810000358cade080140804223000da88072197974001208059e900041080340364f800240802f45000a80805a080089b03fc0c818208002775f6d5880e408001cd08001e7030401008a080026b006a7c806408a1ef10000b480500800fad003ee4802a2e9f7005380810f73002640803208064ab00040c8028080891b0004a4802008091130106e4800a171b28003008022670167b8801a1fe6d400243f01240016a62ab00002be03e4004008d6f87000054804a080127d11ad1881908e108800380901e3d00005880109bb69800420801ec700128480a80800139428d0c802a,
  0x10347000fe08021af0007f480280800c9d0072cc80180c252c001a0800a8501eee080a008292000862cc44c0022089655100003080c89f55c0000a0800053084a74803ca4bb840014cffb9c00062e8700001e080325d004594800c053a5c0096080214f00c08080288344b0008c04cbf8003c0800259080026900f6e100d00a02000330080045508005a70065a10014019f88030a426b64008c0809ff50006dc8076371220002008468cd0000e0801c08004a3d6030880027a2d2c003406a23c0078022a6400140271cc009c0800a6f8e2e5c801e02d190006c0862dcd00006880248f4f10001808084ef002ba08024085c2c70000e8807808040870038c8801c7b7b30005063e450001208d07c00a008086f50006cc805a01dad80008052348004c0659d0002417eb4800a4059b400088586dd00012,
  0x4223c80024080233500a2d080120804b0702bbdc801802287c001002accc005408896650000fc808a01dc40000c9ee5d8004808863cf00010880246d2810003010d0d00066080ac27001374804808017b905d834801e03b86800261945240018080f5350030bc8060080039704e46c826a0804eaf0161f88010083b5430000a8800e18cf14004c10991400740800fb3004c54845a08024a10231d8826ac65754004e0800f31120f48802c082be25000a70801e41be1c00100817fad00111c804e0802593002028803e207fec002802ca24000e57ddf0006a2d210c001e080597500f960801213a4cc000e366fe0005a11403401aa08018d9002de88016c62e74001886580c004e0800fd104e420800c0800a61008cb8804408002830115c0800625ca5c0078080080f053af480248c9f8c018a080015b080077900e98901da1dea6403d2,
  0x8001cf08008ad00ae3d006e519b30003c08059b3026398805e418a94004a260bb800100800eed01b4f8805403b7000026084c25900008c811a133280012a2141ac000e080529d023db0807808001bb412660807208f48f100002c802a02ffa80004080007f023a6080180802bcd025890807a08001190123f48058024e7c0098380d74009008133390002b4808871118c0012089480d000048800208107690020e48096108ad803dcad0a60009c0802327013008804e19b864000645d140006e0804ac500061480040802fa501cbb480c808175330029d4800c02518c007c080085f00e6ac80961ad030005c08002e302d1188016080d96f00375c80800292fc000c08027370014a48076aec1f8003008002c509c318807a0ba284007808021490010f4813e2bb18801d20800049080011b0c018d002c04346c00160800761031ec081100802da90085a083ae4730e40186,
  0x3e22c001e0810283000120809e0813af500170c803649214800121694a40016083b6270000d880304366980084080636d005340801808000e9282a50802a0800e7d00c7ec80260269f0002808005bf1a1de081b2080010f0bd67481c2080b8bd000d2886480804e190349188022080ca0900159c800608079c9008a48800208002770404e48012080f5170022108018080085103608080220801127001974804a080b03f002cc88030080025106263880180800295061fe880220801885005bd4802a8da68000c2640ef4005e089b95d0000c08036080067f08007c300252d005a08001a30502e0802008006cd168c2080d604845c002c0801c2d0025dc8048080303700461c805e081897d001fb0809c038988017c338da000900803e1d0004c0817808031b1004170804e0d19dc00240ebca40060080364d011844801278b2680024347ac0000c0804bdd0007f8800c0803d9d000450805c08001b706843880c6d46bb40430,
  0x800eb1572dac800a080c4a5001b488024080001f08002bd0adac1000808591c50003108028b44e60001a054b24000408001eb7349dc80207b75140084080224b00361480668d54d00028246840004abf35dc00041ce90c001a051230004208007c30118c481bcb501fc01740805585004e5c80c0029794026404102c052808003d7010894801008010f301f6bc801272513000060800bcf08f3948030080188f001bb4800239f8c000286a69b0001a08008330191a4800a4acec80012ab1794001e080036d08aa38805a0801583002034801808003fb220f8c802679a3d8006408000f106f9f0807802a12000140ea998007cb86440001a097ff4003a76ebb8000c080003b0800067630d81000c03a008000606fe4c001808000df02336480600801f0d025efc806608000294219e08032080006d165724803c080037300c8b4800a08006834d8d70802a,
  0xa3bb4002a16bcd80062239734014210000611f980084e80f18b0001e081e00700008c800c08047dd005024813c080ddab001aac803c89ddbc008408006a3049df48036291ee8001405911000040803cdd001cc88006097d7c00180800815094824809819be3c0012080232f010fe8800437c7d000420800649002d9c80362274c000120a4a24002663a750002a288f5c0052b32ea80042080b5010016ec801407c724008e146130000e080022d43e5fc809a08006c504b240801a0dee3c008a12d178002a08044bf008f8c80100801d95035b74808005225c00f4080060d462d74806c20e2fc05fa0800b5721edf0802601ac24001608005950043088026218f8c00a20800d8b500fc8802a05bf6c00b408016cf0186ec802a08ff68002e08006ad01a52c8044027fbc001e1fc29800700524b8000e,
  0x249fc0001e03cf54000608065b9001c688018080098f099fa88170080100300926880a20845bc90002248016080249b00f4f885fa51687c000e081120d00132880160800db70190148012049b4800540800b23018b10801223ba04004e0804783005970800c01fab8001408003130136f0808a59aa6c00180800be900a264806a08017b30199f8807a081ff39000a64801e01b3c80036d9060400fa082c09b0000d8812827eae8008a05333c0054081315d001f4c8006085df000b808068ef0171c080620802a4f005a8c80d0080017508002950107c5007209b4357000018842202236c000408016550012cc806e093bf00040080147101041080240802e79000588808c21ec50001c081581d00022880142ba3f0001029a0f00002081a57900008c81f62e5300004894e450001408022a30007b8813c080e0b700069080680800595002b008090565fa00010080013708003d7044c410012,
  0x8056b1005070841408016e100607881da080008902d054801411da7c002a0431c800280800b89280008800e080552b000704805496af840024081002b000f2c80400273540026080f4af00023080760daa3c010801c98c00de5e5528001a08004270a990c801e08216c10000c880dc01f1d000140c8758000c0800fa3031df08028080006502cca0c00664e7ec008c131f0c003c08051df01cc1c80721fe1a000488d887000e4080b2b70007488468080035f2747c88142080151f0046bc800225b4900046073b9c000e08004ff01c0a880340801d1b00672080540800773126288800e15df1c00d6080007f080041904eff100020542ec00400e93dc0014886d540054039664005802286c00201bb2cc006a14fef800f60801f3900b99480920800191370528809a48e604005a03936000069fa2cc0008080a43b0002748022,
  0x170128001008000ad080038b019ed9008a08036d100233483f80810b5b0005fc80ae0800277009f28812422c2c0024c02d918000e7e040c0028097f5c001a080045d9ea698807e0800805002114802408007ed02d62c80520800dc96b42a0802a080029508cc648044037fe400340cf9e4022a08015290177e8802259700c001449727c00c66b57b00076080279d00327c8018a8e43c00920800a2140c430808e0801a6b01edd4801e08001af08004c1010c99002c08c124d00002082d008000c50b9080846e1eb96c006a08001a3080051101113100080748c0001008011fb00126080020800cbb54973c801e0834a0001e084290b00006480ac0808740066080008b111000801202feec00602533bc0056097a4a50000108024080026b013fd880b80ffa6801343bbdb00048368140001c02f8f8004205e944005a08198fd00009080021d65dc00520594d801ec,
  0x80217d0065f4806c0b27f4003202d188001656133c00140b200c000ca9a7ac02e2498ce801ec60e2a000fa04eb04001a278e7801360516fc002c0802f2700f59c8010080955d0024b48056028fd8004c08041b7007e908048080085d00fc00805a080587b02ebfc80120805323004a8880140800e7d6a8b0080ac01f00800a8080179f014d48803c031ce0005408001bb0095e880620803c1f00359c806402e224015e0e6570002a1a7724002824ea24002408006790662c4806c08070ab0008dc814008001c9008b54856813adcc017401b5f40024080657100279c801e080009501ec3080502b74b000120d014400040800119290c948006080025943be28805a08011c301d8a4803c08004e107e99c803806b21c0060080205f0115e480de0c8d800012080c3ef00319c80840e79040024080c81d002af4800a299aa80038,
  0x80154901fc1c802412db14003c08001612bf5648004a2d4ac000ec2852000120807e43001144802a1c69d800840801c8d0009e0808208003e505a9fc80180801ac9007b6c803c6eeee4021e0800fe9002008870208263050000ac803608065ad0069588016c8c10c000cc27ec4001a06c1700022db12fc005c06427400045ca75c000c080c6b900300c80866285f8006a03d0a4000c059544006c069ce400080808af1005704806a0800d81006e4080380805b0f0138d08118080fdf3000d2080180800eb1045810802c0801ebb00b22880ae0597bc003086725c0328080348b0007ec8036081ea0004802f9700086055ef400600f41a4008202dcc003de0ba03c004403364c001202d0c80052080cd3f003ce4801208018c703a2f0805408017c9000b58801212d92c0020a19944018c080002909f1b48064,
  0x8001eb080028d030891040808014b1018c80801c99a908003019a8380024082b7f9000060800e07aeb400e8026d5400320801db70056908070080254b008130807e08001d30800259015bdd000c08082d500021c803e0804e9b038960807832c6f0005a080007f05516c8058c4881c0018108bac0054686c640104080152b097b74803c047d34007c0d1634000617a8700054cd0038008008003291aea78810608031030017948042085c6870000d88144080008b02d09080e42325a8002c080021d1051f080240800c3100494880c0129ab8025008000c701dfb8824c0801733000e70820408022630b3118807408046a9006fa0801008030670012c08008874f70007207d804002a08007555f4f9880100800f95014898800808006d30137c880480e841800661b973c00469a4460001a08002e302569c802a080238310e5c8800a081552900030c8032081bc73000e60800c0a66e80042,
  0x80074f0045b4801eb6c9d0004411dda800480802441001168804c08000a303c78080301f5ba0002a08b86c00180805135002a3c8006080009d12c2d0801808140110007e0807e08000474f44e48012082523b0006c0802a0a56cc002c0815ba5002ffc803008003cb0058c48006080aaef0059f88052087fb40096317b0803aab8c5ac05aa08002ab0463b0805a0802eb10005f4803e0800cb9014780801c08020ab0058688002100010700e27c80040810d810000e480500806c830002cc804e5000002950d8cc0b408618a7000058802a080079d00640c801c281afc002a8cd43800600800a850020588012080051b0090b4800e032768000a0807969003954801208000d308001af052081002c029e18002e0b98d4002075d5040030dd17c4001e080095f00a0f080180801e01007fc081ea080042d23556c804a082dd0d0000588052080011914f0dc800208078590056f0811e08408a100009c80d208026f5028cb08020,
  0x48f95c005a080c0d70001d080068db824000608000a70193e8804608003a902646c806c2180dc00660802275022f3886360800a6304be4c80120801f7511cb688036088c4400020815e39001d4880360805723004f84802a18deb80030080130d0357588042044b6c004e3ec5780006110df4001803bf840048048194001c988a7c006e095d38002e0802b6f08409c80b008003a1554c8480880811e2b0006cc8008080a243002c84800a021018002011c94800b4080307900965080120803c1705e07c806ad42ab8002639cfbc0042080038f00f6c880341c21e00020080204700d4e0806c438ed805e8c8d6b80070081027100010881947be6f0000602a494001c08edf73000024807e12ba3000c83afd200046080011510db5c8038030c040004080008b071fdc8006039630001a08001010800151018fc50076a783b00042,
  0x80281304032c801808006530e868c805c08034690226b4818608109d500014081b00fb3e004fe1b7ed4009047a37c01080804465001514800a080368b07caa0800c15a9c80084080017b0d7b8080200894ad1000040805421e9a8000408024d7002af0805c0806f1f0026d8801004a62800081219580022910ac400060521880006080033b00a824801a0804ded001ce8808e080fe8f002304803802caf400220394080006080023300a3ec800c08002bd0bd2f4801811c69400500800d8b0030c4808808aaeb700003c80083418fc005e2bf12801f40801c9900155081c00800d3d0188d081980868e003429ff12c00249265a4004a08005d5014d8080420812811002e9c802a0379d80040080040f01c578803c08073f30046b08050080008b22d590804608064c9022e24801a080022d1d1b90800cbeff48004e0803653000424800c3acaec0052080025f055ce0800e,
  0x8000b308a89080fa08008f500308483a2474168003218000290adc1480720800b9300ac7080580800acf004320803c080038f0087d8809c11d450001a080006102ffec802824d53c000e081fd9900043080460800b2d00600c80320800e27002020805e120a8c00a82ea34c01580212e4000408007cd0171cc800e053c8000300800e2f001720800a080224b00846c802a0800dd507f098800808000e5080026500fde900ac08019fd020bb08002021364004204ba7800e408059ed000d00800a0849f3700014486c2034b680018096728001c08001eb834f0080900801aff06cea0801208005a706489c802617e2b00016b88dbc001aaa76b0002209729b700000c809c08032b300950480540800c250060e4804408008cb00c47c803635e2c8004e2dc104004808028070225a4802e0801b7300f870800c08001cdda0aa880fc08001990f642080360801367005bec803c5222c400200847f650001048004,
  0x816333001998805a080199916be04803e08084650059d88004d5ba90003808001332bb88080dc0800065214b48802a3c0234001e08000bf069f18810205e95c002a0800ceb02df608012080a5c100111c809e4eed8000340837ca50000788002082a19100007c810208009a90046f0819008002c503a89082a8068ce0014808001c13505b080481f608000020800b5756c554801208023b101a7e8802a07ba3c004c0adf4c006690e52000720317ac0014084b9d100037480a01bc60c010896f0fc026c0809e510098a480160800e75009240803226965c00165141d000261693c400182e275400943a3b0c00e408005ad04383c809829272c01c225e07000240214780144080022d15674080e20380ac019e08583c10000c0801e0800a49019b0c800c080083f0497948024080187f2091e480320bb1c0000c21e72800300f9308003c,
  0x8012293079b0805430a998003812068800307263380004cbefb000c60802c9f0008ac80140801c8d0100f4808e08082c7002460801208199070013ec800e530960005e1794b400180809521006ffc804e080143b0cf288801e66ef7c00142fdab4009603126802100800edb001948805a08245750001e48040080008902d06c81040800a13018bbc808a0800407017f488016c45dd4006c08007550083f480141accb403f43785dc006c0800fa701ce6c802a023d78000c056ac000720823e8b000534801e080015d0725a08002159604003a08053db006d688050080007f08000970492f9007008001c100dbd8802a07d13c0030024fcc00500804a0300148c8012223b5000a2080d9910003d48066080edd7002f20805a9e3efc04d4210d94002a081833b000f50811a08039c00520800eed2df73880fe24cca400b408000e308001f7024b75002e01bf180018,
  0x9515c025646393802f630cbcc008208027d1019de8803c0800b65822120802612bb04009020ae74002e08ff58001e08003290105fc81860803a1f074cd08090c1ae500170294730005e08004bd010a1c80805a2b6c004e080006b0468e8800408000ef080017b012f31002c080011b02c9f8807c080d03300516080ce080667d000a7c804c08002ef058be4802608d1e31000020807e108a0c009c6a826c00e4031d9c021003bd9401600801237001ee480320801f670018a0802e080c953002124800608001cd05b128807e08a78c00f20379e8003c0801eef010060801c2e0068001e323034002a080013909be98803202fce40042104950002808002f500c96080cc0800ddb00166880e636844401b08a84ec03c405c244000e08000e506dc5880300811fa5000b18807c16d8e0002c025448022008028ed00103880060800119080022d0126e50066,
  0x82a4550002a0800c080011900d5788068081ae99000088800a08001a508d3cc81620807aa10064208210080030106aa40859a06cdec00680cb83c003c17bf84001e0ae1033000008800a080089b08508c8014031c9c003cbeed84004c047de400320808c47001778800408087cb001b90801405afb800360ab6dc0046082a1370000908002029ef4002e080001d154f50802008cf1ff00007080280801c4f0546c080240e2398002004be3800180819afb002548803602fa34002a08798800b40800cb302dfa0800a0845edb00003c828a3a33d800f4a3a3d00276081a61d0001bc808c0800f5b024844801808107f900073c8042b9e9880136c46e6c01fa179a080168080016f0800185047e79006672bedc000c0800b51004774801c0810f570000e4801e08129fb0005108032080050b00349c80460808ce90002a0801e07017c006608096fb008358801808000ad080026911a3d9001a,
  0x32f74002a080103d001280806c08000ef0800359016359000c050db0016202d0d4002a0800da30ed50880640800c3100fc308066a1a78c002408161fb000da480240802b3f00f7a480fe1b257803ba080127d00fca481c8080337f029fd48010081b39500051c8012099d500060080060dd97d90806e080e6110001848004080565d00141c8012080049d0214f88062080276d00304480044454dc00080800035080003d064f6500b20800acf0de97880b40800c412066a0800608005e700b364804208027730e3a30801208011a100215480020800dbd028bb8800c08001bb02699080ee080254b08bca481d61b13b8018620dd8400228eccf8006e080477d0495ec80823de0480108080325d03e02882d20805125011594801603dae8016a105364001207fcc0004ebd74b400040806b110006b480780801bd7011c048062080fae70009c880120a2f577000014802a080d2e90009d0800a33d374001a080cb05000b488004,
  0x347628003008001fd080037300cd99003c0801f7b027870811c0801b9d0635a881360800517024b7c801208004bd00769880140800fa300a3c0803c080655f01fc4880780910921000028801608180d7000aa48030080e9a100030c8206080009d04a2c0827a080032929136c802608004fd057f8081ea199524001e080015100af5080321ea76c000c0805c750166c480469bcda8011019edd800100604c8000e02666c001e0803901061cf08004080260f025038806008017e10010f8802c08005170044308042080094f08c86c8202080023b3798488042080078d003c54800608004cf0048a8806857009800100800d8700c3788078080708d000348800c08008db0062a080600803d2d03786080720805c890055ec80206bc494026a08058df000f0880be08001bb0800515019b3d00321b7958001c0812943001ef0818e12ffc400e20800089020130803c0804ccd003b58805a90242400180800af304ac34804a08021d700b200806408125650005588032,
  0x8000431543c081da21a9dc000a04f608001208013810cd4ac80081a2ffc013002a12c00420800fef03ba60804e08431590001448020257d1c007608abf890000188138082eaa5000078803e0a4c5c00480271c400b80807cdb0010ec809003a44c017471817c01da080220f056a30811a30e2ec0008089486700002c80360921447000040803c0801c3301acf880520801645005214802c01b67c00480980b1100001480120800a8116845880540801e3d015fd080be06573c0014503474012c08012bf105dcc812c14b03401360414300050080e97b0017f08048038c00009402cd1801ac1b058000040801f1b11281880140800283046a308004036468006e080b69b00019480100a4f340062144a4803a0082a5f9000078801e08016e5001dc480020801e950318888012ae3bd4001608001c1842dd8801a08474530000ac800a08248ff0008d08174,
  0x1c6e00008369c70004c080141b0017288084080017b06a95080361163ac004440efdc021408004090397d480fe5ec9b803120716fc011803f7d4009608077ad000648810a25c1b4007c0803d79015294800e33269000400804d65038970805a08037df0067448002062c68004c52d0a0001808002e73284108026088d925000044800a08000834602f0805a1c809c00080579f4005e08003d7043a70806208071f500097c801e071bf000280800f4724240080da06aa2c00163c3ae002580800e6b002d30819a08041ef0051c484ea1025e8005c0819927000ef0801606e9dc0032080023900f7a080043b5518001e8d0fe4000c080061722e96c800805f6ec00060f5468002408005510096a0811a081c39100197c804c0802f1100117c802408000c108006fd012b95001808294670004148048082b12100021c80681d0b04001847d4e40066,
  0x800b11002c7c80bc15b0e4003a08007cf57f4f880ae0800191018e1c805608ff985000010804c7fc1b8005008001b105178880220a5b87100000c805c080006b0800089026b9d001c0809e270008dc800cb7ad04003002cb2c00b0080326f0101a4827608030010073c081da7701f400f64709e000286336f0002608456fd000194808a080d4e700019083720367b4001008096ef00330c80ba0801b4f054cd8804e08001a3050cac803008d648300003c8036c29a9000120be644001e02d1b000080b0ea0007c0801480006080007f080059503bd6d0072059d78006c080006703072080440e8a080046080085302745c82820870f93000138803e083582100004c801c08005090079d4807a0802c39028f60804c080015d118ed880c807d668000a080363b01efb480087d087c000c080103f003cdc80160800443080048100bdf1002a021c54005a0ee398004e71d30c005a08038e100e028800c,
  0x8e878f00003480240812e2300418c802a08003012e2b08801e08009d90043348066080102101d9e080d0100004723c40080ec08001c100e1b880700838fc900070882d2115a3c00a008000ef08001cf039235001aaf0b70007801a9c00024dc74280028b5d3e80164083f8dd0000a080a2080202d009cc480340800db70158f4804a08004690158e0802e0800a3100584480ce14ed08000a08002dd00e7cc806c0a1b8eb00000c800c0dd61c00188b88340014a57c8402c41048e4001c08000650c3a8c8080086b65300002c8010276444000e034330002808005093c7b008036080eee100159c80300800a4900542481e80800eb10022e4818019ecdc01b60805399015fb88034082bb2b000090802a83e14c001803c8940066080065301a7c080260801d7100731c802e61bbb80036080013d010b0c81aa08007510b8ea8805a0803d1f04ea448032049f40009accb01c005037f43c0004,
  0x20d700118080004f0e1180809e0ea254005404783c0096080109308beb080a008005a7415ef082540826033000118810808003df003c0881980806dcd0003b8807e08013930246dc82766ca0600006187dd4002e080591b001428800e0806485000f4480100805f9502484c800c08002cf0095048024210c540006080f89f0005108008080031d062440803008008e906e5a0803405d49800060801a2f0708e48002080030500d77880221f15ec00060250f800360689f4004e1e7a70002408006414be86880240800d3d17ec80806e0801795003b84802201f260022a125fb402e6437040010808c34b100003082461272e400c60802363003648803c08004e1004f20802c9509380034080157d153720801419ef6800180800f67388e58800a0800e4b0919d48092196330000a0862d2b000054806008000c7080025103690d003c3fbed40032373a20003c1641580072,
  0x6818800a808003ad0045b8874a080010708007db00ecbd002e0800463004f6880aa08003fd007c1c80101489bc0026100a98005e080228700072c80240215f4000203cbe000220800eef000f54801a5aff28002208116ab000204801208014e70addc0803008009493931e08008061bb000840680d8004003ea4800300824b390003a8803c08001eb3b1b1080440801c990161488066080095f0019c4804c02433c00060801c131c7bc88012080efb3000bc480960227280060080008b0201d8800e0804e7900055c800a0803c89025ed881b6080011b0691a48494242fec0238193c14005c03b56c002e0250e00050d215800010080438b004c20815c31135800060ae5940038081c17b00164c801e038ff00004080d531000318801408014bd289540800c08bcb800300802209000c98800c266e700022080065573b684803c0530940036074958002c,
  0x80429d000428836408000bf078810802a083a0790000548036078f3000020805b4b01c55c8066049a6000bea056e400329f2f80004e0800e59003ee480587f58ac000e0808a19000b388042020b9400060ae42730000088028076cf800502d8c08000a080094f017bd480500203a40088080669b001e3c810808013ff267174803c08032e901326c806008035b7054f9c80aa080103d009f388022080b0ed00051c8012082c4fd00015081280800151075680845a3bfc640302715448000a0800a81073fa4800808000a711c7a4800408001cf3b3034801e08006df003ae08062362c540028081b20f0008c4801a324d88000a5a53dc00b01491ac00f4452544005c2c97dc00281abfbc000c0276e4002602ac10001e65449c000c46e2b400460804c4b001170803e59c14c00b208000890800097b9b6b10084817f98004208002ef0151bc81ee,
  0x8000b352f80080200800233080026503f2c1015a13b9b4001e0d7010000c080296f00133880089ae2380084080276d0a3de0803603080c00881e7cec01b06d78a400306cc38404940f5194007608001370800515022a1100080800c610655c0800c080052fd2e9488046a1deac00084aec3400480e365c00660cc4d0003a0804c9900074480081d5b7c0004063144004e08016f9152ef880b608016bd019754806408000b35af36c800c13a994005a0805b1f00be08800e081d0b7000224801e08003973df6f0802a0800551044b9c800c080538301ae84802401ff24005ac15c6800880892d4f0000a8800608018df034ddc80361b2f40029a77220c003e43e0d00006063644000608000b50158c8806a087ab0f0000b480080806ff5002f2c800a0800529732c00804a08014a100ca4c806a083390d000048808603f9ec00460800269542700830e080a1750006ec8096,
  0x845c5500006c803e027038002a08917ff00010c804607819800020801cf31be5e480f61dac68000c452410004e0800f0d021214803601e968012a12efc40264080e6630070ec81d0080aca90001b4802a08095750020a8801e42dccc00760800265021990809c080033d08004a30105d900c647f604006e0800fd32b6730812a0800c5f00317480aa01e39801e408007c9003f008014897a28003c2dea2000640b080800aa0a3664002e084aa550004388014080001f0800209bf7ac10058038d900002080010d01d18c8034080013d05a774801208001150124808050080944f00a460805430c5a8004008002f911a078804a4ae10c0378086de1300006482c80805a4d004b2480384067140028db0fb4002a13227000622a3a9c000c08007eb00c314801c08012cd000f548038a62b6c00dc044e8c00b4082c915000084801e0981f0006e084f0fd000044806a,
  0x800a210468888006027554003c080c07f005aec80044c56cc001a08008831ddc0880780800bcb0093b882c4080a22f0004d08382080089b00c0e4808c080179b016364838434358c000c0803e2f00056c8034080146f01b4bc801808000610622a4802a08000b30dff9880680800115591ec88018080295d0be9e8802e03bd3c0018136b24001e080006b080006d045661000c27e0e8001209b40c002c080e419001c9c8046080152910e900807e08015c5007b9c8002500000208000598779d740460800251214a94805c35402c010208005c9003818830001b838001008000a7080055d03f16900ea080098978fad4802a0800dbd012b1080084419e00022082341d00066c8012080303b016a5880180939a8000e93ba6400d605520000660803509019df4805491334402704fa03401a40b496c000c083d4570001ec801a08062fb001928800a0bddbc0018020cf40018097661100000c806e048178000a,
  0x820513000588803208000970b77c4829e2aeaa8031814c9b8005401a790002c09cab130000088066039274001610001990bf3a0808008dfe00354080b6ef003f88800c9ce4e0000a03c87c000608005172e284080140846e170000c8801e0802e0d0020bc804808001a50df1e4804208006470e8d68801e0811e930002cc8004075984004409c1940064080065300281480180800823003f9c801e08015c1016848800e093fea300001c8052080524b012138800c1c59f0005a7f403400120800b471f3218801808005b316fd588036080080f024714818005a66c02360804f19035d5084d811d660003208019330070fc802a85cac800ac082d86f000210807e080025f0c234c802c0585f4000a08006f713ae38809608006c503d32c80661410f0000801eda0002a090165f00003480580800db7014e5c800c08009430035dc804a5eae10000ca70eb800640800c41043cb08044,
  0x45786c01be17323000580804d410027c08246080008b020a2480c80297ec002e7c7748016206042c024e0802947000958802408031ed001360801c080078d43873880ce0808fb90033ac80100608c4000c09694cf00000c80261585d8001e08516a700008c803a9c43c80056091cf8100002c80f606c980003c080617900863880280817cb700106880de081610500096c804e080016f0b7660805431fff8000e041c5c00ac46c5e402780802f4d083abc813608003f50d74a880562208740034080c63500012c8084445adc004875b5a40030101a0c01a4c1803c005c16fed40030407adc005a0814b7b0002c8835e083843500027c8006080083f0b8b00804e514e0c007e080152b00d6088008a758e8001c080017f011ee080080f0a70001e8d0f14002a082904d000280802a3e395400240800239080077900acad0078dc4ecc0046,
  0x45003c04b8b56b5c0022042a08008c08003b3021ec0805a080a1c5006f648072085f95f0002688042080023b2868a480120802b5500070080300803acd0308e0800486fe08000608005bf006d74802608166e1000440800408007730039d8803207649c000620c798001008001a38534e8806027373800a460bc200004080a715001b1880422c3eec006e0c3428007e05201c00a805579c002419a54c0022080006105ca608006080038f00c0fc809e057b680034080184d00273081bc08008f5becbd881d0084156d000038810c080068301c98082f008000d3034de0801c081fbaf000438802a08003a10acf8c802a0255c00036500b4400b6290f18002207b2340008185554004e474c580022b98f14003008000e508002770a3dad00020804fa5004a3081200650b0002e0809017002a3c8032055ed000bad666ac005a077bd8005e,
  0xb8d7ec019e0800c83001e988040cb926800c2080804100022c801608c60f5000018800608005270a1f04800e0bb8b00054387a580010080421900eaa8806208075070063bc801677caa8005a081436f0011dc8072d9c020000c935aa801b2021cbc0006086f98b0000288058a228680302080cd1f008d34801037497c00ba0800fa70249f083b40804a87042eb8802c080138b071e7080a001d430001e083154f0009fc8008215f84003002cd740004032ae400600803eff00525c807465e574003a08000e51ca40080080398f0003036ad5000523d827c0120998604000264d138003a14e74c00507726dc00040800b5d0033e48020080890900cc2c800608178bb000dc0803c080146b005c0880360809e8100644c803a0800bb706b7a8801a2fb754000408140e90002dc800208d358009408000b308001511e3a8100ce080f1af003974816c,
  0x8001d305a000803c0888d8000e100002bd6c4ec801008010af0b151c8084080556700e6f480024b22c0005e0800199080020900e2ed01581abe5c001c08828400183fdd04009e1cb850003c069b9800cad3350c012236e860020e0800be10048e48438199fec00020805491021ef080640ff6d8005c021bf000066a00cc002a678410001208000c503e86480160800425088560802609d5675000014801e0800a9700b9788094042e70002a30da04000c080089f001fec801a6839500048080035501d74080524a7744005c080238f00446c80780bcb6c007e3542d8003a091981900002480a2080035b17afc0805008007e1075b20801e02f6d4005a0806e9500ca3081600803e23057f90801a08002a5305a0480540805df100063481142f60ec025e0800d0f10db30803a08004cf01346480300801ac9026d54807841b194015e87f7d00096,
  0x88372b0000b4804e849ee80048080611300d908802641f29c000a2c338800140802d3b00dc40805a0805aa100c91c80a20429c800340800b110103e0833c0236b8027608003710131dc831a0802b7b01e1d8805a072fbc001c08034970168cc801ab67908000c080032b12c19080580514e000a40800185bc6be88064080024b016ef0801e48624c001a0bb9a0005e352b24003808000c503196c80640801159009d2c800608000970344a0801a080065319ab04801e8759b00040080353b02cdf080960801d4b000c0c8018080033d00aecc800e16724800be08011fb002afc80260327d0027008004ff00973081cc080444b00d5a8844c042820018008005950282a08046080124101c194804a0800985008680805a4dfbc4001008e4dc0068a2f46c00160b4630001a08008e900cd6480040800335380ae48026075de800160ad6ac0054030b04002a,
  0x8016af003560805e1b567c00e033349c01de08001b726b5d880aa083ba4d00008c80ae285f8801ea5c7dec00f6080035908006d30093a900e6081491700026c80300caf64001e2328b0003416de380066082e9c10000548012081fb65000078806c0847c870002a0802042892000640800a3902c358806215dafc0060080021d0077cc802408001850c6f34803a10000a762cc88819a08016ed0cee348112080359b02c700800626c55c00381ede34002208003370062408042080875900084c805008000b308002810354ed04ce01bc8002040a4b78004e0800727025b8c803c0880ea900002c803408003cb00a3d4809008015bb01314c8012077b98002a02a98400120800fa144f940800638d5dc002074ec1c003a029280000c08000a30800293030319000e0544b40004d2d074007808031730037d480380610b4002e08002950d7028802c06d810003a67770c00e4,
  0x8000a3080024b027345010204f988000c32e790001c0800b89065178806863e288000a02a45c002a0802a9700b70080188e6b900054084950d0002b8801208038d500099c807a0d565000100ccf900060080065b0075f08158080143b2cd38081d8080007108000a38f40310392247e04001008018d1016c74802a0800a1f004728800608005db39465c802404422c00300800e4b078d2c801e0800a99012d08800c052a10002c06557800180811cf5000638803c080298f020ef0803408004c100f138800e08002dd08004e1007e4d00366099400118080007f2939d08002080103f02fc0c81e404083c0038080a0210004dc806ac288000036084f9c001a0800047070ee080300557000222b278c4000408006d9039204800e0fbbe8003c08051250020608046083f28900005480141537940094ab9b0400e001b7cc001008038d70009248020080122b02947c8046080316106b928805c,
  0x800bdd1a6520815c14b6f800443d0c6001ec6f993803fc0801ce10280f0803072a7b000180fbb00002e080160f06ebec801a0804b0d002bf082c40805e27000b78803a080002906f414802c1ccaa4004e08000350d8380806a0802b1300077480189dded400060855b4d000330800e0b4e0c001c081b433000384805a082b199000168806608002c5b5626c809807b76c0064095f1c001808083d70091d4800e20ab180028080549d0003a88006024e1c000e02732000a836c950000c22b958001c5ccc40001208006d3009e4c80d81115f4016208319310000a8838010a9d80030233108007608003e51db8fc8002080a2b3002e28803408fc9d3000030809c08005575601a8821c0806d0f01518080da023bb4000c4beaec003689f6f8001c2afdb00008080010708001b1048d0100401dbf80008608001af0530a48084080004308000531a96a500f0,
  0x2847c8004e0883d8900007480060b6b0000160839e65000474800c0490a4001e2362800008082eafb000050805e4c7934001a08006cd44f98080540800dd3001df880041009b0005460ee980030080020b08007c30070f90014562520001809571a700001080060803aa900085c801c08072b3009b4c803e3ff6b00070080521b0033f0808408050800443ed7c0010208009eb29d1b480b404b10402d40802c3504b3e480384be3bc01560c2270006a08002bd06809480d408006ad14873c80900806b87003374800402e0bc002410d3c4002401cf5c001e92fd60000208003f50089848012081a9f90001b8800a022074002c0c2ec4004c080029508003a1026a0d018004ed5c0026080035503bab8801c08001bb26b47080080802e2d004ae0804608015cd00c4d4808402270400aa20e928002208001cf069714803008029d50249e4803c539514001e,
  0xa2f04f00000c809c0dec6c010e080015d0154e08068068530004e9e0174000a080006d08002e70234610026334d8c001e08006b90083a8811208075b9000abc808c08020ff011354800c01ad0400540800e6b19ce448016080de6d0002d0803208010c90036ec822064cadc0032080025100f548803c0d26100028080109d0c11a080680a43f0008801b60000ba08028c1009024800e08000a308004d503c491004c0800af1064758806808002f90223e882c408000e3010a8082080f657000e429b3c8003238e15400120813627000da080640801dd7000948801e0d2204001478478c000c0803103002c9c809602e6d0003c0800cb9002468801c0813e6d00180080060800c6107b48c804e082575d000138801e08023f902f4b481320800649008088803258c264000608045310019b88046080176307bdd4805011f98c005e0800c91005a608186c41b74002c0801169184edc879e2e04c0000c,
  0x80020b035a0c80e6160030001c01cc68019e02301c056610d1d0000608e95a50000648016080b7cb006d0881220801efd000c04800a0717c0002630fa0c0028080e40b00012c809e08053e900c128805a05e82c00180223ac000c080061f00820c8036080094d0e8280801e01c2bc002e08449930001c8800e37a0ec0016080022302742080c608cdb79000054809c08040b7005e5c809e080a3790014e081d808001011240b0802408003b90117d88014080aac900cf8080487456f00174917638001008008290ead0880f808016e101c438807e01d47c004237e2680126080f07900061c804c0805c0500b3c481ee01b248001008000c10228a8812c029f40002008006494bc500800609cca400ae31d7980010080177b01a4a88048088ef73000078802c1d4710000a0801d8702b35c801202aee8006e08009f700425c80340ee4040162086b8490001b0828e,
  0x31202c003ac6808800600801a2f0101b880080802c3900218880b408777170000d0806408002a1013cc882d208082bd014e64810008075f500a4c4802a096ed0003c080071f2bd0e88032080107b216ba480661e035801bc0806a3d0041308130373bf0001403375800120804735009b3c80ac081c94f00069c80420800d69002868800c08217e7000a50803e0800425009e2480d80845c4d0000a4800453762400240800dd52fe26c809808082fd01520c8082080107901176080120ddebc004203841800240eb7d00360080018d0126f080e6080b1f1001d5c824a08003fb0269d0823a080037701ec6c801208001df125f2880140cd8100066080aea7000a3c80540812eb100089c804623b4d0004e0ccb0400d20c867000260f8764004e0801feb0013a8800c0801f91007990801e36bd5c000c234974000c0453340004082d62f00033c801e08001cf01f620804a2361c40058,
  0x2f4364003a26d0a8006e08031b103d304804228ea480010080085304bb5880aa0803b2300112c800a0802335000ab080184b1080006608054d1020d3c806814b8640010080041b006504803008004cd03a9ec80420811081000c608026b1e8b4001c0761c400180828ced0003cc8030622fd400aa1586a801020801733009e8483060800a3106ae588040080091d001c68801408008f900a940803415fa68004e093644100000c806608034af018c90800e0264ec000a0816ef50000c080780818d69001b90801e1823ac002c0ef05c00ae0a4960007032100000808e870002c2080194902085c8018090074500005480422f3418003e381c74002808117f70004ec8098080282100829c81cc0422c40026060608009a080099b005db481820ae970001c08000c51ec258803c080015108002dd01e6010038081e1ab0001f081320800d0100710c801c9cd2fc005c,
  0x299b4400060c1800003608003c701cd64802417c61c002408145b70004a48006352938000c4bf7e000d8081189d00099081dc08015bb0246c8804e05b69c005808008bf002904801e86f3d0000c08000b3080059501684900140800a7f00e050806a0816a090000fc80380800515011f8c83b4038fb40034080dc0d0002348026080022d397870802a4fe274005810e57c003004d27400e40803d9d0009e480207d51a4003402df0c005c3f803c0010080952d00729c80cc081451b00360c8008080023b43794480340abd1d100000c802608062ad0002c88096089562700004c8106c6abf00038082f7cb0000a0803a12e82c001e080061168c43080cc0800f0d000ee8805a08dbe8700006c806019a034003808000a30174348042080421901699086cc6b39d8003069729800421c74a4002e080028d066cd880300d6098003c08004932a2340801808013810563d08002,
  0x41e31c000c05540c00600803f8b00b294828608006fd01857081d402f62800306c13080048080392f01909880327cdb94004801db04001808044bd03507480be12b05800c20800b4701db4c801c0cc72c000e09580870000208060080794b00046080540800047a6a858805a04e70c004208004e100b680800c080cf0700018880520d347c008a0809c9700435080480801b7f031aa0800608005152bc2e4861a15a8a0034e37cad4002ac359b0000a08008c300641480500803ff10007e48012026288000c080071309a100806408001b7028cf880660811617003864801e0809e0b0046b0803e037e1c00240800e951953d48040084000900005480500277e400460800011155dc0801e080457700dc74805499fb34002473c5540012077cd00024081fb6d000198800e01d0fc000a08006b9004788804408a1b8700005081da510b8c00300319c40028,
  0x2ec5c001e025620000e0bfa4e30000048018080228500fc8c807c0954ebb00000c80620478880004599910008008614050000d0808808000290dfc8080480802a8b053070804a08011fb003dfc80b416c71400e202c5b000f808000ef139040803c05517801cc08001af02d3f080f60abf51d00000c80a80e39c4009802ce24001e0c10a8009c0801faf009b5080dc04cba802004b7268001e8860c4002808007796799ec80022f91b8002e085db590000b48062080390103e10880900800b5154d628824a0800b65031e9c801a0800611290c00804e080312d06274c800a073bf0003008004250dbe7082580a1f4000a208041350144cc808c0801091012484800631b7e8005e254cc4007e05a660003809b65000d0124830000c0a9a5800ce0808fd5005dac802a111e4800760805395003714802a082e5110001c880564944640084,
  0x80410b03003c80187fe4d4005008006d9002b2480dc289fa4000208002ef015658801223ac8c00b40800d132c86c4801008193bd001c44804203379800660819fbb0007d480060804a39002c4080500803661002d20805a3a68ec000c08002f50e84cc804008010e702b08c805a08020ef05e9e080b037294000dc080006d1036c8808a08001510146ac80ec224d4404a208015830017e8804e080903b00024c80061bc390003c080062300457880a4269050010808012d10067a0806038e8e0002e20f154016815623400080456c4002e814f38004208039a10007148006d5d068000e20b744003ca3aa9400420804c070028a0801c4380d8004a08062950097fc811e0823af1000a688146449fd40238103a94010e0d8e400020080017f020f00804203526400123dd5b8004c17f04000bc01e9f801600efb9802d6,
  0x803afd002ed8804c080074b0215a0803cddf77800443e1320007008006490de9c08024080023305a168801204254c000c05e074007a065a58001208000710306ec801802689c00760816069000768800c080334100c0f080360817daf0001d4801e0c35b8003c08029d502eb9080d40b80d804da0805cdd0014a482a008039b3004aa4802e080025105b0688008129c98009a0aa07c009c080abdd0035f4804208008db004848802c080001d41a700803408096a10008e880180c40f8001208150f7000cfc8014b562bc0010081933f0001ec8006080013d24e3d0814408004eb02c9888006080c3400320f9c08007c080046304a40080320802795000c648018081cc1b000524806046bf64000403936c001e267738007a1a065c0076714678003c08001df07a190805a4eba3c01880800dcd01a7ec83a80fa29402ac189b44001c08008a5b1027c800c,
  0x800265239f28801e035bd4006e1356e0009408016b5000cd880082e4f7800a80816baf00155880600800665047eb880100800c25196608803c08002594fa100800c0802333022008801e79ef54005008060f5005174804e080008908651082ec0c9dc8001a080217d00091c84b608280570002f8804608001df663564800e09487000be843c0c00140a876c005a2edc380072029714005e02b0380098085a869000038800a062f04000604c428001249e5f40024088b70b00005480060800c89001b30806e035ee400220801d0916ed50808612c32c000608005cf4bd07880300802b4b000728803c080017b036580804e08378ef00008c80300502c40028086f7c000c0800c7700bc34806e2fbfc0001c0801345133bd8807a0801d9501525c845608021c70188a8825202709401120ab1e0005002db00012c564d28007008111830001688008,
  0x802fdb000a8c80140800529080090500391d00b808017f50393cc82a60803f5900cb1080ba0800f5b0011ac80a2023a7800140800097080031d087d71003c0800eb705b1f8803c080036d642940804e13250c009c080006109688c807e0800301080059500a871000405f508026a0847e1f0003248210054aec0002a535f000060c62fc0066080037100d0e8801e4853b4001603f510004e0a81ec005c080296f00569c800608066410008b08018082ee1d0000e0801c08009fd018d08802608045f500097c80040800c83003c0c80609edd1400560801b3700512880640800f4d001aa08032080107b001cb480d8113bcc0174080a511002aac84e4080076103f5f482305b0ab4001c081afbf0000cc80aa51d99000300804a8f022f10803c0800409003c2880283984d8000c08df279000030801e080cff10018cc801a0c338000040bd1f8002a080033500d4f48012bfd30000420806efb0002f480022123480040,
  0x161064006e08023bf01ee20801014a48000142f2fb8007801aed80042197f5c007c082acdf0006e480060994e0000641274c003c0801697014f6480188f45dc00900b7b9401920801945000d9880da3bfc9c01e40801b47001164807a08151a9000178810c2492a0008a0658ec0002080069d03fde88016080a4e10002c480620407c8006016d7b800a20fd46c003cc9055400de08186a30000e0813e0ac1d4001608f2465000018806caa0fa000fc3d1088008c0804031001030815008021970012d0802e080247d00ad7c8060081040900021c806c0f5c4c002a080b01500052880720803f67001ddc8006080080f016f088030dc33f8008c44c8400178a13d90033208060650043f4803c08003b3026fbc801208009eb0028f0801805a860009408004a900a218801208055790203dc800c3b6b74005c080ce8f003ecc8088,
  0x805e210004788396080038b031da4801e08003f508a320806c080326b00089880961264fc0036080028d074330802206492c00240800bcb0065ac804208045af021a208054207ca8000eddf77c0022509958000c51c24000180556500090080132702211080380801c4f002c8081960802ba300e37c803208052ab002dd0801c080006d1595b8806208104ed0003ac84ba0ff780008a081013b00048c819e08002a502f61081ac08012df010978800a0801cb705d00c803c08047bf00038480020804b07002a68800c95a43000180800329bdd900805e080694f0011f4802a080079f01a8508038022880005e083965300033c8086021668000a02ddec002c214b140006226940008801afd000d20800de7382eb48164024c340142080048b006fc080325d554c003c2b61bc0076082bccf0000788200080025f02292880a8080788b00ae388078db9ae802b60ed09c00a8,
  0x801b050aa214803203ca4801180941caf0000188006084dd490000e480540807a270174b4806610000351557488002083c7370003f4802a0d085000280804193000a8080600800b895f67c08002080662900484c80663da53000240b4ed800160226d4005c20587400e2291300004a04cf840784086c17b0000cc817c073e0400481cd3ec004004260c00322255a800301cdf980012080179f028c6c803a040200000e07a7940010c057540024080006d482d3cc01209ac38004e02117400147ab87c0028080f293002f9480440808c5300245c801e5a5480001008cf57700006080083ed7700034080038f368358801818a7e8009c6d758000a8081eebd00057080e60856b403e836b1b4002a08004452811c080780396f0003c0b1108001a080187100337c808208006550203a080080800e2f00cb308024,
  0x800bc3003ea0802c080089f09b3d880ca08027b3018ccc802c0ee60400042f778c0114080015b080033d029fad003828607c001208031ed0111f88088080c0bb0001f88026170ddc008829634c000c0e5d1c00260800e7100a6e880c4080002920280080f0080080f6c1860802c08017f3090668807203e4ec02e60801a801040801bd100b830817808000130dc6e0801210fbb400320484e800903e2dc8003408002878059b081640800059080031312153900cc0c967000d60801ec7014b1480fc01b954003008001cd01ffd480d208006a31a851880060801c990a7304802c08007e1001cc48090080af130002fc801c080315d01514480840800a211805048050baa7ec003c90b23c002408001df0c76f4801e08143270000e8800a02a534035610328802a401a460007a17b3e40186a52c60002a05e3840012d982f8000a08fa8400180804f870188dc8054,
  0x8d709f000018800e5607bc0070aab0a4001e0800e3b00b8b0800c08255a10008288048461028009c080061f025ad0804a040c0c003c34dca4009025445c004608668590000d8811a080208900542482960804255000ec8818c080130d00fa4083f4080010100f2588110080ff8f0008d8800a08001d301323c8008080650b018a4c801208002a506e21080180831cc30001c080a607319400201002ac00120802a6d00ee10805e080038b04be1c8042080064d5f619080060800a8141304c80360814329000df8803c080107302b560807e080950900032480620877a000120804d0f03b72c80580800d03164094806009cd8c0012080571f021dc880b017328803420802fed06c90485ca080bc1d000130801c080ac570009a88012080869900111c803008002c50800337017b4500140ba4540036081556f000220801c0208c80072473eec004e0800c8944c0b8804e0800f1701557c8012080082104d6b8c0020de8140022,
  0x8975c00160a0de80048360108003c0800059271da0802408043cf040008804202706c0012080024b0d7bb0801a08021c701736c800a0802f050023e8800c08001b70357f080da08028d50c3a9c805e08001df119b2081320802a4f002a3c800c07a3dc004803a65c002a33c3c0001e0bde1c000e08000e50800115015269004c0800a210848708024080925701240880360800d2b04c34480540e984400240f465c0024080169f1a4834802a0806c19001110801e080715f0148a4806c080047f02a51c80320b6e1800040801675029df080080800c9d073700800c29cdf8002e03762c00320843a0b00011880180800b51004c48806c0803f91000520807008000e5080015b0138c1004e614c4c001a0800d8d26d19085140800829005778804208005ad3a56b480a80802af1002a9c8032080084110943081f01602f000420806c59001b248038081239d000424801e20e400004608273f5000564803002becc0006,
  0x800e75009dd4801e087efd7000090802a05d834005443c6bc00240802231001fec800602c100000c08036ad00217880600609d800240de5a00054080bf4d001098800e08032a7000af4808208000c108001d3081be900f8080033b00458880be0827eef0001a4810810e33c001a08062d70002a8815612baf4003a1107d800c2081cdc500014c80100800d8d12b5ec846808a458500006c80d8906d8c005441636400380801307001154801e50f270001c244f08000cd8b28000265e12840012080080f2028d0806c7d6be80064020d9000600822319001110816408005657adb6880de2ffa64001e08000df071d70803401d988004e1992b4002a0800d87012828803c0800b1b5ffca0801e3f0f9c00ba08016db01d3d08014080179b0a872880660809cd9000a1c81200bde5c0360058664014a4f40d8001008003975943188032080007108000e3bb1b4d00a8,
  0x800b030055848016080150b0048a8808c08008591389e0801212f10c00280804fff008c1c800c08000e5080011b036d4500202edd34001c968a0c005416f59c001808006b9016dac800205e100000a083dbd100003c804a3ec75800100789d8009e0800de50df70c807011790c006c7fa28c04320800f170164a0835c0806ac9019a38800a52eb6400261890e800306d529800e808005e70f985880f804e448001609180c000e2403e0001005b2c0004408040870235e88054261310002e08b3c1700009c805602afb8004c082cd550000f080021aed24000c081368500155c8022d84ef000060801bf700fc9c801812768c002a0801efd17e080810e3dde5c004a08a3cb100007080c405db88033804bf68002e08001df05085c81d6080993100e5108216497d2c0078192c5c0036044c480018094f1f50000388046,
  0x135bb8007e08031f7011e44805408001f748a14c80560312f8000607e7cc003c06d83400040805e310005ac801404190c00f6080e58500120880940800239010e60802a01d784001e1007d0003805a6e0059807cb900288021de0002c60ca18003608014710015bc805459938c003a08001f728a28080120249cc001a0856809000038801c080049d008c70801201fa7c000cc9ddac00500803f37014374805808000e908001f30209f500860cd3b8000a382fbc001a080038f0144108046080bd5f0087b480080800b9305d5a4800c1fb1ac003008042c500266c80240800b8d00674c803c35f6d4000608000b30214d080d00802fe7005df080420800d0f0023c481980800fd33ae14482781ec7fc032808001eb018d5c80e611ce30021008008f5003430800a14a834000e0804de1000580801013a2e00026086d09100010c800ac57f00006e,
  0x64231800602ad3c8000e485524005a12b5b800240822159000bb081600800529004830801402dcf80012080016f01574c82680800e2f434c64809208010730027b0803c0819e1d0015b880460822f9100012c803c0801b9d01098c80180800f4f2ca93c800e024238002a048a94000a0805491000960805c08504e3000098805808000651bda288030081572d000be8801a0d22cc001e080138b04c13882c4080b819000b6080ee080017500a26c80360800287063b8880cc01c740005c0800e874c7278803608160b100013c80060817b5d0028f0805a17771c00c608042d30367d0804c11419800180800dab61aa7880ba07e54c0018082f4cd0000fc8042080142f0074a0800e0b317c001008009a90aff44804e08067030007c880b608035e7012ae4823e08009490173a080de034ddc03d408004eb006af4800c10a2c4002a08001990be1308072081adc001008003f10accbc8024080065309e0348066,
  0x82584002008001cf3a1fec8012080018d00d6008040080121d001080803216a6240024c3c3f4000c3c850c00040806b75001f44802c088fac001608051a300357080203b1b5000281045e000260806c67004c5480e408023d50266cc81c20825fcf0001d884268e4be4029405981c0034080023b053b8c804e0846c310004b080680801433078ec0806008003b92936008034082fc5d0002b8800608010fd051b6480780819df30008f48006058a10001402ce18005e090629b000054801e080277705fa90803c080222101c7b880380a18993000008806a0807ed3006aa4802abaf5a0001e0800209007614809e0800713777298802805188800262b6084004266c4b800d60800065080010d5cdf9d01320800199014e6880740805945000910803408348d1000108801e080068300a65c80202b3c24007c08205ff00009c805608006bb0969e8813c080008b42f630806601ef9c018209af00034c,
  0x8022bd002ee88028086ceed0000d8800e9065ec00485da28c007208009f50016888030080063d01f7a8800a24d0a400507bcf1c003a06621000a819cc80017c2f6e48053e062214000e08c368f000070803c080df1f0025e8802208000df0242f4811a13bf00014a08002cf0adfac8086027c2000060801885094a0c801665e008003c876ab0001e08a03c3000024802408001b100ba0c8018080398b01c56c803e03bf80001e62eb74001823fa5c00423f871000181b14e00024080a423000ea8801243d4bc001c02baac000e08003370401e080646b7a0800388659480142080205f00987c83c205846003e2642ffc003c08000ef022944803ec32af8001e080b5e7002d64803008672070001fc809a0803277003eb8800611c304001e023310002c080be8d0007e8802e080016f022914802401b4140018,
  0x4598c00220800f2901d05880120800c25069294858e08029e3001008800c0d4f7000800843c8b000490807e08001cf07937c80164b1338001408270bb0000a08048038ed000660800c112d547c800a8008b000780806485000fc0802c5f5138002a080056500472c803a2c41e00060080101f001620803203c52c00306db70c0012a313a8000c0801a11047a20803408003cb2aa9f8810808000e9010d28802408006ad9b6e2080061c4f94000801c6b40052080232f0014a080860801849001b8c80720801337224c30802e188ff4001e65ed580030122dd80044080018d054dd0823a08106d900274c84b46fcf9c0008080002f1f3d2c8042080006708001b102aa01003c08132b50008f8803602a4dc0052bda8d800d226024400565723f80084080017b025ea08094082da4300061880480800a8103436880427a4c540018080ab71008ff48012319110002c,
  0x81b4150001788004080014b70e000806008006df0068408084080157f124c38801805d8e80036080041b05433c80b004f24c0042bf498800180800959002518807204bcdc01b008005516b75ec804608026f51034e8804822a298003001fba8000e08031c3030ac4804c8ada7c00ae051738001e080e4c7002b14806022c6bc008c025594001e08003df095858801608013af037d7c803008003a102b05c802a080a7c900286880b40803847000ae0815e03e14400a80f69dc0382031530010808005510d6200803e0804643002f8c80043d36ec001e01f140001a080337900cb54800a080014b02c74880087640d8000a08050830016a480ce080c2930092a8800a080151f000e34808c0801e07000b74800a3251e8002a0800e4b014ba48012082f6770001808090043f200048080010d122970809e323d1c00c00ae88c00a032cbbc0008080148d00f22c809c,
  0x1e8740054080025108005c901267d009624917003b208001b10107c48402d662a8005a080025f0148d480e005a5a400460a4a48003634323c003e08009770215208022080099b0c86ac800e0800e350064c0801e080006d05726c804c08004cf0a30a4803c08007f7178d9480260807d1b001048803c07d090006a0804679036a5c8014080f941003e5c80480801021058624803a0fedf000140337a800163d011c002044f6a4005208010c90017288008080a5cb000368810201acfc025caf6a1c010a084e1800540d77b000cc0818d80330096ae8002804d268001e0800d8b00255c80b003ae1c00d6080040703e2e0805408002c560cca88036080c719000f0c80060805539002c4080540800745651858800606324c002a08004c715592880200800ceb001538815a2d8784001e3c229800482c48b8001408bd1b1000050801c080412101bc1880c8,
  0x803481001410802a08000a307641c8036080079d02613080080801633021dc080160800e350d7d24800e08011a1004b3880060802593014dbc8006081b5510000a080cc48d9a8008208004a300414c815042668405f40803bff000534809c0f4c2c004a08005fb003490805435727800f008113810003f880180817d2b0000e8800a5da68c0078958a4c003e0771e80054097cce1000010802a962fe40070b8d3ac00780a2aa400060800c61031020803208018a7012e5c800c8fce9c002a0830005000170800656240c00060804205009d788018b90a98002861d508005c08002ab0312408036080a87d0007348036a2f218007c0809aeb0001b08056081aa290000c4802e45de48005008003970059088042a2b354000408014b7001014803c08b9fad000024801a0802ea50005f0800c080035906d018805a07936c0006080d991006ae880540915100046034e240020,
  0x8737800920801855001bd48036080c499001138803c0800fa70ae5e0802e2e947c005608041ef002788819c3736e001aa0800eef004314805a6a4088002029673800ac08000975049008348552c3000f816be8000900803e0501462080103b3940005a03daf4002a07c4b800240858469000090800e050254003a0800013080006580bce10030d6d10000f20800259006464804e08ce6b100008080364aff44002a0e2ac00088080004308005a70374110032025bd4006608420f1000080814a01b574017a08b1fe300002882e208114a700086c80103a56cc004e080a9070002b8804e08009850222cc800c0462fc00480cfb7c002c42765400220bd13800240800b230063f0812608008dd010a3481646d02bc00f4080ac1b008a9c801a05fda0003c08228d900021880220979ec001eb3f0280044080033500b4a0805802dc9000f0,
  0xc1d58000608083e90009cc8056081003f000220804208022310989cc80520805f650030d8808c080eb6f000f20804c0f11b8002c01d0500016acc2fc006e25ef38001008002a5007ff8800c0e20b0008a080ef9f004ac480121d0958000e08000df05206480a6aaba7001c80800607006600837e040aac02520805855001da0812c0805a13000318801a080399500d094800a08003fb03dbc0803e0808a230004c4800c08030950296ec80b20801727012b88800e08001e700c70480a008000950800175058e9d00440b7a9400480816ed70004f4809aba47a00020080121f13a560800c3f6428000a0801387028aac8020080bd6b0021f480600489a400520802b330028b0823c08007270151d8807e0800eb70035848004024dbc015204eb50022808005f3007ea0809008000d3123980802e4295f400180729e4000e01f7c8001c2800005d27b60803c08000e30be39880080800e8f36ad688118,
  0x805b3d000430800a433824005408017e100162c80ba15f48000a42adad8008416325000040800c77001b1880500800a81dace28807c06d5f000e626ee1404d408b62f300002c820a0829cf3000cf8808402fe00001c5402b8003612885c0012086778004212996c001a08036e30008808040080003b08001cd0d140100c8303c100004080112d003bb880e4080002577a42080328357d4009008006bb002ec4806a08006f7038fb8801828f6f80024080013d08001a5194d31000e8e570c0010027d44000e0800d130014d880362e6ccc002808005b301e9b480061d331000061caa0c003c159a8c005a08040210057a8801808009fd01ce1880180800acf0b9a18807808c8f0b0000488042caf854004408003a107396c820a080d76b007298828e082317f00016c847a0800b1100315880360825ea30002d4800401e9e400120800f250018608072080042d00b2bc8012,
  0xbd71000300800acf64c3f0800c5f29d8004601bf54008c08026810017b4820a083ce35000040815c3d5c8801749dd9200090024b00005e08000d31419e48024080026900c66c80d8080062f00de9c804e080043f00ae3080086b7a6000580806c670044d0807833000000606f45c0003c0434e801ca08003fb146804813808052a502d1fc80102f8014002a080005306be5080020eee14000607d140000a1198ec002a087b28000c0800515011dc080a8053790000612fd74003e080098f001d3880fc02d6700240075bf0005e08004eb02dc0c809c35d51c00f208002e702735881fc25cda000ae085511b00008480120801f9d000960803608018a7000d8c80b02cc75c0036080090539afb880b20800c89424b0c80ba080006108000df2bc0b100140e33f801240806011000d20805408044a100c588803c081b7ed0010808044080ca730004b88024,
  0x803e2900082c801667de8000684bd330002a13d594003c08003f1019ab48036080544100ff58801c0802ae300144080060801345001ca4805009a7fc0072080a0390001d085e252c5bc0034035cdc015e080166d0087c880a20803f7d00040c8006080161b2e9a48800a2457e4004846d37c005408006ad0174fc805008025ab019b5c80a06879e4004e02c610001e1cd10c005c08494cf0003a480900833e4000403890400028682d000400800905522630803610928400120804859001680800e0802c9f008e048042274520012408000a3023178825e036bc40236080007f0c90b080360800b29005b24801604855800480800025083c8880b608ba69d00001c801e08018eb012ce08010080009d080061701ba81000c088d79100010880660800dbd008a3c8086080157d072d10807c038898002408036d1015030805a022df4019a038a280178080259f00b7188044,
  0x1ca50058e7d161c000c022b04003408029050a82f4808a08001c9010620805a161a54005c0801931076d6c80400e1054002002149400b8093881700000c801e0844aa10004988054080280d0123608056a4904400a6080004f031d58805a081c9d30000b4806c1373ac000e0801d39000b80803c56b4080016043344000e08003ad77dac0802e02354400540801669122844802c080a0010002b48034080130d01fdf480320801567003cb8800414fc1000060802b6f01503c808a080051101af1081324398cc0504082c87300006c8012100fe0001855b5d0003808036bb0832c0807c2eff3800aa0bc0bc0060080014b0778e4804067425c0008033b240006074ae800180800f0b001618801c0800409027c9080180802c81000600818c080006b08001510e29c900a801b708008c04558000900820c770001608016080a85f0004a4802c080064902887c8018,
  0x80032904f218800c175e00005008ae9f1000020802808773750001b08042c8cfac000c1d22fc0002309af0004c08019cf028ae880ba080f7630001d480b0080374500067c800c21b6840024393b5c000a12e190005a91647c00e0080059901ddec80303290740016080051722ec9080440800125011a088022095568d00002480120800223080029302c82100ec0807dbd006148805401bfa000d2083ccf7000044806008002bd0656fc800a080c92f0002288038024bd8003008029e9079918850808002bd00bbf881b80808923008cc8802299fb04002464952400a208000e5333a6880b4080009708001fd07c621001a5ee13c00060802f750049a0800a08061930259ec8060080019908001c9030175003008016970694bc8024081bc3700063c800e025fe800721216ac002ac1d2f00060080281b09e7508012b41624007c4f4b5c007a08002b36ed2c0801cd959d800480850ff90000a88194,
  0x80062300bf7c800e08005d512c368801c083488b00033080080800371004880800c210ab8003008001a3024b0880d20a4b3c001c080199900c804802008003730100cc805a09cce80016082da9300048c80d80810c330006b480f008001a300c1ec811408012b50050c4812208011e702eab0812a0800a61235404803e02e940001804def00004080303b00bc2880260232e401020802d1f002d8880f4081b9fd000510804808010210b3dc0804408015b5006638808407159000f01bca900198049760000a4006bc003c01f434006c08002ef00902480320800bcbb0682880b24e270c0032257f3000f008016f914e190800c0221c80030086bfff0000588096086d3790000d48070d6b1a4002a08c0d5b000048801e08020ed0091a4806c08002230ff38480260821bd5000a18800a085deb300009c805a0804a890013508054091453f00004882302d8d3800fa08026f500a584810a080220f0006a08304,
  0x80828500020c8054937dfc018608042430030c88088080ac37000318801e08805c0054345eac0066080a0fd0079c88008036028002408000591957a081b4080195b002868818608034f10011f481f4762674001e576c5800123d907c00420f45a0009638a5bc009a04bc0000380fa03000b80815db1001ce080f0085aedb000240806208007b500616c800c080766f00052480062f9bb8002208018552137a48078080018d03fdec808a4db89002d008083dd000c308002080254f000cc4803c0804e8b00199c80129a32100018080016108002f90197e1005e080c71b00672c807e0806f790038588008290b88006a4bd0ec001a0803b590006108064724d8800180800ad9004d88808c0801127003740802aa8ec7400c609266a100002083340226680020085751d00020880780800761045358800a080021d05bfa4806208009490234d08070080222b03b79084042411d80052,
  0x989f400e02cc56c00c4080566b0003fc802c08006d904712c80a09450b4035003a54c0030080077908008dd0021ad000cb5409c004608f7d80014080e6d50042b080480801421004c008040052c800066095934004e0a2fd800060826d670005348078080871f000cb480bc080446500149c801211fa80003008027a7001060800a098bd7300000c808c428bfc020a080010d9349a080940800283046ea880021026740046698ef8004e08057af00036c800e0802dd3023c50801e08019b5104d14806408023c900fa5c80140801aa700138480be0886cb10000a881b608079010005dc827e0803a2700836080060806e2900023c818408006f1dc3a1c81380807741005e448036080051b00b1f08054080609d016218809804ba5800040800c41011c70802c04fbe8001c08000c7030c0080500802f830071208048035bf0000a0800ce393fc5480440816897000f64803c080108513a164800c0804fb700d874809c,
  0x82fdc100012c800cc54fe400380804c79032554807c080ce930034ec8024080227f00294c814cbb2a24014e0800e2f022fc8800608001bb11f79c8012080219701b348800e838864002ad87bb800040806283004ad080060808af5005ebc8032b5f82000b20410c400921341e8025c0802f6f0415e08110080061f008cc08030080233300796080120803b2d00125c810619f71001a41d911800a8369c780026231a3c0066080007f05d700802a03a9fc002e5cbb9000200806fd30005f0801e08b4caf00001480540800db710e65c823e08000530b5e308060080046300837080680b49200060080006b080035906ff2100060885a40018080029521f004804003491400500801d950100e4806a0800301008f108090167eb0006001e150000e0800bdd05dc7c800c080003b1f81dc80d0080069d002bec8056080028d11f4d0803602db44005208000e508000ef49b24101a439a2d8001e,
  0x3029c000c080d685005dac802a08011051929a080ca133b6c002407e57c00e0674354002e267d98001408001f300a000803c847178000a08007d3005ab480180a1cfa700000c807e02785800260800d850056fc80d60809f4300de9081d60817aa30003dc81ea0ad1f000b6b8db4c021c2e12fc00b202e3980056722d1c000c0801271006f0481020800f25002f008040080016732148080d80211500006264c6c00540a770c000c02a06c009601d9e8005c080aaab000620801008000d3058e00802c4b2fc8004c0804bb302037080500399700078080529d006580805e08045d90004a4801208001f7850b6080d2b206ec00bc248f44005e987c48004e1ca034005cc3fc7403f0215cb402460800e6b28fd088030089405b0000c8805a0800c7305e394800a0804bdf00096080620804a5700259c802e1367400006,
  0x818ed50006188020081723d001088804e025724005806f02400b60800745146c20803c08005570517488034080003d080006d2634c102600800a93005c80807c080013301960880504f56b800a808f3d8019208075f5002794800a1edda0000602c484006602a79801520800d2b0e20cc815608357d300036880161a2a9400360262200074aa23a8003cc49e40003a1e612c000233189802f23ae4bc00d21e0840003620dffc00020879ea10000d080825acdd4002c080637700250c80220fb85000d8081093d000180804803e850003203c3d40052080013913bc1880122be4a4004a0800989048af080220800175a7c424803c08000df1811dc800e0809a910003b8801e080064704ccb4808a08001d301ddf8841e08ee28500006c82489f94c4014e08000a308000f1019f2100320564bc001c0801949002cc4806ccc7e6c002c08011810214cc8024,
  0x11ec6800ec0808b9100089080880803b9b02df0080ea083f7610000e4826cb8a7c4003c06f4e400b27dd2b801f40808bff0004708154077e38011a07929c017c080366d000ecc80424e78e8000a04b4ec002ca50a3400060800cbb003340803a03084c000c08029690318e48026037628001808051710003388012080025f01f8c48030081097900542c800c01ee24004008005c90165cc80721af08800420d7a24000e09ef780078080ec7b000178813609bd24700000c80548179bc03360800269452c28811408b3800068092453700001080300800d8100ff708244080044f066ca8822e0f3bc400500802615008e6c801e080031d021070801e080033d12724480120802867000e508006080d48d001fac809002936c000a08006cd005e508042080259d025adc80bc023b4c005208000e318efd0803218c80c0006080268100ece08004080a8fd0022c88060,
  0x22ae800cc081a5eb00030080aa0809e33001154816c02e974003e179638007808e9d8004e08001251c468c85440800133052fbc80320801115036e20802a080a43b0007f48070c69edc0008870bec007608066f500c3f08048080151126f460800c080137b03bce8800608005cf01c23c80140867ff90000dc8004080008bdcb6248018080015100b36480ce087b85d000100804c08004090a5ac8800c0800bb90e7ab08092076e8c00885b7844008c0425fc00a80804db103563c8066057ea800641f60e00096084b1d50000fc80bc08001bb0235fc82c808019510070a4826608002ab023c6081b40a76b800a8080047f0301f88002b64ae4002e1704a8006c080079f02c4f08020066170002a06ac7c002a2e1ea8001c21ce7000261a86b40046c24b88000c06cea0005a08016d3110dfc8020080f0a900182c8010087256300003c800808004ff00ca54800a,
  0x4524c000608003d700c8a0805408005d100cb5880b008000e9080056502537900162500ec000c0a815f700000c800e354068002408007cf08f030803a58a934004e0801c2d07896081b20801e2b0475c4800608008c308d1d080301e40700022080023b080028101403500020f8c680090080142f000f0880ac0800bb70df89080120802975000d2c801808002930075248048b608bc00540286ec0216291bb8020488209003ec088fb81000088800cad13e0002e080c2d5009894801451386c0078107b240028080002b2d3e94805c080043f029bcc80340f3384001a054d580058256e48000e25ed64000a04f338000c0801e950016b0802c0805db902a428807c0803ee10036c0801e0c88bc00500800e4b002714804808075eb0003a4802ebce87800861faa64007201b488002e08027d100132c8038083813100062c800c1f7adc002a9dbe9000dc,
  0x800ed1000f68804251f62c0006023948001c08004a915dfe0804e4b9dbc0026082b9a500068880100510d8000805e6880012117d6c001e08002e70222688004045ea000b00834a8900014080644955e800204158f800c608007eb23e574808e051d5000da0800191080031d00c455009608000a703d8108048081b77b0001a0853a080029302989c81808ddcb4005401dfb4007802285c008208075a1019c50802a08d414003c100003b1a93ac802004edfc00420803e65010a008054080018d111e38802e080277f0ce4248042083e0230001f880122dc81c00023a795000a66c05ac008a0807e2b002eb0802a08006790617c480780df5fc00300800191035e1480200800727003a348030088a93100009483d8086adbd00002c83960800281039e90800a08060e901fa04800c080079f0132fc801e20698800121822d400ae080085300b7d8801a080003d299dac8004,
  0x8007d307e4b4803c08018d70080fc8040d60f8c00309d3b3c0008391d54001c03830400240806e77002bbc801abc73700078497aa0005808014d51edb3081f4080249b009d78826208012c10e2ee4832a025d700050080037108004a300f491006038b450001237745c00160800071080017f3e64010074080064d008228800408212650007b0801e0801feb001f14804e0800c2f08c3b8800208024f70006148024029284006408000c5034404800c080100f0103d4805a0812ab70002e8809e0801ddb00d08480041b03fc00080a5d3c000a030a50003008060df000c308012080046300f60c803e11aad0003c080006d3183c8862402d7f0021408005b3199cc8803c1fb870006003bd30000e0517cc00d030000036059fc809c080176300618c802a080035906a158802a299dcc000803401c001804d474002408022030007e48034273714002015bcb4004e,
  0x6f6ca400840803fe9023a8c83280811bd500161481040800e7d00104c8004080013308bf44805a080028108002e700f1f9006c02ad50012c08012710062e880fc080048100bca0800204480c0030081b3850000ac80420809a9d000d18805e08002090920c4c0aa0806c5f00551880ac080035500bfd080500800cb5029510802e0eb3d4000e0800f25002d6880180509f8000608019450015ec801c080026b021ef48006089b73b0000188090080460104b8588020082bc21000068814853bde8005c8c2130001c1c111800740800d8b004a90800608003b90287fc808a08003a900f3b0801c039378011002dbc8028c21d92001a40808fe1000888826c08011d70bd68080be124f5c00321684a0001c88780800440800aed2dd8e080180800abd425ad080180813ccd001e8080042904a8003c033c00005008009550bb16080de30f2bc00241a65e4001601bcf0004229256c0020,
  0x801aad05dbf480080834ac9000154807076830c001a14d508002807f3f8003210e464001e080e8db001b3880240803f7d002b608024080015108002a104ca19000a08049df00b34c806c19607400661035600018084beed000090800e3d040c006006328c00060803299015ec88022081561f0001bc8024080217d00f9248078080032b7319dc8110593ffc002e080095f1a4bd080020802e5b01af2c801e08009d9019730803603923c011404188401b60804dc900283082bcb90e9803444163f000100802e9d000690800e043f84007c08016e1023acc80481c794c000e04ad700042080083f0089e4800a080c8390071e8800e027644001c36d6a4000c083365b00006c80b4080055d02c91c803c080271900870c8014080b93b0006448004080021d1ee5a48024860184004a08009a3007540800c081d03b0000c880780808015009998805808003fdb3a138800e1241bc0024,
  0x80010d0144e48006087d98005c08017e90e88b0811e43c3d400420805f11023a90800e0802405021f4c805a09c0a0000cb97c38009003633800040800ddb001e6080321a4b9c004c1ce27c00320c7dc000280805f6301da308026080f69700145c800c08012c12f4f4c80120802eb7002a38803c2f3590004c080538f007c6880240f7b900080389f3000c43ca098004a15a60c00ba9c4c00009a5850cc00443a599402f201c9e00170080100301d18082fa080733d004b44818c049b74001208000a3433210802808000e53ac800802008001250170c080120801271202144801808001df0130dc805808049ab02b764800c051c6c000608040b704a4d8804808006d91abc38808a08008bd1526dc805c02d88400b2080061115af3880de080064d022efc80120806ebd0162a880ba08065c5014b5c81ca0c0770015419e108026c22dcf002da,
  0x814705000894800c0800aab00990c8018080169f0d9c44803808045310041b480362758c0006c0801eef0017a8803001c4a80108401fd8000a08000bf064e8480142f3cec001c11226c00440800edb00cc7480040c2064009c03ab2400200813c1500022c80dc080028100912c806e0803e1d0051288082080a74500441c807eb19c1800f0bd1bd8051008000e51f95a8822e0b2c740032081d0ff000308800a0803e650014c480200f54a4006008053f5001f7c805a0800989007c608018057890001c080018d08003a90173290012080006d02f72480fe2d1e58000608127fd00355c803008001910800301021875005e08021850010b0803c0c4e48003e08011c50125248060080020905f884801c080149f000c2480020802abb010540801e81c28400280800dc70013ec80440801ea1007c94809016be2c00060d7200005e57ebd40014080050b080059f00307d00300bb18402b0084f60d00023484d4,
  0x8016c30c765c801a0803bb7000e60808408117df0008788076080007f08001c93548dd008608260a1000260803008052a501cd808024230a580006080bff3000bbc801066d8fc005a08000490a9d58802c02470000b4082df65000448816656ec14001201b288002008002410394e8803008007e1a23a788054080038f1a8ee0802e080398b01c764807847610c00bc08323410001c481ce14050001f60813157000f6c8006080071f016c68800c08022e105cc10808c08e2880106080c02f008f64806c046c44021e083b63b00038882440810b6100051080300809d00018080003d785ee08026080c1150029b48024d3081c005a833b48000a5fca3c0086080092301653880280a39680006080c1bd000bdc8042057138006201f3840012998630006c2948780052080082900765c80c88c9aec02380c9864017c50af44005227d698001408066610159508526,
  0x82a028006e08023dd011ecc816c7661ac004a0800335039fe086cc4431b80024548d400010080029590c36080a41bb2b8006c6fb6000012080028700e5c48016080128f026130803831d5c000100801a890022e0801208000e31d8dc480321a9fd801f208021d7024284803401d4e4002a04b198000619332c000c096354001abac7600028080014b080036d01bf9100182b0aa0009c080305900370880c8027ff80036023d04013e08009710126b080ea033604002802193c002c084ef310002fc80cc12800c002e04c500001a080dc9300029c80820c9a98006c0801da50f54f0806c0926580098779fd800760800125080013303447d007a0814d85001d98846c0215d0002412a908001808066e300bda880180806b2701bc78800208eaeb900001480466bf328003c0806dcf00f78080120808a23001074801a886258000a,
  0x826dcb000098804c080015d3bc1608092083cbb10000a4804607dfd0009c08001bb51f4c8806e0801a23000e9c80360316d0016c080079d66d8d880480800af1010518801408008bd52b7a082a602635c0082033210000c17f3b8002c228c200024022ee8009a08371e7000594801844facc008630d8f8004e7a0e54001e0800fb300b590800c1f082800103c1b18003c182a60000c080011b382368801e08123df00099c80084d1d9c0004081de9f00072c808a080458f02b7a080bc0801a21014cc8827608002d702f4ac83760800b8d02001080c808009056c1540821a024dbc00d2080529d00055880120801163029cac802a0800ce3001410809c080478900be68802a08015912682fc801401d704001808003fb4ca74c8010db5b8c004460cf2c0006086b75f0000f880180800a3906bcc8808e080490d001fa480140fc544001603d4880008027e4800a0,
  0x43a4000c00800e8f0aa640800c08023d500640880240800fd303d26080387879d00028080017b08001f70cdfe1001408005b30194a88004089f61f000090805002c090000a0829f8d000144800e33dee000240819c87000098800ad65edc0072074b2002f008000c5080015d01d501003c080a58b000aa8801008005c9004998813e08088ed00093c80781ea2cc010e08273970007e082f40812a5b0001f8818003c828001a0c8f5c001801b2540018153dc4001c2c4b4c002008a3e1100001c80060b6320003c0813bd1003bc8806a08007eb03720c80a80c09fc00082179c400540f6c6400be2abdf0010a02ee14005e081c369000cc083268eeacc00a0180000d64e3e48012081a131002130803808009ef00182080303f22c0001e080bb4f00112c806c0800ac10180ec8016080207d006480802457c5280032606bb401ba08005b308006c5002761010208016d9009f8481b2,
  0x800b5701bf14801c04dcc400780e8a1c0120080051b291174803c083019100017481b20800c2f0b4cb0805a08001b10800397027f8d00b20a507800503d0f1800fa0802ba3047acc857c0808ec70005c4803008011c500a134805617b12000360800bcb05f9bc806608149a7001a08803c078790006a1795440066185eb00044275858000a0811173001af48014080164f03172c801804e6f4000608001f702a490802208057d100d28480a409fff4002812767400fc05b374002a028ff8008c0802fa5005210808a0820b6f000e24800a4f5768000808002f94acf088066c20bdc010e01c070028808045e3008e6082ee080028d018f2c806608000c5012688804828ef2800600801edd00f2c880160857ac700003c8014080478701cd2c805e0800151ba139880b48e0650005a459684001802a5040054080319900165c807808013c3029a3c805a080115f0085808060,
  0x135ff80448069c7800363219e4009208002934992f8810c080acbd00ba0082d6100010721d71c80020800e87037cd0802243d88c003004f74c0044080026502be1c80be0800425430a5880200801a8900a288803c080b04700067080348a4ea8003008004b108005b3005299004e0d3be4001829d1ec0056080061fc74cf0801e08005090203b4800c08003df008924802a1f8158001e60937400d60800acf0e35208078080c23f000330800208021b300215c800c27698c00c65b85380322504fcc00140802a9700495480f003825401b4080003d080018d089d55001808001df0ad784803e022ac80132999134010c0800b3f0015248146162320002e3521f400084ce574008e29f568003c081e34f0001e080203cd4600012084246f00026c8018080009d0dff048022080028dc3a9f8803e0c529c0004080050304dd54800835bb7400a0080013306231c8050,
  0x28fc4c03ea080033b4e7c30808a2f29e4009c0801ad50351f48028080063d0f80dc80060800e6b0026e8801e0800b5701334480301b59ac00240803091004be4800608020fb0b5248801e0810573001554804a08003fd0055d8803008022bd09bdb88066231c1c0022a01d18004a08019c708e8ec800a080023b0dca10801208035650167c48086c38bc0000a05520c0090080a4570001ec8108166104006e08015290cdae080480800277cdc4f0801c0800f0b0657a88096092f36500000c808a0800047080009d086089048c08157c10013808008193e70002809d0e00038080007f080041b0a16f1011813b48002781f699000040800c5f001d58802c583e70000603f59c00228f4f60007a0807669000e9c80360579800076084114005c01e37c007c04f73400180806b9f000b94800208010b1071ab080600800c31001a9080220808189001584808a080020b008d4880800594e80030,
  0x1842a8006855e008002e080020901d784800c088ebad00003c8048080047f359dcc801202c3d00002080d715000e44800a080fc73005568801207083c00d2080232900087080500679300004060648003c0800c110363f08062082630300050c80ca08fcb8022408001b7066a10813c31af28000204cbbc001202bbd000160803aa50012fc802c080008902d934804208028490032c881987e7da8020e05b224007408021e90045ec802a080024b021ec080780805f570006d0804e0800e2f3661f4801e2dce180058382d8800500818941000188800a0805ffb000d44801438e3cc000c08216b900008c80580579e400140804e3d00037480e208002bd06e0888006081e6910000b480fc080417b0039848030bf20d40012080cfa900309080de0813267001a04802c047b3c008a08001f730cef880704cd56800240805c1d008520805c109e0800e4d23b60040e,
  0x5c52c004401d404002a5837f8000a08003050217ec8014261724001095d2c40018cb5b540014080179f01342c8006080148d0033b88090082daf3000b0880460802eb1013f2c804408008270267ac8064080263b01a13c83b6081fc63000ee0802e91335c00609c29ac002610fb68014a3b7fbc007e09ef781000008800402fd6000ba080112d003b64801e0800e2f16545080240804511003b28800e0802bf907f5ec822c2884ec00080808909002744820a081f55f0000d0800ac9f06c00420802351026b3880140d0cf0001c3f26e8001eb4ac8c0084080102b3bb01481a4025c7400620b44e80048080023900d4088004058710004a01c8ec01b003082c001c8685cc0078080099b003ec4801e080349d00424882303c42e802260833e6b00006c800642f8a0001208002cf030f3c803e0805e49000f80802e08001d302cfc4804e,
  0x38ef40142080091d03534080366ffc240050080356f00158c805859bc14020608002f90e63988156080735b00a094809408003010161ac806e08012af373ef882f862842800f28451f40012081ce97001810801224ce3c009a15e9e8001e0523d4003208052bb031ce88010080819d00373880420e139c002c081731b00151c802808032ad0136ec801408062fb009314800a0cecd0002a080c2890004ec801208462650000488164082313d0001708042180344023841d57c0140482a8c0004715314000c032acc003608001f74ca850808c08004bd0a1f4882f2411a14028808001251cce9c8002065c00003c08018e50010788070d1fdd800120b3acc003e0f6a2800040800095425a00805c5fc468008208000a3124314800208003e500e5c08070081a1f1000de080bc08015253037a880780ca2f8006c08500630000a081ea0a4b8c0054,
  0x19844401561af0a0040e0814dcd0000b4800ecf1a0800301fa3780030080183b001978807c2c22f0000e0870ecd000164801808015b52287e4803008001150111348022021d80005074b2e0002802d15000080805297003c8080e21bd0a4000201cd18001608006fd046df4802a08083e900ec88800e0feb4c002e03d5c0009e08002e30db7ac80480a90b4002408001a301a3748084080026900ce7480ee0800089074658801408010c900cb2080d008008f90027008020024a40004808034810115108690080371b011810800a325dc400060802d4d001d708018c057c0008a080368f0004748068ce7c040046b66b500006020274000e08013f30405b880d60800c9d30c4d480426f421800f00800ab501fd588006080264b03843c800e0800761004fd08072080575f0035cc8034080298f0010a480120faf80001a0848b71000094806c08007370059cc80d8,
  0xb9451c00263d17380046080f4af0005dc800e08026cb001ee0801002f940000e60f0340022080143b00c2a081460563d4003c08e272900001c800a467a78000e07d7ec0018083d3af000044806008043a901f94c805e30468000f0080b9d1009360800c080a469000b28802cccb750001602bf5c000802fc5c002a88a36002620e586c00b6080107b4bc77085b6214aac002612260800060760dc0024470f5c005e29b7e8009c08127b7000270801408008e13798b880102dd6380012078ad4000e395ed8017406cb0000180800b9318b5d08022080040f05c25c8006ce8c800006180fcc002401f6bc00080221bc000c23e9ac000a08000ad3e02b0804403a538006608c21c7000064805e08002950062a0801201d49c007e08135a90000c0800208000530b6c74830410f88401d4,
  0x8045af01290c80cc028674006c0802d6102e5cc81040800089080044903b70500760888e01000048816212360c0008080082900349480a025eaa4001e080025f15c9a8800e08054550003f4802408009c7079d2480a0022d1c002a08008e159a750806608005cb00d4ac82340212ac03ae08051cb000b4080323a33c40072074a08003603973c005aad1ff800220802c350020c48008088ff40030033b3c001608000a7026fe8800203debc0006080158f063008802a0ab52c0030080195b0324d4807208003014f2fd08058305ca0004a086604700002c81660285c001b0080092b053e2081a408081bb00ae4880080800d69003238806013da9800224e5ff4001408033cb01c5c480c609bf500018080020b13ee2080727d34ec001628e6f0003e1ff2c400420807dcb005cf0803608021f100167c8048be6f2400360e0cf802500800067029388811a,
  0x8001af01b3b4804408003d7017e0c802208162a30009f080080800c770ffaa0800408006790049688042080bc2300af8c8036081b22700013880727920cc000e07b5c801d201f14c032a15087002ae26e2dc02b008abb0b00002480020802e070013f080a00800ffd00117080080807f61000da080700b6b80003c0800cbb0020e88008087e18002404ae3000109ddd300042080122b0dd8748002080ce51004cd880160800175c0fcfc803c23fa9c007208000e373548080200800955038a40803c66d2f8001208016e5003604800413c404002008779ad0000a4801e181ca0004c301d5801520808425001bac80b40800e4b0049b482dc08003291c9ea4802a081167d00013080a80801ad50195a08058080e61d000630807808004c131c0808050080b28b000260802e08028ed026bd4801a7447d0001c32dee800b608018550009c480160800599c0b58080307948200002b21e1c0010,
  0xbcc55400a2099ed800400802cef004ab8801a0897d450000ac803a09a710003c0805189003858802003f6280090080396b001b6880dc08000e50471c080f2036c7c000a08038d7002c88809e96306400240803841029c7480d0cb475c03e6028c58003608a267700005c8036082965f000100802863d1100020080de0b004790803008000ef04cd508016080050301fdc480261310f800343f93f00078792fc000260806fd3000b44806403b8ec002a080078b04b618800c080011b08f640800c668b980036080041b08005cf003fb50050128fd4002e08084230060c0816e080074f00855c808c0800c8904b1f484800758fc002a049eb8028e04271c00ae0800f0d220280801e8f341c002408000df0503bc8034080286105a384800e0800c610066c8804c0801a7d0097e0800c619818002a080004908d90c802608024670116388010049fc800241b2ac00042,
  0x8028d5050a6880900801fb5000ae88094080018d02b98083546273d8000808003c7005398804807e7880006245f3c006408837dd000054801483ac0400280ee8240014080227f001544802a0801bd9199ab0805408002b34a8d38802402ff800030128c6000a00804a1d000ba0816a0802fa5018fc480ae039070006c080194901059880e40aaff000ae08017e90018bc803a05f7c00020080004f08002e3033101001c08016af0010388008080016f993e788076080038f00c12c8098080570b03190c800403978c00260214d8000a0d8bdc00480800c2f17340c805a163e9000120807cd5002d0c80ba673a8800680811a3d002f1882101b1048015c4fa4d0008e085c23100003c8294080042d005c1c800e08602cb0000d080181cafe000040802159051cd880d216ca1c01567b96a80068080051b00b528805208004cf25a6ac806810d38c004e08008e93181b88096,
  0x423cd800060801c3d020a848024dc377c0026080078b01ed288070080735700cb88802608002cf008f44803c3db46400c0080033b080045d00c58d00d0080038b0287ac804219a7c0003e08f298f000014809a08000350d1c7080ea080032938e4ac80c2080085f004b088354309bf000b80802cb3004c2080ae0808981003504806e13e7b801c008011a1000f78801e081a74001405c92c0046080015dd1e728802c10fa20000a0801af30116c4805608017f506f5e080280801aad16e6308050080010f0f0910809008000650ae2f08042562dcc00040800dfd01ac7c80240809929000d5c8008332c2400400968b1500002480300475a400902aff840036639600000c02f148003608cae40038cd139c028cb2119c01f21e4dd00048080082300b28080421606ec002008000e3024f2c807208012410ade18804608000352c556c80780800b65159f84802c0b1dcc001e,
  0x80051102904c801a081316f003ae88096080305b02164c804608013c302346080fe2437ac00e2081a22d0001e0828e2ee3cc00381c602400c64eb5a8005208121db00155483b45eaae400cc0801fff00dd9480380800e090528c4809a080259d08238080080a9c90003c0ae4e800480800acf002cc88010080006508000e93bb699001a08d635b00004480b2080015b3e9d90801217b77c0086080051b2ac58080580869c7700003080aa084815b00003480460332d0004408000715fa938800c2b0990001e080017f4cf73c80120800dd5026cf080160cb16c005692ccd8003cac02e0006a0802afb0051b482e43e6e4c01da08057610006d082bc08018e5002bc881220800c2505d844802408001510500e4805a043e280024080aa1700023080040805c05002628801a08bfe61000014802808000ad0277a4801e1c108800121f1ed400380800c770ad7c4801c27faa400841d4ccc00c6,
  0x802773015e5c80dc0ee86c02160802e0300493880ec250910005e0800b2dafbbc4803e080031d019918805807cab8001ab2b42400b403d24400de0815a9900023080a80e17a005380800869009db08042084d6fb00003c800e6702b0001008003590343508008163ea0004808004433c073080220a4a50b00000c80120801ad700451880240271e0001801b270001a0812f71000bd48016080025f141bd080300800b3f058230801408005931950b8801608002e3014244800ec55100004e02701c001208083ed000dc081ea080059f00b0f4811c08008db001f6480b40800e5d028a9c83ac08c9e8f00005481fa033b80005406b348001c08020b91612e0800c0806e450071888036080253d007164805a0824abb000d0880140804fa50004c080720314cc00160803b5f0007b080069025a400120805fc5000c00802a0805a9d001194801e0801e0b00b8b080080814ac1000220805a0a7b640010,
  0x800083080017f039205001e07ec7800f2080040f7b2fcc805e08235c70011b88054080051508007f7004441001254e99400f003c564000c08002ab01c1ac807808030550566ac806207f850004e7a3fe40004a91d6c007e8dd530007808042f1007f20800c08064f9001ba8801808140e90008b8801a08001f300a94c80a208151450001a0800a08000970868d48048257dcc001e0800e211eb4c08132307a6400540800049080019911f19d006cde01140006080023b9bb710800c0800fe9024e28800c0804d510095a080063c0f54009052c5e4019a0841db50001c080340e15580056260c140070080c905001f5c801e32427000300800b8905a690806e080006b08003e502c3e5003a08252f7000060811008008e90107c081ec050368019c04ac70001808007bbac0680801a5182ac00066c0d4000040803e1d000468800e7935bc00044fb864003c0459cc001a08002dd011038801e,
  0xcb55cf00000480a6080008908000b51b4d89003609b400d00000c80e404119c0378c6152401860800107080030103c8e903960801e2f00f24c803e0ed530003c0804045009c68803c0811d25001cc08036080649f0130f4801c128a240066080115f00cab08008d04fc00006d35b5400ba080cc61000d40801208004cfb5676c80060800ddb00fe5080160801a89000ec480660240a800260815b470002bc800a03f4f800269f5fbc00240811cc5000524801e20dda8004e08013f9001304800608028bb004cc08042028f94004c0eaa74000208058730098e0800c08012d1000f68805e18186c002004a434003a5fc358005a0804faf00fc3c80de031a8800aa080095f012bec80160804c21000b58801208007cf080ebc822407c1a400720809cfd000b9884da081b4ff000d2480960800959c02e1880462e09bc003c0808c0b001f14810e08018710074288068728c78001802e4d8000a,
  0x47e320000c083e67d000288803827f968006a0822025000144801e08068990017b880240800c91003480802c0a2801100000883e225d99403fe31ba78000a080008b019e9c802a08000290cb100804402e1f8001808002cf11d508806a08000170a17fc807a080011b0a418080d20801c1914db6c81000806ee300024c805408a144001a0382000022081ba39001e9c802608001df53269080040800425006a988030b201e8002408005cf537540808c30fe68005a0846a8f00025480060802e1f00113880ea0856e6f00002c806653da1800ac0832e3100009081ca08054d100489483d804d97400820801b7f01414881b890a2280010022128002608073c901368480108dec34006e08006230449b08004080062f3555d8800c0244500044080103f00eab880963d8fdc00040962dc001e08165c7000978802408141370005d0802c080010f00e878805a1f4cfc001e05b6e8002a,
  0x80ad810001bc80380803ab700139c801e3bea200016080010f0115ec801208003cb128a9080620248b4000a82a868009c1029c0000e71321c002808000e960e34c802c0d3534000c02f53401263aec58010008010690066d881520852d17000074839608006d3002f08802208043a9005ff481040801b4701c40c80d6080195b0eedd0808608154d300014c8132080434f000f2080180804e19000ad0801c0800bdd006108802a080dbcd000b34802604580800400c85f8003c08020fb0070e08054081ab090001f88126567e340002080fb7d001718802e0800313080035500837d00660dfec000747e1618030608194f500072481420800397029d18809227455c0016690a6802060800c5b5bebcc80ca50a55801a602a58c003018169400060723a0002a0800d8d0e1b2c80040c3024000608001cd2b46e8800e2ff444000a0578e800aa0800fb5003b3c806a,
  0x801163369e9c804608001eb008fb8801a0828a090002748072907420011821c5700108080135d0019e080020801e3d009274803008030df000f1c800c080fc59000994800a080002f080003d090f3100501413d0001e08400f700010c801c08341db00009c800808008410187cc8142080085913cb4881c4080a2130004a080642581f8024e097016700001c80a8086ef650001dc80580802849008c6480b40801f0f0024548018080614b018f84801408005d120837c802808009590083dc801a0395a8004608004a30125ac801e070e90000c08005a7025c68800c0802aeb000e4080c2080210d01039480e801c49401a601b860003413a8380032080425300218c802408f4d65000014807c0982ac100000c806e092284f00003880600801813013ad8809a080085302badc816e08000df080018518d3c9006c139bf0010a0805347000634810e08010bb00436080a8bb39700118a96ce001981c06b000080806d0d001ee080220801391000cfc8048,
  0x83775700004480100808f69008ff4803208024a1009fc88094040e30003c62668800ce082af1900075481000819bfb0003b480240800aab003b4c82de08001b7028268822c7d0be00020261c20001c54445800020807b1d0004f4802a8135f0002806bdc000360e0d0c00cc3ce3640080081a21900080c82620817497000258810209bc9b300000c8072081fc33000bd0801489d1d8006608180bb00010c8018086d28f00002c807e032db000061e20e4005208116fb000240800833c250008a1af53400e8022d9401ce080addb0004508030293d3000f208614c00c40801843021dec8074027c5c0018080440b010f1c807c1c323c0014214b2c008e2edcd000082b9e8000060b7824002a5a3b60001e3dde0c004646057801448500b000fe080e40b0001648084115c24004e0809ebd0040d08096,
  0x8969410000288078081088b00057880fc08050710161f0800a080017b00a8b480300800d1f001a7c8050dbc64401da08a4d802a6080c9df0046cc800a6da898007e08001f70081fc8090029ed4001e0802f81000750801e080109d0061a4803808184c900016480040800359006ef4806c1f845c00d208004d5010a408012081b54d000114815808021f50b1a24800c08052150033c4800a2b5240001208008210edb7c806c083439f0000b480a807359c000656fbc8002c025f1000340b146801587069b8016e07c18c00485efa2c001c080009707047c804813ded4004808000a701a574800e082789b0000f88036080130d0196dc801c61227c00d2361b9000f80802b5500ca60827c18c448004208002d700808480f00800e5d0076fc803a08023510006f0812e08b251d00006480d60804ed70003a8801e0808245000354800601fa40002ac2697c001e0802c81013cb0801a,
  0x8d769c005e02bd1000260815c1f0000ac8046032328007a01b344015a0800047080013d2ff0d101041431880054c10c60001808040f703e29081ec0834b710000c88516081f5e3000acc8070b38f740008080085f00267480100800c2565bf8c800e0808c3b0047c0805208004ff4b2bbc808a0807fb500187880061a33c4007e0801993006d80801e08031d500c35480301fd7b400144016fc0016080163300b01080067606ec00320804faf002c6080180816a890003b08022022c44002a0867b890000788002694964003c08155e3000afc8030080095900968c819008004cf32346c800e63cd40023a07e67405c408000611695a48012080012505b16080161b4cd400084f2f14002206aaa00006080554f005964802a080015d03b4c080300373e00024082c9b70004f880300801867062088807405d8300024066da8002808000470dc098809008035b70386288020,
  0x801a350074a880340b89b000360800959064194800e08043a90186e88048829b0800121daee4004e080013d08d298801e0800b99097fcc800a414588003ccedab0002605f284002408524510000f48042080009d19e718815c0b6fc001c237e91c039c0ba66400241215d400340814d37002db4803c09c054015e08016e1001720802a08009d9561b448096294f20004208002cf02170c800a0803805050298808408005f30d45808026080a4d500032c802e6dbbe800780803a030051a880241672e000322257040004422b140060081415b00012c802a08007450071a0801e080da710001ec845c08029e900680482d648048000800801ec5010d808006b3de6c00160808e01000348802627b114000409d704000608001397b7f38800e9806e40012167218006402ac60000c154608000208008f5016964809a084ef0b0000908002,
  0x811a91001b80804608000e58ddbb4800229ab90003a3380c4005c276454002e0803c01007038807e0800b470041f480300800851062c04804e08011390089d0801e080c76300029480185ac3e400c605e608006e080010706b5cc80e408003372ddfac837c0801fe705cd84806208037a3000488810208025f902b2d483180779fc00f008158b10027ec8004080566b002a8480140800a67001e748004044b8c000e08000b3080011520eab1001c08003d15387e8805a08001f72a3dd48020045d4c000a10bcf000302e5bd000320804541004de48004083621500081c80060804c99040a888072080048b004af480063ec6280086080175d01b4b480360c6b90004008170e10005708030080027700cd5080f20807b1900154c802a081cc801a408027e302cd50819601c0d400e406a41c00a2083838011a0a1334016a0956617000010823e0804bf1034fd48096084469b000498801808000b308000ef1546990050,
  0x8001a30191cc802a0800101080060d027b61003c0ea1b8004e08090310001cc80849410fc015a26a690027c2223780014080186700e3b0803005e390004228bf6400280800151012ef4805a3717a804fa10c604006a0800b9309c3c0805409baa8000c75f0000018080300d0152d08014080127d04692880061ad5e4002e15a2c0002a083cf670000fc808449b35400180800ce5007dc4800c0801e8902b944800e05f9800030255ce00006080d343000ae48048080143b00178480c00812c6b002bcc81b611d898002a0c6d9c00101686b4000c05e70400302aa62c007a1aa748000acfeb44008c08003ad08007cd00611d019c082def30000e481e208009f75218d081f02fa030003cad581800e4080018d04503080d8173640008008018eb01a8c0804807f1b0004e0d1fe40030194e0c003c06ad74001e,
  0x8062e900379c81060800bf50241f8817c4caf9001180dd9a0000c7bb1480024080116300e04080200e03800048080028708003a900673100120801b25026534800a08101a5000258803608033a30097ec80141b6074009a08020e70007b080540abee8003c0800dd3003e108062045cf4003a0808077000828801a0a84f40088089c6650000b4803e08361d9000068808202a504011a0802a1300a260806e08001f30177bc8832080020b062ee080b606653c0004080358100105c80060801247006c6080422bc794002a08178610003d88008088622d000118802a11473c0034082abe900032480144dc47c004e29d118004608008c317247c8038082247b00029c804c08b67400440800c838e5d9c802e06c30000541afe98002a2d88bc001a083c8950004108046080719500099c8018a2a6ec001a08019fd003ca0800a08000b33aaa0c80141037a400400cec1c0038,
  0x127a54004c08151130000b4800c0800139011154823a8800200012080004f08001010b598d0012080386f0031f8801403493000100641d0005402b42801b26f4c3c0012080e72f000820801c030df8007297ee7c021eaa5568001208004cf147b448006264488008408001e700e650805e0800fa14ef8ac801e08008590588d88018080754d01abc88020080099bbbfbe880b4080006508001510efec140520801e6d0225848012080963d002aa880800a543a7000008806408272750001b083fe03b2040030080763f0070b48040080416b00b934800208001995e0f70804c080f827001c9880020bc644001008095e900917480980808821010c848142031620001a0804b43021d348016080002f0800061153d81008a08004ff004314805602da400006b01ea4006608b9c09000058809c08006fb0028d080be52a64c00a237ff5000547e6a6800260d522401fc02457c015e0805a4d024c98817a,
  0x83576d000090831408004691ba5c8807871ce18002a,
]

theorem S0 : RSFrame.seg 52999687000000 52999687997500 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514104010101105415140101141104014554114145505151550145151545554555555554515555545504555545054514555551515555545114155505505545544505515155154155115555455454115545545504154151555515455554115455545155545544555514555555555555515555515555555554555555555515555555554555555554555555515555114555554555555554554555555555515554555555555515555555555555554515515555555555555554555555515555555555555115555555555555555555554555555555555555555555555555555555555555555555555555555555554555555515555555155555555555555515155555555555555555515555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999686991808 0x0 D0 7501 = true := by decide +kernel

theorem F : RSFrame.finOK 52999687000000 52999688000000 52999687997500 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514104010101105415140101141104014554114145505151550145151545554555555554515555545504555545054514555551515555545114155505505545544505515155154155115555455454115545545504154151555515455554115455545155545544555514555555555555515555515555555554555555555515555555554555555554555555515555114555554555555554554555555555515554555555555515555555555555554515515555555555555554555555515555555555555115555555555555555555554555555555555555555555555555555555555555555555555555555555554555555515555555155555555555555515155555555555555555515555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999687 * 1000000 ≤ n → n < 52999688 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999687000000 52999686991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999687 <= b) (hhi : b < 52999688) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999687 52999688 RSData.cov b hb hlo hhi
