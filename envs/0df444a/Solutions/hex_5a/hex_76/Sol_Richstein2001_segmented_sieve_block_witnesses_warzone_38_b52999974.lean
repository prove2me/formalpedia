-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999974
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:36.876487+00:00
-- url     : https://prove2.me/submissions/1e4cec03-fad1-4a6e-ab7d-4508e5a744f9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999974. Every even n in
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
  0x8001fd02eec084100223a000ae10000434238a4800475e49c000c323c4c001208000c5062b80801e0800c252aa1dc800808e3cd10000148028080062b30249c804e228798001448c620001804c370001c08000950d3ab8806e69661c007c43d93400ba0310b0003e0801f01003a9c80160800a21010f3880360803145000d448036030030004408006a300cc88801e7cf2a4000a0800b3f040a8881580294980324124ca0040c0801bef0031c880560c3e2400340801aa7010aac80122a4590004405b4680016028cbc00545f331c006c0759840074080087101b944800c05dcdc000c08cfcc003cb647b4001608117050002a080723ecf340078084ccc002404db74000e3016b8000a08002412c3f34801e08a8ce9000018800205ee34000a08000ad0396c0802c20a51800ee080019901392c958a,
  0x901d38003a01b7a400920bdc50001e074074002a096e6000160290dc00240800175168b64801a08019db0d0888803608003e5088ea4800a080068502b0c88068080360505b8c8804e175a0c004e0803c4300f9d081620ac66c001c0f155407aa080e161000ba080060800fef001adc80663e5008000c08015051bd59080020bd9c4008a87d528001208080e100116c804e0808e2500063880240803581004a30806a89f90400500803533019b2c801e08045c701efa0803c08013df015388800a14e3bc0036080b0e10006d8805019ae7800404678f80002080a9d90060f48028080187f002f94806e16311800cc080015bb34880807c0b5998002a080103d001c5c80021dcc30002e36671400728b46d0011a05906400e60806fbf0003d08042099d540028080017f013ca480121445b8006e080222501e10c837ec4d6600070,
  0x152d8000183bf570000a2d7dc400bc04c2ac0040081280b00399c80ec0802113002864806c0826ff90006ac800a080694f010080802a0804a39002094803c4352c4016a0549e0006647c434020208011153760b083fcc2ed8800e6059c8c00460800065080006b0483c1004808021590377d080087a69e0002208001330ea7ec803e90f8e0007e080a5a300125c8046532938002608061b50002d4801874657c009403b394003c080006b6d07f4800278c0b8001c080a4ed0052808078c2e4d0004a028cdc00120807c1901553880060801f5100b54c801ebaa7f0001008002650ae270802c0850abb00005880240803df3039af0804ccb5188032c1fcd6003ac0800dd3001728802a0beaac004e0800c77030a3880de808494017a08001bb297d3880140800f4d00a4c080120801b250022c48040081be150000fc803c080110b0d83b4800e08012710d73a88060,
  0x8002698745bc8012080470f00a690801c3febc800a47cb71000d0c14c1003980801b8306dba080be7ed59c00660251880002094ba4000408039b30074dc800208225b90002a88052080094d32f4fc8030080166f020db480c00cbcac00740f16c4005e1a26200138b94210004e080067981222c812c08005d104dfc480027f9a08002405de30001608825d30000848074080040f013d54803c084853b0001348048080045d0383248040081485b0026dc8026080018d109538804e8fb2a4003408041b7001bb480420800b1b0091808086080020b008a94807e4500b8009c08000fb636d408004080f47f00055880b60801f4b00184c8028080006d0800071c31f2d00aa08087c500039881d4080015101918082860850093000054835a12234000260800c77003b9c80184346fc003a4892d0002a09d1e2300000c80380806947000244803608006c5004d608004080021d024df8808481b1900008,
  0x8036af0010bc801a0800e5903d4188030080095f0d5f68804212c1ac002a08005650bb940801208014e3001d54800a08032d103d12880b4080fa0001408861290000f8807201cf4c00420808fe1000890832e2d4fbc00f86b33d400366777b8000623e22c001608001fd007920803c0417d8006c086970003c0803607001ab8806c088f80006e0a36cc0034080024b00864c80120883cc30000d8802c682dc000a0065280000608059f301398c802c086fa4022e6df9c000460800119016b84817608550e50000588046081f3cf0002dc816208041f30261488038080b2c700059880bab457bc01080401bc0358080009508000df0d5cb5000c080041b082d64802008005e705c764803c967edc0046057948003808006fd011648801801a8b8001c08120830035a0802a0803ba702fd24803608000bf46d820800e18f364001e08042610082d8815a080f7c00e0,
  0x8ca2dc004a526bc8000c09a2f87000010801ea71ab400e208117ef00159081e2085c68d000094867c08004ff009684806c840b34001808510410000cc80360f4140001e15ae24000e0f41680006467bf400460802273002a908006077184002408004c13f807c803208005cf1cc9d88052080549d00033c806c08005ad7ebdb480201080140010080022304a124800c04680c003008008a50046bc8002075bc0002a0511fc008a2fd8480004090a55100003080186c16e0002a080007f076c8c8044080061f0039a480ba4fc73000180800b0309bce0801e07735c006408a596d0000cc819e08286000205826a0001008005c9022b008018047490003c0814e75000ee88050084c9270000388010096438000c080035900dc808038038f50000a080406d0017dc801e080024b006b4080020913ac005e45480003844cd3280126,
  0xeb470001a080273703a9ac809a07a8380054080008908001cd2cd9c1002a17d0e4003608013d5002e80801e031c5c007237eae00336080062b00705c80926051d00018080016700c1608006080b7ef0065548018037bac001c0a0135300000c801e08dfadb00003080242ebfd8006608001eb15228c800c08014cb01cefc809c73dcac0036080025f0273608048b20fb000388bfa60008a0800347017974800c080160900e54c8036080076134c778801c08017952080b0847008139910007f0802408009ad1e63b880420816957001d24801c25df94010808f54403660968d000206b18f0004209610400349917c4000c063d8c00260805d6d005c00807ecb7eb400a2d68bc0000404aa78003008010f3004bd8801201bc9c00020645d0001e06b3a40042587e30000603c5ec00dc0813b25001c748056080806500320080b2,
  0x7ba88000408164c3000720803c0800eb91f5a98807e080026bbd3ffc810e08002a111937082ba080023b00877c802e080076d104e8080c00806713002d00802603d12400280801051001044806808039eb002444805208004a90153f080e6ab4574000408000fb15a6a4802a08007e100c0a88002090970900003480e2057f00000e02631400647d259c030217ab6800240800b6502b0f080220802867010ca480800820ee7000244803601e9e002f490369801f24aa79400ae1959f80016096d3b300000c805a394728003608000df1b645c800c080025f0d193480841cecfc000c080043f1eebec801a08013c314adc080180804d510015108040081516d000210803608001c900aca4804207632000241d90280038080032900a4d8803408004cf003180802a7ef4ec00900800b890033fc802a080018d080079f00e179005408219fb000570800e08031730498748258081297f000694805e080015105f478809c,
  0x2bd5c0001608000c71148c480f20800d010124f08024084cecb00035880360956e40010080161525a1e4813806db3c00c211a338000a0801b4f00404480804bca9c004c0801997003c84800213fb28001208004ff016edc806a08000c72e6d40806812dff000e8080986f0005a08014020ff8002a15c71c005a081d0f30001d0802803ed6000d80800da3004b30834408032ed0008d881a20805227024a5c811004297c02340216d40088084a6bf0002c480323990f80054080002f04d00080346a5c4800020800d1f00cc14803a0806ebf016260805008000430800059389781001c080024157b358804a3bfa64012408003a90af6ec804e75b790002608b664000a07f5300044048de801e40801b0503d3e080da477e6c01b0080047f030bcc80e44777b4000a080042d01b21080180811e150003008012182904000808016190521d48034080026900bc04803e,
  0x83b46d0000548048080051500acbc8012066438006622c8240008530c8400400803fdd014694800208071150003b8804c0816a6b0001e0803c6de9a8002a1c889400e60802cb70039e880fa0898c7d0000fc803c08037a30031bc80bc08039cd0143fc82560805c09000af8803845a1f801c60a8894003c027cb4031255d2e000622b6fdc003a0819819000ca8815e080052f0155548036056b40002431779800040801aad001470807e0802a890020948048041cc400140801a3f0012bc801e08064f700bf00809c0371c800101f573800a8080010f080029503e839000808008ef006478803c081187f000230805a082033b0000dc80700801b410bc4fc8026dd8510000aae60b4005c7f1dbc000610e5a8001639b0ac0032080024b0174f886f40805fe70072608020d259e000580802543011c108012080b5ed00303c80420800f470042d880420801543000b048062,
  0x914340014080546d0048a4801e080280d0253d8801607c35c00fe02ca7001a408497ad000038838a0a98ac01506911bc000a080060d003fc080500805b490029e0800a0800653004d94807208000c50800713012d39003006742800320801c190088648042080052f00472080420813301001f0c801c09f774002a08010f13ad9d0810e22efcc001e08b8531000018801408002c5023e90806a058ee4001e57abc00020080042728c90080280800b931999b0800c080033b005b3880300802f51008b98802aa36ecc0036080164f02ffb88018aaac78006c0800185086d30802633fb8400d80800bc333a804800408015c102211c80540657cc000c0319bc006008039bb01d6648036080147520bf80828a01cf9c0204080008b249f14830603a388022e0807f870143b4803a080008b08000a7514de9004e0845a8500050480200801b73059ccc80960837c6300028080120dfd6c00104c401c0018,
  0x800985017418803c0800373006690803008000591337108018080023900f900801209f8ea500000c805c80c07400960800c31154fd8805e04c2cc01ee08023f3006820807e02618c056a023e7000100831a750000f080c8025ee0005223aaec00381e149c004208001cf0099c8801c080134f1b4fb0806c030b88002c05cde0008a08011ab001454801cad2e2400480800f7f01ce3c8006045e28000c080425b0010e0801897af70005a0801d09002f0480b408020290504fc808608060530062c88018080144515c3f88012089ef4001c0803a1300042c803c0800337ac0be482b2427fe002f404d9e800620817bbd001c4c8030080061f0421e480340a4dee900000c80241000017080003bd8d495407e09df3800261e34f400100506c400200800b57018c0480640ba0cc0180042b34000e0800fbb001358807e0290bc014a1610d8004c080006d08000c10728d1002a,
  0x8023c5002b148068085b61b0000f48052051ea0002c080052f029f0880600f5ed8001608002e701c6a480c626ba1002d20915eeb00004480420841a61000238804009b72f1000018803001ace800260802831000cac80de46e4c0016007980001823202b4005e0351c0002487a69800e00801c3307f888809c0825dbd00010080f474158800081d94f80022081aec10000cc801e08001195d3678801a0800251026b2480640804b0d01287c803c08380ad00030c802a79cec0008c1ab9a8001e03a384004e0dd950004608098810040ec802608010870050f880be08030590014348398ae448c042416abec002c0801ec70471ec804e08012230011308048080013900ea80807e08010030022e480880aa203b00000c8018080228701c89c802015b4f4004e08161a5002128801803af78007e0d7e6400060b2670006c02bcb800100815aa50001088018,
  0xddbf806740801feb000940800602695c00a0080020bd03df4801e087738000c0810445001fe08008082f1550003b080241fc898002202d51c001a854470004293e4dc0084080b1730004f48030080092500a514801628dec8005c6d2980007c3f4458001808036cd00d3f880060223140020a4f7f400169fb22000d808008bf75c990802008000fb0c1bb08052080585b007ac4800603e7c000020800a7b010dec805810d3dc000e977630004e0805d17000e9c80fc0801da700979c80160800f5b0f6930803c080002b14a4f880780807d1b000a98810e080128f01efcc836e080132d003670806629d1f4005808b03b9000024804e72b4d80014080083f5130b0826408000c1057c28814808186b3001ba8809e0800d8d14b654806ab6da08002c080e76b000650800a07848c006e08009050025a0802a08214b5000604802808003cb0800869004705002a1d7558002a,
  0x6e35800260808a2300042480180840d6b00041c8006080022d08004c10069a1403008046d3002380800c08044ad0022d88028234948000e0802a9702729c80360804f87001bb0800c0800c8900f758801e01c0840058081578700093c803c0ce13c007408006a3029abc80761ec54000800803bb9006f40849201d20402fa791068003a08b47e700003c80780801163081eac80020aebc00060080012505ef0080360817a130003c4800c0800d1f0152548030080b7a9006c44801008005b305cc0480cc09e768b00000c80120801ec1006cc0803604c8e4000e079cd800660802813074644806c026e3c002e08000e337d628805a028c2c000e1a271800102443c80012080b7c1002424808c0800a2116260480280f9f8400420810ca900022880064ae4f4002405d1ec00120804eb5002f40803cdb32e8001808005090304688062080007108001150273450052055950003e0801b3700443c8286,
  0x80aa5d00158880120803e05012b24802213abe0001a990dcc003448aa6400303eeaf4013e084c23b000288800208002d707a6fc886808001c9b77c14801a0808131000a60804808055270036b080540c227800180c61a80004080151700111080120833c400020a7ed80052080e25b00234c80144fcec4002e08000711c3fe08020080d8550002e0802a02878c0024ca8884001c468c24000e0800dcd003ef080120a7e54000c081476500171480c067001c000a05f8e0000e080357b00081480a2131b40000ac7c824000e07aff0004e0800a392c659484ba08000e52f700084bca66ed8002408001510ba5408008080059f004bd08016480d8c00143f6de4001609a4d00012080460900f834801e0ba6300014d0a408002808000ef041a78802a05e9140032182f20001c2671680050184c280070,
  0x8020ab00151c802208009ad0039008020063ec0016808005d19ae43081ba0800c7701023c81c408005fb075ab4801c07ca9401043e0e0c000609f098039c080aa4d0020f08042052c6c00104fce240090080179b0b577c800e080091d046ab0803402218800540e4780006e931244000602ca58012a0251c4001204aa6000660802cef04eabc801e048c7800120800ed1003174803e0800ab525b668809408004a945bcd0805a06cd2c000c0ce88c001a66025000661dba8c00e401d38c04d8130c44002c1f34ec00160807a59002628824208039af02b0f4803c080007f767624801c2de66400c008000a701fcec8012b19db0002c0800f593a27288004080486b00ab308032080560f024d7c806010bf8c00100807baf0148d4801e08089c30087f0805c62e11800520800ffd004d7c808a08389ef000060803e080451104825c804e,
  0x3901ec01168978980334086e45f000090801a080cd3d000b74805408bdbd10000a48010080041b02553c8036530e3800140800de70018a0800a0800a93001e2480800802fd10024a480760800f0d004320830c0235f800020800139010144801808042050023fc8076080664700292880d20800e5d008364804208001bb088b0080f09051600014246ab8001801d0c800422aa87c00100800737158cac8014b8e6dc02da04384801d408009a9159720804292378400560820ce1000f1080100828a1d000a50800808026ad0005c0801e080b4130004b48042080955d000880803c0a63580274080013d012d20824008000a709daa080020866ee9000104800c2e5d7c003008000f101c4e480cc0817b990001dc80106fc174001208000c1015d08806e0805585003284802a0240b800940817131000270801408004cd004c88801e080a70f0001b480044d148c000217ff8000065c33fc0018,
  0x80006d1c52348024059b14003608000fb0c1fe080247421880072c759e40078080033d0f3b1c801408037490045bc802e0800277285f00805a08030b903bd6c80e4043dac02042e6af40080080359b0004ac806c1451cc00a2080221b004b20800a08000ef0131f480200800dcd008abc802e6720f0002627b5c400ac0801d63016ddc80d208010f1025f0880200801d230de638801e0d96f40178025014032c03d414000a0809a1b000690800e04b8b4001c23820c00120800c11010ba8808c0800493161c0080c6254dd4000a05b7a0009808003d7444850802808011d13c8160800e08020c300f664804c02a42c003e0a0c90001c0801d7b001f6880aa080279d020a1c8378065894006408082bd004c5c800606d4a00030080002b0800167341a01001e45015c00120acda00170080007fb3c74080540800095033488802a3e29f400580815349001dac8048,
  0x2e438008e0800a8b016bfc80bc085fd9100029c83a21b91a0000684bf8c0270113d8c00480808a3500bc5c805e07b0d80060080017bb49c18800e0800f5b02c584802e2f49f00078080007102b980c0026d3cac000c5cf5c40058080042556a174800808015d701ccdc800a080438b000c308044081f943000458801608091bd00201c806808024cd04d2e480dc08035bd06ca14807e1d15280090080972b002088802cce9f60004c080eaeb003dc8823005f19800220800b5d0084fc8018afc764002001b7e400408e827c01588c27e40238080521b006dec815c0801d9502963480061015b0003808b20b70000a0802a0802add0671e48030a32244007808128d500391c80a81c82a400281532ac00180f4bfc0062084fc01000208801204d254000406f45c0044b0c00c0228023d94006c04bf14005403e7d40028,
  0x7255a40008085dfad0000dc80703b567400562ef49800ae03e96c00120808cad006748803a081a029000174802a79b7b0007802850000a2044664001a037c18006008332210001a8802e2a132c003677ac000006080189d000c6c8008080109102b30c802a0811173001310803a080451301d16c821c080083f04ad5486ba0fc3f00012239bbc000e0827101000df0805208006f11d4684800e7b9fb00066078b540046045948002a0801bbf0036b4806606fe88002633112c005a08348970000e88010080043f0800851004399007417fa1000062c944400120803145007c4080700619e00020179560003008000ef018ec08012079664001e0950fbb000020802a8f3edc000401a04c00080800071080018d14389d0058097cd400440c20c7d000004807e5df44000780805eaf01bc5080100be5f000780806d2b0003c08044,
  0x4a4280016080283d044e44805408021e5001314800870456400660800a8101815880e409fcb001ae827f4c000c167c4c000e01d18000182142700012809b84005416b52c007208009f50072208124023118006c020e80044c081a0cb000448800c02b430000a0804fb70058d4806eb4bae00048641d70001008018b90009308054034c98002008048e5022ec8809605e77400a603b5b0002a080239500f1ec8078080de9d0003548024080bb3d000444802a0800a670b82908036080291100e694805635603800545f7c70017808000f12727c0802c08006a103d35880ea0ac8ec00421e44b0005808000bf08003fd0527a1002403c4f8003808124cf0038c8808a08dc040576080416b003598806408001a3a433a08020081ba250001a0804c0800c6d0535f8803275235400d2085280000a08ab3c700006c800c0801edd000b7c80c0,
  0x801231350440801008024bb0010e0801844da500096080025f045f6c81021e4bc004863a2f3c001408023ad001694802a0f2728002a54f9a400182f35840036088e7b300003880425ed20c001e08001250132f88016080001d080002526e2250014081dabb000ab4800408011d1029ebc80560803631006e00818420386800c802d7280052080016700c60c802013387c0012080008b05eba080941489c80038080283102fb7881f208015430054dc8058080030500aadc80020928e450000108006081d41700065c8040080004f080014b0c72b5000867b8e400820801ae30017708018241e6000240802275006108805a08038ff0026ac80e007d34400460822009000be880680c9218007e0817c5d001174807201e458002e03adc400e00808ce3000e84800408004d516d4e48042080440b0015c08302049484022c3dad3c010879fb24000c080009d087ce4801209f5ea700001880c8,
  0x89e7c4002a0800f431bb628800801a408001cb8902000aa08004690e31d480cc0803f650007f481e002124400040802bcd015594805608003b902c50080100493e000321ca0840022080276d01384880301075f801529421cc0046080410b0273a880200a1202700000880460801e0b01c3bc800c080013300eb448018081997b00017480180a0854007e0805dd7003d38830c08001916c195080ba0f807c001a036538005e08008cb05069480500ab364003cce5d8c000408dc5a3000024805c09a844001c0803a150028d480c81f76d401540802dc500068481768c6a0800e40801709003a708070a2c87000265d929c005416cedc00960800bcb0015d0801217fe7c00160871f59000060804a4588e4002e0803899005c708068080591b003760800618d46c013e3571d800d0080055d111318811a08003ad01a58c8060080a8a90066248182,
  0x82e01500011480140a0c3c000a4c5ed0003e081d9dd0004ac8094080d71500051c8314080049d0072c482380800b6f005ea4c0cebaf14800880803e0903ed78803c08001e76333f0801803fcc0002408001f7235848804808d96f100001880560800a1faa9b4c80184c504c003a080031d0341e880360c1794000e4902d0004858b880002a01ce64003c08054df0005ec801012dc8c022a08131530037c080600801d4b145a80804c2e0b1800600cf55800146000002a78906c05a08018df016e0480360800df300592086460805c2902cb8c805a0800029100009d0baea1001485adb8000c04fde000340800abd001fc880300800eed45b3b880566011540082c5551800381f3c580018054598002202c2ec00325670e0000a0412a4002408000c537962c8042084b81700024080a4081e7070000b881ec0801ca300136080161634dc0024036c9c0018,
  0x1cdb00006080023b00971c801003171c001a08a989b00005080ac08160c900037880601497a80072080cf5f003744801e081619b001f98801e082986100015c804e08001333adb80806608024b50008f480240f2a240006b558a000260c42f4002a080132700f34080760f6774003e080b72900201880600802b8d000de88040080151703679881a0080b8130007a882880800ed505b55882327c4034006e0800a6317c578807c02f73000320800dfd1e57048054048a64004805fd5c005208000ad097b90803e08010c101297c8226065e9800180803fdd00085880860804dc900d12c8006098fc0001608008212fff948012080835d000930800c080060d01bfa8804408020ed12a0d0804203538c0006080001f080010d07ae41003008095050030e08072080277300092c80162d957000c819534000d8080033708c9b0802210a8d4001a080025f4be67880280802be70452b880d208000df028f14800c,
  0x1563580004049ad000480800517016620803008000535a540080841c2618003c08007d36b238080320800ceb4e9ea480b40cfa6c00cc0bc26f900000480d8293eac0300080385700452c83120e80780004080001d080002b09a2c1003c16a8380014cc436000220801505014e448024a65954002a080083fc34ec0801408009f5a37f7880222380a400e61a492801f286ecc4008e0800469005c28801ecb816400060800bc31d8bc0803e0813987000c74801c0800cbb02207480683dc70c005e08002091abe00800608beacb00006c80444b8954003448be14010811fa5400560ab598015c1f1950001608001df05c2d480360802719000fd8800c0812acd0001e08026083823d00019c801e080788b00026880ac08000ef0800125011d01000201c414000a080013d6db378804208ae319000024824e0529e8023402dc20021004aec0014e082242d0004a480da,
  0x80ac450053e480541aa5d400c005b6fc03ca080062f0a035080360835a9700057c802cd9f474000a080691700b3b880066bdb1c007a080011901533880040800095035eb080ea08016d9006a8c805608b3afd000070803a0ce3ac0044081f0370003d481fc2c22e4013204cff80072080040797c3ec8018083073d0000fc800c0801d5d0078e4807e080b1bf0004b0802a5e7cc400140800b57002dc4800a028860000c0802b7b04c788802c0b0e30001e50c6e40034085f3090002948062437578001e0811d35000214800c0801b7f00e164801e080020b01772880a0047388005a487e0c024e0369e8048a0800a610100ec800256b33000180808cf3006b6080160804d8302a4a4800808003cb0045ac807208002a12c40408034080e879003588800e080049d5ceeac80820f52c8000e3050a4017a080358100dd68800408024f5030ea0800608004b1d3c8cc800c080280d0145748002,
  0x67f6c000a0492c00002080632f00df34807001d0940020025064012a080011b0919988012033fcc013e0801ad700b6e8814408002ab00f360824e02bf64009614159800e402599001b671abd4000a080214f004d7080060800d2b42b46c807e080374f0520f8802a287bec003008007c900855c8012080144d0070b0803608c0c4001a092a4bf00001080640800c61015b28801a13ae7c008a27c500004808003135e1b3080a8081276300022082b00800f5b001a4080180d3290003808003a1023e60801808042d301fb70802816a8e00078080009d08002090280b10090080021d00c570800c0b4ac8015c3fb6400024436f680176555f94006a0860d7b000198828a08009490c4d448088cb5b9c0020085aabd00004c80120800907001e50801c0801a05000eb8800e08501050001fc80340aa223300000c8042080036d04245080860819fab000464804008757bb0000fc808c,
  0x5de858000a1e3b9400ea07dca0001208023c9125dcc802a0800a310c92b8807e049374000c0801ac90015cc800c083a387000114800c136f5c006007191c00300358740024176c9400303a1f1c002467b084006e5b9508001e080b4e300103480364c74b000301525700040282450004e080eb3f0002dc82a801b0c4004e08003fd00764880a808016cf03500881b0081def100093884bc082fc95000680801008047bf03e820801e055efc00360815b690000a8800c11fd600086076b7c0016080023b1243c8803c08001cd2cfb50801e08000df7f29fc80361040880054329220001a174bbc001e08027b3002b908046081bc61000084800e080cd63004928808808aac800060a5924004e33e670005461d718000605778c005a086f58008c2e7b30000c0f539800dc08001011141808116,
  0x822625001428801e08005b3090024808008024c503e21c800413760400aa2259d0001608073c1014fac8102162d20017460e058006201a41c00100357e40072180870020408030a90019688450080030500e118807e0417b4008c33a7540036080118100302880060801999002aac80420811087000188806007a198000c0bf2a0002e052fec001a6a931000360803071002c44802a10a9f00004080326b07d6288012080b69f0004a4802428b6240036506790001404e448001e080503f00bb7c802a080007f080061f023e49005401c130008820c040000e179c2c00060803f41001d988028087ec59000108807208168d1000fe4800e08a8743000088822e03de14053458054400ba298370005e18390c004e080004708001af04ef49003c0800b2d03354080080809a550006b08028075960005c42aa6800160309cc001a,
  0x866ba401580800371009a84810c08010691773b48258080020983c364819a43ef50003a0802f4500369c8026020050002823c2e0001427f1d8001602dbf40048089309b0000fc80600804d6501a97c8056080098903c670801010a4f0006e080472f003b9c80544a18cc012c0800eb70020a480422223b001b60843cf700004480160800fb3034b48806608005d100dfa480500800683106c0c817a143228010c737280021c4eca38002a01a3c400260801e17004a68806a4b64a401700801433003914803a08073930025808044080bae3007fb8802808077cf000228806e0911cad00001c8046083940003c080040f0234788036080276b0620f4803808091130077e480161827c0014c0bcdc8011403bc000024080f367000298800408000e301d9d080740f70480060147f08008208002cf01e564805008442670001f48028c5e4dc006e0800b9306c7288028,
  0xc552400102b2174000e08013ed0012408058042270028a0802f27022f4c80ee080075746da60804808004b10e99d0800208021e900091c8046034e0000200800ed56b61408006142774000c087eb400460876f0002009ce45b000010801c08025ab000b8880600802f7d012d08802c08248e1000080811e2f75f4016e16f5480012074ebc021c59ff94012c08003df01a3f4804408000e585c064802a080582b0135f8801e3fe7dc0066080011b08001510168b1002208002f9015c9c80c8080538f0002ec801e0497c0003408003770065b883c808047cb000bd8800c0815d45000230805a603ac400360203b00022080050300467480560f54e000281faa300008081242d001840800a05d744000201fd18002408003b301a720803c080035f0139e8801808003df1eb218803a0800097214f5c809e080ffc700449880461aca84001e2c7cc000500801915006d608082,
  0x28544008858f23c001803b43c007e4af71800482e7da80048542808002c08005e7004760800a080e98f00084c80020800e2f257948800c4cfd30003a0800f7f112164829408006470c22a4817c08002ef00ac9483fc080ce7d00076c803601c888001c080247f003f0080060802e03008a9c80062917f800780933741000018800608008db13a4fc80660800b03029e208050089bb4b000080817470508800040d65f000aa89efac00842c142403a6196038005408001c1a88340803608003fb00a0bc800c0804eb50008c48068694b3400340800e71000fb4800c0803f0d027474803e100012501baf0801e0556e400220800b5d1bfc908032196544005488505c004603a1580030459a980080080a289000698842a0803b9b00078c801a08052090027b0801e08010a52fd974810c08018670061d481220800d8b4957488010041bf8008c0804a570010a08012,
  0x800b2300515480089782ec005a080481d036a3080be08112cf000204801e0800e3b0070c8800c47112000180a4a3000380800acf06158080540800755001e68801801a0380034080b2ff0021c0804408120e900482880a009a94ef000018800e78113c00a20801d1b0d0d0881a208002c50cc1ec801a0828e19000620811808000b34a0c70829005c4d00046084088b00018c806e01bdd8003a0a177a100000c8048080775d0179ac8006699498000c027540003208005bf003db480a0080020b006e1c81105c81e40294028f340046036bb8000608001b1023e74801814025c000e080020b03ab50806601e0dc0096080b4c7000578817259c61c0030065724006808012530035cc80880814d5500024c80de0b5518014008005510a836880821c3e3c002a8da5c000e436af38008024a418009666195400540801a4d0276ac8046080119b1cdd488002,
  0x800067049500805c08003a900d2988024c3820000120835ee700011c80060800c771a42f080040801df5085578802c08056ad005b308028bc99a0014c080011504c68880780803379001e0880240807a5900721080b826376003202ac26002580af3f0018608000a306d10c804c080014b030ffc80542fc9dc001a08086a5007c10801208204fb0003a4800c08012cd028474800a04dee00026080f4bd0003448088080098900261c8078080009501d0f480180801c990311ac804804331400326059500058080074f4e000080720e771400a8d44144002a4f3368003025db68000c08003a97791008026080003d2c8f6c802a08012d1012460803a08002b3b9c1848036080161b143580807808002bd0f5f7080180644a000960251dc0006080118d03ffd8844c08269b10000d080244f8b98002208239a500015c801a080405d003070801c081dd770003d8828e0800035059d248026080541903679080be,
  0x1d51e4002802a8c4005a8ec4b800140800aa901f4c08024168c5802a00813139002618851c080003b08000d3aba18100820c2d6c00f808004cf6533ec800a080017f08001e70d87390024139950004e08011d708c7548038080249b008404800c080087101246c806408000970738fc804420643400640a362c00420800955003f30800633840c003208004430c5800800408000c57bd5788060080eae5000f78802009ffb800640d0b30002a08014cb0082d4808091ea6c001c08278bf000294806e0b3ee801300807d53010728811c0802b270170b0805e082676700039c801408002e700b4ac80b2052d2801f8080079f007cf8847a0800a1f003624806e0238e8003ab13a2c00180a7a840006052f3800200800d2b02b4088066a7da84001e0812b57000470801e8127f4004c0271a4001831f80c00024a786800546a9b8000100544e00030,
  0x49830001408000c704379880100800c77007ff8800c0424b000080800f672f35a0800408123e900010880ba14c1fc008408003b9004b84838a3846d8006e0215a4000401afc4002a0800fa3008af0808c02fed800280800137047e0880188d1998000e73eebc00486460e400461b4140000e31edac006008002831fa0e4800402e9ec005005e1ec00ba0cea5800c6080070902450c811405a484001e081ae510003888052080006b4690ec8002023b1001a205049c006c081c8710004a4800e08010c10064188006611d1c032e023fd000e653900c00a2261e800088928dd000180f2dc00092470be40118082db1b00030c806c37e69c000c13860c001208003a92887f8803ebe95c40052091a97f00001880bc110440007608016eb01a6ac800e080061733e5b880340818d310000908032,
  0x8000b30800295056c29001802bcf800482da2a8011008422f9000248807807943800de081719d0001e4800a08003770726d8801e080049d080069d004dc50074080090764bf04807c0acd94002c3551a4007808006ad03202480ae13abe800e80800b03018738809208039ef0004c480161f55e800780803341001368805086f8e802740800d1f10de20806808010c9006f708030033350006a08006d300483c83f60800167080041900acb1015015c2d0000e08012fd03afdc801008020ed00078c804208003131989f0803808095270028a08054a56028002e080fd51001554804a5093c800d80801df901e2f88054061cd0002e08004091cffd48018026c4c001e08052c70008588006080038f080051b00567d0026161bf000480808d2300adc080280813e31000690803090dbf0013a0814545001114803004da1c030a023718030e08000a70d0c64c01201a828002e102f54001808229c0006,
  0x80062f02ab8c808208005cb0032e88014087e4a900004080c408004070ac87880cc0807121015660808028562000820800989001a648024080c11900017480f2080248500811080767ff14c0020080015d2ab174808406211401b40800065080030504362d0060c9b7cc027008478cf00006c8192036c90005003be70001e08006d33efc74801604fba80002080023309688c80180801619002ad480780c04399000004804c100002b080007f1c9495004adcf65800b8080005306283880980a0e0800b808003d101f968803c08054b3002e5080320804d830096d4823e0366300020080808d001c908024080003b080010f31db4900d20802f4d000e24809a03891000061f3efc025a080049d02fc90806c08003fb017098807c119460001a08012b5000eec806408664ab00003c82f608d58b1000038810608ddec0008685bec00364fff7000100335700006080139f003744801253a420005a08005650075b4802a,
  0x39534001e1db3e000360800eb7001c4480260804c61000c08801c319530002a080ec29002c4c803c0800be10116ac800ca62594009637cf20002408052ff00922880540807a15000750804e0801c8d0714e4800c080011b18828c801e08a78000260b14f4003c0b0be4003608121d5000a30805a0802c2f006dac80243ab95c0022157dd000380800067060d6080a2047b0c00120f6b080052080033d09b2ec809608010a322f758802408001f701a82080d21e503400960801a2d0bd3f0800602a6240042080028771124080a40a1678010005b33801a6042f14006409318f300000c81340813679002b0c814a02262804080800dd502d2c8800a0800595118554801201fc2000120800b23001fd4804a0877005000098802440972000d603ea9c00124481d0006c0853db9000228806e0809025000b0c802e020f40005609a510b0000148054,
  0x8007bbcc45f0801a080983b0006f48054043c64003a0800053080018d29eb0100440801da5001dd880125793f400b40802719074d1c805e424770002a080004f080012557aca5007454afc4000a0802e250122a0802aaa2ee4003e080d3a50004708024429398001e08007275479b48016080356f008e20802608063b3003f5c801c08b0ef3000024800e10a44000661386bc03e208001c10455708218080069d007400814405781801c8024a48014a033ac40006084a5370001b8803c031d300016b0e9d4006002dedc006002e5e4001a081400b00131080220982a400180283740018199e6c00121bd3980036080032b0a8f9c80360800f530355b080420806a690005048038450524000aa11be8002c0800c31005d50802205bc74004a080648d000268820a234464002208001e7080055d0108c1046a0800a7f174b54800402dd74000801bae4001c,
  0x5c4048004208353dd00048c8002199e2000180801af3000bf0809a0800095033b7c803e03a48000b209042e10000248032081949f000358803652ff9c00460a86c000503e3420005a0800c5f0633dc80120876a05000028810c082d4390001b0801e7423bc000ed95668004608000c7015e1c808a05b51800bc0db1c0003639eaec01c203239002940808f9900479883d2080028380b9fc800addb710003c080011506da88800c0800679080083f003061001251b81400f20809bb7002f38802e0806f0d001a9480ae0800df30059a0800608000590d4cac8002156c10001c185c5800500cd538002a0351c400120801c27170b40801808086090001d080461d09c4002a080121f0088b0805679adec001c20148c028a080150b0029d8816c0800ed5299220832c081c26d0002788010080010700fac8801408057c5002440803a080148d00c7d480420bf9b8003c,
  0x802f75043e24804e080018538700080140800de50043d8801c080125f0187e0802a02588400ec278cb4003474cfac00800bd2c4d000004802a0802149040ad8801e08161407920b7248019e0805a1301ac24800a0802e85009b888030660af80008080051bd4e3288034080a72d0002d0801e7a1cb4002020df5c004e080084100c788801c032ca000020808ee70074cc800c08004b108004cf00e03d0010080107b005004801e5cce380036081f8c700042c800c82917c003001a724004e17d4c8004808050930207a8802008002a5049e8880361e93a4002e9e571000180800061a8e9a0806e081be2d0002548054024d94000c080833f0020848022081c41d0000c0805008091c9001120813c08e2ba7000018827608018850022a4859c8fbeac002809540c000c08000df046ac4801408044830110d4801217d3b0000c09df11f000008800c0633e00012080139d068bc4800a,
  0x80078d01d7c88028080014b013458802401fe00005409fca8009608027b300c1448026665b6002b205dac4025839f53c033a08081c700fb8880c8032ee8000c08050b7003f70802a08001a301181c803408006b9011c9480560809f7700a348812608014e7004e948060188cec00160800d130254d080084583000016029a8400120ace90003008068b1001410803c7290d800180804c790043388008cbd4780046082baf5000b0480140827947000244800a170430001e08007730959ac800e08446b300003880600256e80012cb4f5c002e0808b91000eb8808a0800b11021fcc819208000352d330084e8d99bd0034c0800e1d1a0448800e14ddc4001e08010390082c08060024f800022080006b710d84801808010c1066e94808c30accc000a080013708001a5043f210008080f5d10023f0803411dc780024081f4ef0013e0800eac348c0010632afc0024,
  0x800623063b28825a8974c4035a080021d00f7d080049637f80042080854b00d14c800884e53400641906ec002409ed24001e08018c7001128800808006cd6bbce8803cbd73c0004c08020ab0862c880901ee988003e1830c402880b7e24001202fcd800281404d800ae03ab5400500808db50003c480220816baf000378805c29711000287317c0001808082cf000e70803008084a90053d08024b9cb08002a080cd630025bc801e080c1e7000168800803fe180010080031d00568880ae57bb5c014c7feb6c02f802789400f086973c00de080085f0499c8807a2266fc012a09456000bc4dab98002a124aec0012053cf000b4080139308720880465f0c9400e00266fc00240b4a640016088f380026080046901741c801c3910a4002a0800aed007e90802608000a7075f148006,
  0x594a8007eb43f3c00560800167018200800a05d30c0006080316102d960802ac732cc004202827800060800a310dece4804e08016130017a08042080297500696c8126089b1cb00009081929e65bc00380800cbb003994801c1000035414a8c80b406e22c00aa085ef430002788354177320000a08197c90001a4800e6648d00006b14d240058067c4400421ddcf0007808011ef002a008030080051725f0e080b6081916b00018480a0069f24000808002e386b22c804e08000430b34e880f404bc600026882e5c003c1a89e400460350d00014022918003a08496670001a480200c46f21000004840808098dd006d7c8018080074b00895c80180206a4000a08004490045f080022ac23c00300800c4102f524802a0819865000418803a0807f5b00057c80a80800a639364448012320bb0003c080da29001b18800c0800e2702c880803608000ef08db7c807e,
  0x8025e1003aac800c0801e0b002bdc800615c1480046080e7e90065ac801403ce14002e36f1f80042031074000203d0f0003c08005d15e0e588088100004f603c4880563afe140028416bd400fe094a30000c03612800220d10340008080098900406c804218dd800016167fc4001e0801fe1000f78814a080003508000b3086395005a05b1d000c008003fb0038d080380806dcf004ca080424544d4001011ae7c00140871540066070e08004802144803660277dc00b40b857c0162b740c0004008000b50366c08032080b2c700014c806a08fb68006609405c001e080031325170080320890edb0000dc814408013ed000e8c80a8080010d05bde4800a080676f000b70808408012b905b488804e08044c9006c3c8012084f84d000348803c0802395001d10811057ef5000420803c6b000664804008006f100285c80123bc29800c0,
  0x800089067d4c82d80e9a8c005a1968c8002a0915c45000044805802fc1c0006080b495000978804210aebc009e054c5800120800c5b37873c80120802e97013cf0804c0801c33000a088012082c03f000c9c803e0ba808006a0870b2900003c812201a540004808000bf08000c715917100be147f8400f2368650030a2a6aec002a52b2e800721959cc00560837b800601a619802524c814c00d008028d9006f9c802602109800400b99b800780800f0700f4c8800e031c24002204dbc80006080059500e1848032080116f16b05880060800fb5026efc8012af0978006a0397a400a4093b1400701288d4004e080085101ce008020618ec00054042808004c080013d05bf808024d6ff3801b008000bf7a5608847a08001c1080031301b6b502f40800dc901c08c808c4044140042415d20004008001cf13e5a0801a,
  0x8000df080021d11da1500aa080002b1391b0823a20821c031e24f700003c08003cb005be88028198dc800240800049120150802408026cb03400880360242c4006c0800199093a2c802a08057d3001b9080b40807beb00cb588006ac803c0008080006d03e45c80040800599074214802a0c42900032044f6c000a08095ad0044b8801208003e5a4157c808007da8c009a080227f01b420802c44dc68001e0804ee90007cc804008064f700026481d608001670476e08228510d30000a01cbe400741d47dc01620800db7009530835808003011a09a0800c0fd068002602f954005e080aa5700024080380800503045d3080580807bef000c60802a080648d01cc14800201a72800102220a800f20810bbb00010480d00800f47386994809c0301a40068080008908004a30622c50004080020b47fc7c80563d70d8001e080ca5b001034801069bcdc006e08016d305ee10815a08001cf0800257012f8501f8,
  0x497480070061ff800687a7568012015297801861f1f140046086717b00006080600851001000060803607a49c0062080088344ea3080f408011c5000fd880128fe7dc003c0804339000ccc802608064c1005e6080120e564c0052080012508003f1030049009ea19c3c01b408009d91069d4806c08031f70169ec803e0800e3b091660821c1ffe3800300d8ef80184629580001e080179b0425048008448834009a08031ed00360080240801a2f0786d8802a0800455003da4806e0801247004c18804008075a7000b88804e0800db7001a6482ea0806647001da8801e06f17c016e080025703d780801c08003b3020088803c190e90006cb2e468009e0bbafc006a08008ad0077588006626394008a08212950001988020a83bf80004c3c7800038084a645000410801e08016f907088c812c080c9e3000bcc828e58d620000408002f996373880240804e5f003ab08006,
  0x801087062bc0801e080040f00640c800c080bfd50003ac804e0800da300161080541e78b8004608c0ac00063c57f000060803e1101161c80245fbaf4021208007f72b1e48803a08253d3000f9c801e0391f8000c267870005c08015910ae1d8800c0801aad00130080b225005c00ce080038b7a920080ac080003b093eb8803e0a68ac053408001372ac224805e0800aab007a888018359688003c0232e000480525900014a386c80054080c97d001f00800c08131c50001b88034023e8000a808000c5a0d9d080d40811ccb003b488070080028700af3880ba0801db304db5c80787d0b2c000c1ecffc002608001010a366080180800d2103b57080c408004fd16bf4880aaad3fcc027608019cf001a68829e0800c2f594d2c807208010f1001ea8809c0275100014082f8d30000c8801c938430000c0806553018df88048165e8800020800f7f00b53c8012056a20009c,
  0x68bd200072c2101c00c656033006ba080281308c4a4801c2fd6fc0038080031300647c80042181fc003ea5fef0002406ccc80064080061f989f40800cbc7c78003c0800053080011b443eb100480800641007f2080427b37d400480b1a8c005a0815eb3000eb880300800805037398803208076db0058ac800a0809f3b007f808048038df0003804258000060819be9001bf4802e30d8d800120804dd7001d948036080f28100013880440804ce701ea00800a08013870076d4804e11a4b0003608004c70ea6848048b37f3c00320801df90019108010080021d032730802c01cf780046080dcf9002a3c801e08b9b000aa080520901108c80467a7e10003c03f8e8009238011c0028080328d0004ec83fca1f1e401ce064770005c0267880036402ae4004205ae08004208005e7009ca48030080d37500013c810605665800bc,
  0x3235e0002003d7600100609960000e74cc5c0054630fac00160824f85000870800e0816493000af48022080033704e51080540800acf91e1688026056cfc0004080018501bdbc80120800fbb0837f080120801bd7000ce48176080002b08000472a5f61002808023d5004170800608005c900d23c80480815b23002b748050080385705c59c80340802969014364803808009a955265c80041422fc00189e35440024080094f001fec80248f5e6c002adb08a0001408043c7002608802a080b08700665c83dc09440402fa0c040800300801297043428800c025500000608087170021fc80860801a3f001118801e09027ab000034807c0803481000dbc8018080ce2f0093cc806e0ed9f8013e02092c001c080c3c7004a7c802008009f70137548016536b68008c2122f0000c4d9588005e080af4f008964806612c870002008000fb08001390c0bf1004242e5e4004c08048b90098ac810a,
  0x80082754364480160801c551949588038080165504fda8801e08024cd04a1148084124b1400060863c89000218802e0800edb00fbc480380807859009c048118100008b4be57480080282a4002a08059f302af58801c5955f0001408040f70008688040080023b02a588807408000a3080040706a6c1000c52b778002a01b7dc01ec04c7cc02981dd1140104086929f0000c481f6838308015e01cd2c001c041a9c00480800035080004315bea5004837f0d4005008170ff000584807008f97c000808066f500027480be080ae05006d98801208009f50193d4805a084a2490001e080141182580004039e70003813de400040080014b02ba408044080ee7b00369880300818e830002a88072273cf40036126e1803340803f7d000c608048080018521ea308014084654d0003e88012153c94002e0800ab51748b8809624dee4006220e17805280800ed5011bb8806001cd080004,
  0x8008535c58dc803c0800377058624800c806f5c006c0800e3500df34804833d3840048a2fd0c006a16f0800014388ad8000c5c1640001c0a65180020081cd83001c288028020e08001a0808c8f01325c80463b2308002c092672d000020806608f694d00004c800606cae80004024780002c03af18000c0800d850117b0810c20f4780036080327500390c80420801b37058668802a03366c00de080fef5002658803271ba44007608040f901696880180800a81103c3880960800a7512858c82e4080102502be1480100801ead000ce486481e4404000e08b7bff000038804601e7ec0030399dec001408000a70e944480300800fa70144048010a027a4005a08001a5c8ecb080060acb0c00140802615000884801808458110000f4807808001850166dc800a06c9d80006080eab300012c8026727970004c01d1d80054080b813008cd0800e,
  0x8013911d3ae880240807e79000230808e08042290005f480f8080028d006e8c80fa080090709b9108018080e9830004e0806863aaf00010080093514bfb0804a0800b1161c724807e080247f000b20804e0800dd5002f9c809408003d700d854802013abcc017a0804eaf0044488172462954003608000bf0174188036044cac000e0800653005ad08138391a60000a01bd2c0014080052f03fd0c802808e1c4001a01dce0007608507c700006c80b0a1baec01c208002f5080036d009311014eb95734009008001cd02c9dc828a057340010e09dffc0006080139f04299880220800b2300c0fc800c080007f546f84808c0802bf90006dc815a01dd3000a20840cc010e08024d9000ed080302f1ed0003295b834001c08b2e4003804087400240802ff900a6f48004db821401463a757800cc08000adb1cd1080220a3fa40528080103f01d724801e0800ffb0247e08002,
  0x27f1d4025e08005290fb7c080140800191041bb8803a0801bc504adfc80140801459001a8480280995dc0018085dfcd00005480500800823a132b480428f8eb800040808e75000510803e077dec0024080028708003f500d0fd00120ae548002808011f503ef888020080c4a50002f8801c08043f101aca0802008087bb0028a080a82079b0005e1bd404004208000bf0161d080f20565cc00540e873c0018080024100735480480805bd50002bc81da08004c703b690825208564dd000074811eda6550003808013d503f200803403edd80030080004f04a538800c08004070863a0807a08010fd017a4c804c080027707e414824608001af2ad30882d608001f700711c801e8b64a00038081da3b000110800408001df01c4b8804a0cdf240048064cc40010080014b68a114801413d4f400120326f800c4080005308000c70521d100ce049a5c00be08045c700958881a40e0d30001408005db0432388018,
  0x800be10b2c90803a0367a4003e1ba280002ab3a55c002256fd48000207bd04003a8c2c50001a01f15c00408adecc000208001bb346048801c1cc080002c0800269007898808a0808bff0003d4800a070800000e1089bc00040800283005b8c806e069b00006421904802400808eff00448885ba3f640c00660c62a8002819339800069c963c000e08000c10437008006080019908001bb00e26d000607f6d8002802fc28004423459000121bc84400460800097080020b019e61005a09360c000e05ecf000180800b290050e0800c080079d00fb6880540800e9b010c60802204359c0038080864d000f74806a0800d810039a880a8188b380002080044f0800623007f95010808012b30a168c801004a4fc0116332b78020e08006d301e7a4812010412401640811abf001db480060617a8004609c125100000c8258,
  0x8012230148cc80120800a490b65a8804ebfef0400065c4e3000040800c2f001308801819cb780014034ed0001c21e5080104080aa8d00019082500800b3f66933080120ef31c005c0e2a140078049c24000a08023ad014790809808008239ddb00803a30ca2c006008015370d7ae4801e0800061061d7082340fdf08005008008db457dc8806a04aafc0192080c115000870818e17c59c007846eb2c005a02515000360801a51000b5c8046adb3680012d3e0b4000e051e18001c080094d103620803808007d3014dd0809c597a780004080838f000ab0805a1076ac0038162a54003a0347580014080421f0003b0843e08016130c49f481cc409f74002c080030100c2cc801008002570072cc800202e5e0001c58fd280042069a2c005a17175000ba0805d4100074482a2080038f1855b880640230700080,
  0x85d475000288803892e2b800221a0db40014080061f0c556481840800d8501467c80fe398c4801b6081320b00034c81320bc6c8000a0d26e4003e043828009a08012d100ad4c8036080122b199d28800208150b50008d480760805803010e18802408557b90000c0805427f288002a0f0bf4021e133d6801360805c6f00c7a481c815c7a400067c5300001401f028001c08133f7000ea08002080036d042d648012255d88006a05c9c4003e080b915006b08801e08002a50685c4807c080048100651c809608257b1000468827608001bb011ab48080080327b044e9c800608003ad399d908004023bc80074025220004c04b1f801329dd1cc008608168e300078880b8850ab801860cef4c03569949d0002408001a52fef28806608094c3000d34801208016d3001df8803c08007451f550080060da8b4003a0802b97013680801a161bdc0018,
  0x8005c900a46480e00801e950d009c80a608001cd2154c0804408001391164e88024846370002a08000830547cc80ee082d391000240851601fbe400680310e400400823c6f0001bc8018b04aa400503fa894001c16ecfc00a20800443ce47388014080f941001250807008024f7002f70802c08002ab009b08805404b9d0002e350424003808019930026748060081e865001324803619ee3800d0080038b8ea0b8802608028bb079b4481c0864eac0032080107935cd288018080293f00293880300592b8009a080999b00168c8050082db4b000a248204a86a2403523301f8006c16a7c00020022880001c0803581001098800607398c00080f8eb40042080742d0015288036afd6b4001c11c8bc0002080003d0f7400801c0865501000078800c0800f0d00651080480801d7d00336080420800e590038f480780800dfd0126248018022f8c0008539b94000a,
  0x26119c005a571178001c080557900fd20801e080151100b70c802c080136903610c8010088b6510000b48050080329f043f6c80129e00f8005e08002ef046ca48056080151700ee00800a080049301503c801e08013f305691080868b33f400120810ab90002808022085c4b900006c800e09533e300002080ac6c9468006611d2dc00ce023420001608012fd016ddc800e080283f0147e8840e01a3bc031e103240001208029a700136c80b4080032908004190164ed002239a2300006080026b005c4c80180800a7b01fbcc8084046e3c00300802b5500180c801208007cf0d6b78802a08022a30e2434802608002b30800685008d6900220986a2500000c802c080250100a87c80160800e571fdc408008cfdb7000880598200072193824000608009050af8f080b0080275f065ef0800a08000179236dc808a080037734b7f88036028ac40080b4b20c001e08005ad005780803c08034bb050ed8803408014bd001260802a,
  0x4df7b0001eb838dc002a08002590a2ce0801008037c9007b0080486a0950004e756dec0014052b7c002208022250af278801e080127906119480980801145015f8c8064080112d20256c82a80800a850ac1a4869a080175d051ab0809601a544001a05c710000a01f644000c081b0b90018e4803201eac000120801a6b0abcd4800a160698008a0803be301403480141b64b400100805d4f002f6480300801e01004bfc801408be1c00241daf140018082c2df00040480420805999000da8800428dd60002459f478002a0800607006dec80b4a00cbc005a08002c5005118807a0800dc9022d0c8052081390000808005b320714080420b93f79000004802a0a81d80016080102102e2e4806247db7800e808013f900118881745c37c0029008000df209c20835e6adc940026082c61b0001188018098ea8000607ad64003c080083fbea474800c,
  0x8031c7003c14800408bdceb00008480080808249000394800608003776d724080183903b0002e34ee7c00ba080094f017f40806208415db0001dc85ac05a12400ba08042dd04b9b081800801e4f0400f0816808005932fd9e080187add1000a00803a4b01ebd08018080042500d74080121b34ec004e08005570099008002080046301b1ac804601c4d0009e080d103005b8480460299580006169bb400080800161080033701b9650088080833f00cfb4802a0765480030183ee80042080821f000aa480369e4d6800360801d4b00171c802a3266e8000603438c002a031fc802d808006a300c968804e0800e09014be485b685a70000080800dc7003b3080240804219008c08800418b760002008000b501c2a08022445a6400b4424b0c00c608008e1017898800608003df00d1948002069e380030065198003408001f3056a9080080d94c000180d72700030,
  0x3f65e0004c48c3d8003008016bd011dd8801e08050fb021f3c8006080135d0ad820803234bc1c00160800115018330809e08201fd00014c802a0800d0f01bf8080de0826a79000b1480c60806011021958805445a0f00076076e84005a4b08d000240800a8107dbc88096080045d05a354803e31330001182c097000660816c2d000da4806e080009d0800233042f39004c08bbd6b000030800608018e51889ac80120801a05010260801a0811f8700016c8052080378d001608822834966804043c93d00034080177b0375d8801202ddd4003e030038003a02e2fc00bc08021e9008ce48078080050bb5489c8052023208005408001cf06f0008008080015d0800443037d91002410cf180016080013d010914c0200805e73010b8c813c1cb624010408011f500266c80102dd7f4006208001df0356f880123a206400040806727017c4c801a080025900a7f880546b59f000ba080035b0204f4803c,
  0x133110000228b194000a8b60c8000c058c2000060a3fec0020080062f011fbc80b20819907001ad0802a08450430000b480144400fc00300c7d0c0096100002b08000610c02190006081059d00011c8030082fb0d0005748030aacc9c00344aef2c0006057df800660600cc013808002f500d1ac82300800c5b001a24800a9b0d780078136518006008002d7006f7882303ac2980160083c7d900007880ea0801a23007dac809208013f9043490804e0800fd3002c148006b22a88007c1d81d000560804b1300cf2c800406402c003e90f1a00052068c64001a080a6ab00500880467718940002044278005208001bb02ea4c802004394c004e080008901da6880a8057f08012c080052910829080ac080151700181882d682b4bc000615870000304501e003e00fa4e000d808395000286ccd200080,
  0x18b66001080672b003ae08008530025b4809601e1780010057eb8011a7605240038af7b9c0046081a9810000d880a208000970800119372a45007208001fd017370804a0fdf7c001e0800f590052c080240c2ba80022080142101c6a4807e0800d790026888006086e19b00003c801e0800af34c8510802a7dfdb400020800d13005a98809a1c8c24003c0c0a740084080504503096c80120804b250009c0812e0801139003994814a08001b1038810808e0803e29000eac80200b5a84000a0326a00018087bc67000030804808001c903dc208030ab8dc00018080006d07f7d080240800b290022c880660800dcd00102c810208001a32dbfe8808c1fa4e0002409674800769c1d04007a0500d8003c080136d001b4082e2080651100bbf481d809580cf000024827e07b190017e08002773b8a64807e080009d04d50880140801273002b70800c080051701aed880640801ce10104708060,
  0x87813d0000cc80023111e00028433f5000080800af153b340800c08001e703b858803c0dd590001c08004490287b88038031f180006149e840012080041b5e92088018080c253000448806a3889ec00d20805aa10011108006080bbb100a47c800608000ef08000f1047ce90008080678100cef88004083ca5700018080324a6c9c01200d0afc0036080a10002408024a104cd38803608022e510ffe480cc08004fd00622480720804789000440806a44748c020026f44400b2080065b007a2883ec05f6f0005a0675ec001c08001b779c2b480900800191009c9c810ed179480068364178002e080188f1ff25480180a2e5bf00000c80480801d99010824802608009890107f0803408342130002588066738c9c00bc080b50d00adfc80720853ce3000040804c0812ccb000ca8803e080033b080aa4804e29ba30001608028bb001074805008e63a100001c81de080263f004d58806e080e41700664480c6,
  0x88194f000138807408002a1127810801008002954c3b3080ce0803ec906377c80fa08002c5012fc0812c08035a106f1f8819406254001f8087f61900007082dc081843f0001b8806c0800709020ec0802808029e30b3430801a05a7fc002e080013d1960e0801e0341ac00a263a0200038133db00018086990500004080c40804357000678808608018e50018648006074c60000408054c5000b88803008000a708000c706817900aa0808d0b0068ec801668bc9800de1eae3c004e0803d03000ea0809201c1cc00040751ec0030080003b080023b48a225005408013d920e53c800e2a0d30003408005030aa5c8803c031470000c73108802b80801b7f00da88803808003c70076588018059258003408000170af320802a051f3c0014c15d9c0046080063d12b5988174cbf01004a4080d2b3005bc880420801fb50a473c80ae08001a3a31778803218bffc006607b538004e08010f10509cc804c,
  0x2dd68000808802c9000028801e0637f400340800a13004f44809e0803dc1007dc8808409d83cf00001080c4080ab050002e8842e4ae09c01c8050bac002e0dbba0001e190cbc000c081b48700054c800608005cb01674080380823f9300029080b40386c8000608093f700049c800a08ffe8001808001391e06d88024082e4450002d0800c145f98008c080071300e5a0807008a6c0008a080035f00da7c80b053a34c018c08000f101475c80180802bfd0015bc818008015490194a48318080397d00043480760807439001d28801e08007b513f50c80f608008230188408084039648000c18000139557a08132353d54001a03ed6800060e4c64003a0201780092080011908001bb08880500060800737002eb8807070df8800620800053080017b1ecea50028954d2c000e3fb6d8006008129fb000118802221ddf400120808eeb000c60801e08062650011ac807e080040f00adb88108,
  0x801145150aac808a04c5e0021609138f900002c83b401aa74006c085a5590000dc809a1c2240033c0800d5520d6d8801a08006bb112f8480060808df50099388004080152913170080360d7b5c004e0800071040b7880800846a8f000038808208003a107944c800e0819c390000f880060801ff3001e9480060a964000100abea0001806d2f000120800089071454800208000fb0174c880360800b3f01e5448022080890900037880b001c92802be08000bf7397cc81420840d4b00004880f27a6d6400f62c79c8000a08194570001a4806e080371b000c58801603fa8c00a802790c005a08341210008e8801e080e615007134800e08000a703751080180800841009040801e4d647400b408015f70032ec81bc080226703e534804c08003353b57648024080276d0009e48024080074500b964801e080137b11c4c0810808051170072308006080ea5f000294805c0800cfb0024348028610104002a08132670000d88030,
  0x8026c3001f3c801c3818ac002a080a129000288802c08004d50088c0806a1d8464001e06b550008009c3d0008808015c5020a6080660213cc005008006c5b7785c803c08002e35a440c801608021af001a1080480800b2d6b178080506138e00012080021d0228048028103be4000802d62c010e03124000220802c0f012e04801e08001af1bc840809c942bb8003c08003b9009ab0803c080836f0037c8806808002b3080040f011459003c0804fbb020650810e08011fb04a53c807c08006f70081fc84a008fc1c300004c80de08009e3018940811e080002fb33ae480ae080024b080062f00928900320b99b400b2080a3a500066081320800151015c3c800e0800191036260800c08003730292b880240d1b0000301966a00010bdac80000608000b580cd0c8012080063d55c770801a0800a670f18dc8010080c51b0001a4800221e338003a0800a9f0116348036080037753ed5880740342b000dc0d75c80002,
  0x3d8a8006c089be0000808030df0158b0801c03fca8005c082be0007c080186702629880781c7178005a08006bb03f4d4801a0809635000f50803601f9ac006037193c00d2083a9550006408076080c03b0036e480660808143000ac88008080654d000ab88022080623b0118ec8014035bac003a79786800180807c670109988086063a04005e022f20005a080c56b00126c80320843ea100003883367656f4000691b6d0012408005cb0040f880420829c27000084805c0807051002ef480540800b512aefec833c080015d013ef4801c080d3870042cc803e080016f47e7d8803a080028d0794dc80120415e0002a024f54014ad9f878000c084dc2700036080060800af1023994803208002e709b33080822720ac00380d549c0030080b3f900061c8058080143302ad8c802a4e5238029a0800d0f0138fc8014055ae4032408051f7001dfc8024080649f0186a48024,
  0x803941010a98804cc65f7000720804dc900ff9c806cdbbc4c00060d1688004a08007e1015c44802a0805803000920804c08001e7019848802c0800377734950808a08006bb003364803a08000e50dba38807a0800abd0102ec805801c67400f2cedee001a40800a75105f9881ba03b55c007e08001330a6338806e080a3510008d4801c11b40400e6080c6cd004d48800407fe000042080079f3e868c806007d874012698511002301248d0005a2d673c000a08012d100f13880a4080059909e000805a176da400788e64a4004e0818103000140801608000df080038b0106d5002a3629400056080010d0f6bbc80040cbb14006864a804007051633c01100e4e3c00a602d810002a0801b910015cc80320272680064545f10010e0812deb000294858a8faa40002a08019930138bc807c080ea2f00572480080305cc000c082d3ef000124800a,
  0x80b0690020f0800a080417b03e40c805c1ab1bc0006083310700048880640802a55037050803208002ef11ffe4800c083816b0000ac80062c3ac8003c08006fb002150806008009ad003ef0811808038cf01ecc083f608040df00042c801e080b1d30023b8839c08007eb00ada080380801549003fb0802a0969ec0016057ff0005c0834a2300065880220800a9902d024800e7ced28001c08569cb0001e080203201a0007808057a900b110802401d048000608136fd00083c800a020b08000e082684b000b44802a01fec80018080345700c728803a080085f02889c8080a7dab40018040f7c00241300240030080138100658c806627cb3000183937a0003c058e88000481afe0002a080251300111c805c8a4d840024084310500055481301f63d40012029fb8006608b8ee900006c827e0804e5f000500810c0802077034188806e0802da1004ad48078080eed5004714829a,
  0xa9ab2d00000880a608039a1003a1482c031b5a400163c3db00528080125300978080240802a73000d98801202688c005a0599a0001408005172d9238802e2ec40400749883840028080015101101c805c3eb79c003a080295d003e58802a0aaafc0014062b1c004e0800a7b0099208090119440008a10ae04008a08057ef015ab88064080177b04a5b0804a08024f702c56480180d0b64005e08000d30ac9b080b4080146f00e86880020731bc0010080017f194ed480f80273ac0040a00b3c0024197c940056411be001001c03e0043809213001e001c110001808000e301cf80800e0801c2700ac64801687c648000e08001af0ac5048012080e94b001198800c080d483003860801c651df800b00828e1100006880b8024f78001a078bbc00224dece0000202b93400247105fc0066080377f04e8d8803c,
  0x74f2400100800fef0199d4802c19932400161154a0000e17ef340054025cb4004804bde400fa0800f4d005b0880f811b9d801327a5f3c001008005bf16d274804a0801da70057508084080448f02da788016801b4c001208072d70044e8802016482800344eb6d0001808000890296a0801e221cdc00fe02381804e0285c580018080011b015d78810c08000f1034fe08030080036d09c180800c7706b8002608016eb0010f48004080003b19212c80720804b43020010800c08030a905bd88802a080035bc9887480060800a1f001db88084080010d08001cf05ca31008a0879849000054801a08007610c25a8802804903800740800f7f02dcd081083204a001a2390ad400141918fc001608005095275c8805008000ad067c58800a080101f173814805608009c7002198805406b18000400802501066f0080323b585c004606c9f000600400500044,
  0x33288003c080102b01fad0800e2cbe94014208061570144f0808011a650002407b4b80046080041900c05480200801d3511077480220c98b800261b631c001e08030ef030c1080528e4db400561328600072080059503e23c80b80826b3700006c811002533c011a170c68004e080003508000972ffe7d000401c7f4000608326d7000258805c0896545000110808e92f99400561f88f8001805b168024c2b7d40003408bcdbf00001880140800977003af0803001f37000280d6c8000080800da30372d0801233ee34002889cc34002408013690ef70c806c01d8ec00e4021ad400da0801b5501102080b808005f3006ed08098080296f0016c080580802f750030308026c6e5e400700803a6700bf4c813e08001671190b882d0080021d14e5d8833c08e983d00003080142c32a8005e086724f00008480085f5334000a08003710bb0088002,
  0x974f0b000014801201ab4800e2367014002408000bf080016703be5d00360810f6900012080420228e4002015c7fc000a0bf1780050154d08003c01b0b000300802d3b018dd0804008009eb002370806248b74c01061d20800054080206304591880543ed45000e408001370a44488480487668000c0820e3300021080261ccebc00302efb44001808000b50faed480420800c830540108054148b5800307855d8000a08011810f3234808411a534005034a3fc014e080058f003270802008001250641908046085cbf100003c80200811147003d4c803408000e301c80c8024080c73900486c800e0802c9f026648819608062dd0014dc802ab8408800bc080836900dfc0800c2a4da80028281f88006e080446500111480be697b000468d7c67000360800f43326e2c8018cf7cd4005c100002baf687480120806fcb0003688118080aa150003d880f0,
  0x800d213c1260803cddf538008c08001c108002ab010551000c08f10f700002880361eb41c000a02b428004a080bfe30030ec801008021af00f1bc801e1022e80006080009d2db61c804a68bb280414080385f0396408034129828000e3527d400580800ceb0011ac802a05bcf8007e08024670087b48206080010f354cd0837608007db006564800e586f180082082388700057c800208bf94d0000a08022098acf3000024806008001bb01f914801e080ab4d0010e0801402a87800480212980016080004f08001010640ed000607b570000e04cdbc002e3f5fe800660800371080039701b4bd005008004a300589c801e08021c1000d10802808002391c5f0080782ee51000b40803c8500a068809864aff80010270498037293893400d41e265402ee68bb1000f601eadc000c080295d0d9f4c801e0800d3d00205080760803a1f01f284804e08016b5002538800c20661000aa,
  0x81c4a50001d4800608006c5031758800e29e82c001c080006d163f14805003e60c00460800761ccfd088048080058f088908802a0804e3500cfcc82b8080072700281480a80802e0100b6dc80020800481332f208018080bb61000170805e08023c5000a44801a0807b550020c080226852b400489d5fe4000e0800be12c9bf080d8044020004e9821a402d025a46400465dfbe8002c08022850c68008076cdd124001408dedbd000014808e08022e1024210800c08003df004848804468bbd001a408034c901521881000803d97004ab8801a0800fa3023dbc800a1affa000061e0f3c0068121cdc00cc08019a9000cd480ac080285d0005dc80ea01b6000170087e605000020818c0802f81013dd88064080039700b94080180ad4f0001415cb1800060c4502100000480b8081490f0006b480202cf32c01984dc26401ea08011a500c40880f00800779ccde78804e080025901953c80c6,
  0x2b91cc004c94a8a400020454a8004c080103d003e40800c089e6800c846aed800221d95a400da5923a0000c08001f3047138826808006a10071e8806e04aefc0034671d2400ba08000f103360080020e17940078a9cfcc000408027550022448018080263b00438c800e08005cb0d1bb8820446349001c80800c6d39a7e080f608000a30164a48070080872f003a8c80240dc0a4003208010251570a880280a4928002a214cec002a088290001eaeac8c0062029b30004608006830022748030080034700f3548212080c499000260802a105c5c002208008db0355388074080d8fb000460800a33f84c003204af38000a080009d08000fb329c05001201cfb000600819e89000630810408008bf0b78088088080711500aa28813431e67003c0286df0001808001b1080028d078e81001c081423700052880620833e5d00007c808ec2c1a8002a,
  0x10000170800035494d7901620801475001a4c800e0800de53cfa88800603556c001808024290c78ec8036080177b008000801e278e94002a082dabd0001108102123bec007e080a24d0031d08178080c3ad000180801e12fa1400860a23ccd000008802a08007b51728348096147238000c3e4ca000580bb8f000300802d4d0538b0802a03d0a4003c080139d015a2c81a608003c74a83b882460801d41001eac801216a278007603b0c4005a0800c9d8d3858800c0800427006f3080625ebd34005801fa4c00c808018f5011a8c80b85d89c4004208055f300181882e408001cd01ed1080040800af39b28a88098083844f0001a881545675100038080001f0800067341c0100280802c0f00807080080b8120007c08005db0051d88032080065b0085e4808e70daa8000802fe48003a08034bb005d0c806c0802a1d00363c800c08005bf030a5c80da89ba00023e0803541005bd4816808000bf3e86ec8020,
  0x8020ab002f3480ec03022c011208257b9000240803c08400c10001c8803808000c1333788805e23b05c02a206797800ba16c84c002a0800cb936e1108028107ac00062086cc7f00003480100832a29000084804284640800aa0800425004dbc8174080029501335480a0080179b02d2f48152080259300075880520801bc502559c806208015671ea870802808001c9044e80801e06e514000c082e32700078c80d40802cad0672f480f010b05c00640800b8900c54c80e60800047092b70812a2a2f3400129d7538006c08003e508ab40801e0809d1500e904800608000e5080018d052579000808a148003418f000000e18cf4c00ca23cc10000ec420c400be7439b8004216a01c00a40820ba50000ac806a080b821000348817a08034ff000594800c081619f0006cc8008d36edc007c0804b0b028d64803803f58c002a08006550107c0801e08012b5082e74802a080397d0019308094,
  0x885b190000548144daed7c0032080b839008f68805a7124fc004801ce0400cc0243bc00240d4164004c080d1410007448174096da4005c78af7c0004080efc50001148032083962b000430800c92f9780012080035902753c80100819c1f000f9c814a24822002f4080207d02d7f8800256743c0016398bc80032080122b474e5c808a270a9000608d1bd0001e3c007c006a1b240002ae112b1400d005f72400680803277055d44801208c690004686586c007a080018508002a5021191003a08031030318e4803ed26e600010a6038000f2476314005ab12998002808098870003488018296a180026080042700860c8016080022d0091b0800608001150800125046975007a081a23f0003d0803408001eb3208f8803c0291f0008a279e04002a083d9f90004988134080cca70001c0807e031ad400ac0800ffd058d048198,
  0x579a1400de08023530669188090080003d080082904e619013406caa00006081f0f3000094801808001c90357c4804669e5c8001acb728400fa4a1030010e13fb84029a0806ebd01a3a080142a5f38006cb580e00052080008bd4db1c816838c4cc0006080014b015720800e6220ac00cc081f90d000b74804c03441c0056088019d0001188034d1be000008025670003008000c569b15081d80c936001fe0800ef9696a2c80200295840042080970d0006a0801e0801073008ef4804808000c5da695c8012080d03d0009d08018080011b0800259038801010c080042500d7288168080a231003138800e16c16c001c083be3300005480200a6034001808960a900001c800c08007e100265c800c08789c00104cc4dc003e08016f70c1fe88052080431f00ec34801e3c84780434169340000a0802a5500a13480200b94ec006408003b901971c807a0821c950005b08196,
  0x2f619c0002080007f02801080120801e8f00d30480a03322140002080286706d41880123ebcdc0036082d0310006c880101946280026125d9400649f3d44018cb11fa40132081fb0b000078808c76ceb0048c060de800ee08004a302d48c801a29d45800160273e40002080224b004a08807605ffdc0048093f86500000c8170208bf400300801297000c2c80540abcdc001008077a700618c800e083ed5b00009880420323cc002a02c06000b80e89b0001a06f98c00de348a400078080033b0473f081000803bc300c690802a0807b7100cbac8012291d98009c0802c1701f26080ba080059f1163f482a008595b10000cc82c408004d548b19c808aa47ab000200800107060950805808025e1054c60803208006d9018af4800608162350004f0800690a54c002253a7e0006224b2940084080291100061c80a004a3ac0018,
  0x8046d50011b8801a029354004c1bd3d4008002297c002a01aab800301939d8004c08147c7000120801a080b9cb00530c80524bd9c800140800fb3098720804e0800065080009d108615002208005090b1b40801408050c900087881180803f91008c58825e080008908000c7047a5502e408000ad080010f0283ad034c0800a670f246c801e0802f81001530801408b28c50000688030397738001c01a130006c080fe9b0007388002082f35700067c801208001b707c570800c0803afd00098880a008003f1031128800e08007791a92dc801e02ffe0007808005270206f0801c080a135001b4880300800cfb6feb68806e080478703965c806608df30f00007080ca28a00400680a0c4c002e0800115060930805408168bb0009788074080babf001120806a0803c350004ec869c080052708005b300500501560800301010818801a67d11c000c10f064004296e968005e080474d0201b4818e158740001c081ce47000b58801408003b91572208016,
  0x800737003534802a2777880014059b10003a0804f1900eb8c803ed05100008aba872c005207b16800664a1024003601bff000380800191080033d0479e1007c01b85806ce080019900f26c800a0886f8003c0e5380007808000e56c4e908014676448002a2012bc00280846b250000e48042080083f002f4080068a38f4005029d3640028081ba390000fc80ba0eea70000e212d44000a0e77e0004408009ad0128f8802a3dc204003a0800049080029506b8b1000208019c70009d4803a7edea8006c0483000080080085316a00080b8254cd0001434a2b800060800463c5c23c80961b9650002292b02c01280800a6f0212d4820e080016f01998080e007c940025e02d0bc03000fd664003a6ff630000c4b400800268b5f74001608004bd06ed00800c05e00800060817edb001a048012,
  0x80f42b0004688006080002508001191a31b5003008010f30bc94c800608009ad002880801a08002330b72b4805a029ab8005e07d43c0104310a8c001227f610000c170698004004e4980006167ab4007e19b450023c2d80c801600814a290002888014057b3004fc0804e53008b388032c7971400540802eb7003074801c08002410ad4fc801e0f9b8800480800065029d48801a08764e100017c801808001f70294348004d346ac003608000e922a49080260802273000884805e1fe738000808009eb01c3488064084c4210000908146082161700013c8016080008b0c29e8806211a7b402980a06bc00c801a44400100814b5b00276c80380805bfd0011cc8072032a400426080a3f1007ef4802a08001b7080048b018261001c1d37d800b404650000080dd5f00034041028006e080191b00f76c80640800089080020b093f6d00145c1e44000a08070e5000258801e,
  0x15a024010e02320000d008000e5080029306ab61004203b49c0002080010103ae5880660f5f4403b81ea0d4010e080004908001e70fcd81000830c9d00024080279b01313880160800d8700909c806e08046df00c26080360802363004bbc800495064c00e605eee00010b9694000260800d2d03b6bc809c0802f450009d480ca05bf68003008024a1000768803e080067f002b0c803c079054004608af48005a0833fb50000b480540307bc022404d3d400c008009a30d904c804c080341900102c806e0d7e100054072f08001c0800481398f7080480cb4c00078080052f44ae108012080007130f02480300800a61006c0c801404d9540064156c9c017a2c8e4800fe080026500608c804e080443f007d5083ba7357cc02342f02e400b80811c1d000cfc815e080076101b53880a6020cf4001816b12c0002080118d0de9e880040800ae769c5408024,
  0x811489004620801a09a45c002a3712d8000c023e40000434ebb8007a10e26c01b66e2b680186080615b00cafc8142080023b01ed9881b2679f3c02c2399ea000c002d36000060800463048714801e0800623008bc8801a08089b300ff94801c08044d700161480a2055ba80008080205f092548802a24766400420800be174f900811a45d9fc00160800a850028e08030080015b0258c08008020d5000165357ac002a080687100d0b080922476c4007608000d303a9e0809c24940800420800f250257c480fe057ab8004e08024dd0028548012080050b05e1c8811a9ac4740010080dd350006e480e0057b2c00a0085e7ff0000cc82ee0ef148006c40e2a0013e072f6c003804c0c4002806d5840072a467000084080d1800440802717001af0809008024c50019d08042080187d04c30c80040803f5f00039c80d4,
  0x803167002f5c801008bdda900003c8120424a9400321d3750004c08008a500eb3880500807877000d1885081d9568003008031390074b88008ba99c800041ef7b000740806157002a38805e0801db3000a5c8030083ffa30000b4804e2a2a30004201f16400080e69fc00425045080100100010721d728801a080188500710c8022622b0000080808e79000650801e080385f000524801e0801d7d0ff818804e02a97c003c0800a3101516c80040800fd300c21c8056080f4bd0010908016068d0c003008001a500ff3c803cdcb14400202626dc003a08370df00007880800804297028a1883d6138abc02d2080006bb938e8801e08007e101298c8016085057900024080ba0800713006414808a080b80f003eb8800208004190ebab48036230e2800c4115bc0005c028d1800120800dc70c83d4805e080029300f138801a02416c001c2b1fdc000608028d50c80708168,
  0xc49ec0068c4eae401ec18484401a8db963c01f4080094f0078c48106080024b0451508066080d6850012cc802602b1d800406ed858008008011e70d87d88078080c433000178800c07f7500046b19aec0026080092f21b9d8800c08003b908005110095c100060480bc0016425e0800ba28ad9c009c0800509004e9c80302f9a84003c72d464001e0800bb70018a880980906b9b00003880063ff8cc00702ea55c003ea47f50009c049e58005e0800607531b94802c05485403ca080963d000b108054170ce800425d237c002c08007b51e9d7c801e755330006a0800989003e7c81761d7e3001746247180012080158f032b6c822e04242800780870cd90000288004023310001e080090506f654804a08013f30032608022121ddc002a08fce800304337e8001e0829140030066864002c,
  0x8030a9000ba4849658e66002480800bdd002c3080280332400048166e30002c0dbd18010e080349100c944800a021ee8023a080060d07eb64801208050b7000f3080020b9f24004008014cb027ad4801a02f7f8001e7092bc001c02cb2c005c4c470400120beee80046239a3c009e0808b0d002bc0803a2425ec000202ff08003408000d3016ce080ec03fda8000c0802983030d908066080a30900365c807e1bc4b8002a0800649021764808e06463803260809b27003d0c813008010f100672c80ec401a7c00b4c3e944000408004a9278304800808000c70e3314800ac5d1e0003e0813c0d0001fc801091194c002a0555f000020820cc500052c81241ba6ec01aa080002b080004708e711013a07c3f4000469e904000e07a258002a0800377006c1c8024083e66300008c8022565278007e080817f0018248030,
  0x8000a302a29484b00805b7900ce34802a390408004a020794001002e65c00c8083b7a700014c80241c33c400223138d800540802443008d00800e08088430031cc807895bbec005808000e5015d74803e728f78007e0800cb5059f84805e0803ae50005708002048df4001e03e390000608004fd03cb2c80120802c0f0318e080421dddc402869edbd0000e080a70f0003648082040d1002040801bd90903a8840a01d7bc001208002d70ac9708088080009708000e90191a1003e0800a2106e3d48076080928d004ba8800ed73b34001608001af2b3fb080080372e0000c08088a5001628801e0802c41000efc801c082b71d00039c8074080184d0f8294803608c300001002e920002a5d0ffc00264823c0003492551800260ccbbc004008421c004208045f501045880b608c32fb00001480dc09098c700003c8026080017500fab88046b77aac0020,
  0x41a834000e080078b003de88088080008b01f7e8801408000430cad0080be040fec00900801343000ccc8056137e28000c08faa000124dba840054289b74006a25440000aa08009550061e480ac0a0374006208000fb0133d0816c7a851800d80800b990073c8801ec6cf3c0002b000980006020d2c004c080135d0032c4802c7b41b40036080002b08001b1077da1005a30f31c004e61aad0001c03df0800020800af3008fd4800cbcc8b4006a082422d0000d8807e0b3fdc013a08022850042c880b808010a5001458809e03fc14004808038210039748244021114001a0802c9300838080240805e8b0019e880280805c0900d518801808010af00ca9880780801c810014e8810a08082c70007b480d80b2d2c004608467ef00016881b205733400100806b87012c3c80120802ae30030f080140800d8b62a6b8806608560e900008c80dc080028d30f53480fc,
  0x80541102d11c80060801d35008e70806a0800223b50a048068aeeec4002204000803bc080555100223080360d787c007020376c00f82bcdec000408388870000548080080139d001004806c08211ed00009480040807a11015b4c803219e2a8001e0cb04400301655e400164ffd4000c6080202d002c4c802a08008f900bfa0807e0805281017f94801408070e500c0c4800c08026dd00b9b4808e0801e010175388008080e4a900011885e60813379000fb4800c08012fd3ed0e4808421702c004e6621300042cbe374003e0803acd0558708030830ad0007217812c00461663200044080160f06fba880ca080092f026574827208086410063a0800c0880fff000028802a08669a7000184802a080058f4049208010080006d030fc080f20802b8d000c8c804208013812aaf788046084674700009c8066080007f080068501d101001208051110038c480740439c4038e11c83800301674780012,
  0x8000c502ac9c8062081af1700134880700805a4d000ca8802acca35c001e08669d3000048804e02f454003c0800d69046e9c8026080a247001e68804608b1383000054803e08005096e5eb080f4081d111000eb880ae73f7ac000e0801933001370802a2eff0c000a0803be10005e880420805d5b007fbc802a08011812ada708012042c0c0012167a180038632378019e05692402c87229dc00ae0803c6b000b70829c0323f8001208005c9003d7c800a08017270297c080b408010f10ec838803c08001370547e0803e03e9b400240802a2500d95480460800407061890802c080303b017828802a1e7f340082214020005010b64000100a37a00126080b04b007b3c818602cce800620b5a74006a7601700002cca90c001208023ad000ae88018140b2800240fe0f000060803b810013fc8094080d1950014348030024dec002c04862c0054,
  0x80038f1563e0804e080042d66246480ca08042430216f0801a095024007208139870005988114080a60d00019080360958ebd00001c812c085864300005c805408001a5134e6480220800dd30087c0800255b72400220800bb90063a880060805c870005f48036080161904bd80801e27f78c000606f5e800620273c4047e1f81680426080098500c2348030080eabb00252c801261c21800028d34dc005809326a900003c800e114868000a08007f7013b248036a8073800141e31d0002408021dd11c558806408000b308001f7079f210060dcb720001408019db007288805838752800140801079012820803c08011ef0049588028058fc8008c08002770ff880800c1b60e8005808012b90064f8803808000f115ff08827c91b4f0017a080344507beb48240080025f08006bb007a9d02f4080240b00166c80122389f0004c4db9c8000e080366d016d0c80d6080038f60cd50800c01ebe80006,
  0x800c9500813c803c08001f3007fa4806e08004452b52e08214080002b08000650abd3900b62500b4005293c6480012085667d00005480260801357027c6880d6205adc00eaa8ed18016e076fa4023608000430800239044111000c4515580088083dd890002e8802a3792540044bef084001608007130ea2408032080b2010065cc801e08010fd0e79a0801c071538003608001a30800283052075004808003290c64a4800608006170d6560801808004d501a190808c08042f100cd18800a08014330025d480e029bff400b805ca24012c16545c00620807e2f00c8c88036027c4c00400801e1300156c80140803ae50009948024084d83300037c81200803f3d001384833a3d0128002411b560006c0989e5f0000188012080015104c644801e08081b300502881080c220801ca08dbd4002a080015d962230801e08008e9008c848006093ae6f00002880480800f471726d880c408012b30d5510800608016f90035c48032,
  0x8003c71028b0802a0801271000d0c80b2081589f000108808408002bd9eead080b40e49a801ce067914003e0348d0001c78b71800200800a3d015548800401f290003820f780000602752400460b821800e4087f78100006080ec4c1c180028080009d06be08807408004fd4565f0809a0863d0900002480ae08000e308d48080a2043a940014084629700049c80a80d0324003608001cd0308f88042080157d000ff4816c08827a70000248104077a6402d00800737b5cb8c80e43fd16c0040b156c4007e14c2b0002c290a88000a4dbcec001e0801669000a08806009ae4800441e63a00048080010f00df70800a0800de5026fac819abe8db8001e24db8c001c6d4db400480596dc0018d25a6c004a080011508001c9027b81015008b07d70000208040339120003808001cf008810802e1cd5a4002a0662400006,
  0x8003e5080048b011735009c08041f30076f480220800a971e11e8800c0800f43133440808401e558000c5090a0007e08003fd00ac448072065340001a5ebc4400ca0806f79001cf8804e080008b08000a34dae050026080011b02e690801001b450003008098f500561080e60757f4002e0800af3001c3882b4176600000a0f362400080bd0ac001e080f79f00016080281471b0004208002bd108cfc8032045d2802b00801979002da8802a0856f9300009c811408060110057e480620805f11019af88024435e800036bbdbb40052026d9000660c32f4003008037c901d9ac80200801aff0010dc80160801c8b027f18800e0801ad70b023c81ba0807d390018d88014080005308001af4232e10030221cc0003608508e50001dc837802c6b40118080013d02c5ec803063fdd400380800b8d01939c803c08060f500095c80240802e3700cc7480ac3407940042080298f0019f880540800d553c88208038,
  0x35814002a031d5801083d0b78000e03af3c00220a73e8000c08041bd00144080327be78c005401a97400180800ae500b23c80580801591001c5c800e080055100800881120476f40636a70118016e0818103001944806e078df000280811f05000660805007a00000120802f5101c93c802409254c00180800a810079848012035d40002a080010d023a04803a080549100f078802a08144e9000234803c08071fb00162c8026bce760005e080016f012144806e080015d84cde88028038778005a0806bbd000dbc80140801fe700955480540800e5d01df448090080047f0097b4807e08011a10094888004080366d02187080081636400012030a54000c0802dd3013a74808a4809b00054672d18005a08001e7021344809c085932d0000bc80e80801073006aa480e011791c003a03ef28008c0596c001b60802ee700161c82eea0fd980012,
  0x80aa81000a5880a00800a9302620882240801c45001810828203151c003a0801ab1003e5880023c9494001e93ea88001002efc8001a0c1e7c001c080f4a300057c8006080319f0037e08006080023303dd7c801802eadc00240800623276f9c8030390da401ce0db8a0010a080035529444c8474dd6ecc00702837ac001a080438b00a390800c08010bb01b23880720803f4100041c80047f40ac000e34beb0004c081e3b90004f8800e080095f17021c804e8990e00094020ef80018897258003c08002d70664b080120800095080040f064e25005a080010708002a501ba09000209718c005a08000b50800139062781006a6bea4c001e080009d065a3080c010ce30018e09703c013c13e2f4011408013f3002ea481800800035080005307710d02de385a4800c0416c98000a0800f6701c584800204c1e00012080750701525c805e08005e7c51900805408958c9000048801e,
  0x4e9200102034864002806165c00200803551001ebc80ba0800e9b112d78808408016ed0225b081f20804b430004ac80063b4d60000457436800d203315c001e0fb4480024080023b02c07080180813c93003000801a02635c001c0800dc9046314803e0a174b3000008807e90313400723dc4d80004063270005408000ef02407880da0872bc02da2cfa600044089c82100009880100bd378001e03f1a4001808008210987cc801e080202d00ea308074080006d6251088028080035b08d228800e0884b1500001c8004080397d00366c800601e4c8001408007e106e540802e082a28f00033c809635062800ba080af5700099c806c080020b0180fc800c6d2234000e111968005aa6b4fc04ce1b5f4800b408248b9000e808010074d600026080d3fd000284801012c48c00623315b000340803229005f88800645a2540002,
  0x8011a7009b80800a7722e4002608005cf00ede08070080010d08002f501b9c100122f478c002008006c502af6480060804e3d005c30805a08e7740034783bf4001e080011b0d4bf8803e1a87240028054f0c007e08001990a16d08008089309100002080362a328c00060aba657000008802e080003d08000c7d7f3c500b00801e6d00ae7480966c28c000180800f07132a70853a2061dc02440800ffd01d304800616db98000208012af06c1c4800a57b9d00020080003d5a0a90804c0801733025bd8800c0800233074400801408000c1080044301d6c9005a13775c0018080a2830003ec80be08a600f00001881201a3e08013804dda8003808060cd000d4880220802c35002d6c803208008054197d0801c0800bcf09be9880060c17c40056080a765000440800608009770027c480760800047080017b4908d90006040d040032080022d0b610880be106df40078083c6df000174817c0801faf004d5483462de1a80104,
  0x802405000bbc81362135a00012143bec060c0805ddd00180c807a08007f700ca30805e0804fa501ddfc8240080df1f00038480540800d21012984802c0c460c001608084a900b478802008007cd7fb0588042992fa40028084207300006c801a844ac0009a10fadc003e0800685003610801e024fa4001c08027d1000954800c1e7ddc000eb6cff8001208001af2adc4c800c0808e690002cc801008056f3022b3c805a08334c1000258802c03f380005a083eb6900014c806a0e3058009e13efec0006bcc63000cc0d67d800480ad40800401733b8009e7940fc002a08000d308001912d680908c8071268004408006790096a0800408061930005e880620800d2b002c14803a08003ad017520802609953c000c08001a5012bec80040801c4f045bf48056078208001c0802dd306a350805407af88006c080017b0112b0803c080d0e700016880080570b80024,
  0x80059500425c80b8087894008c093bb4003c3f103c01fe082112d0001a0805808033eb00be5085a80800e4b00bb60805e99884400ba08074b10012f08018c7a34000441238d8001c085e000018067d700078080059f0c82e08024088e55f0000488056080259700af1c8006080158f155fe0801c080035b006c78803c210b700024080177b01dc288014082de2f0002c0801008006fd9bda208044052618005a297a4c000453ba7c007a080038f3015c8803608855830000c4805e0c984000bc13d78805acd5793001980809f2f0008c082100807e9b001be0800636499c005808149c500156c80240805f65005ed4801e44c760002c09fc38003a0800443222aa4806608002cf1819f880120800107012f84803008000ef0800265025fed002a08833030000f0800861b22000100801efd0b91c0801e3987fc003208006490680e0807201e434000a0800373007f68800e,
  0x8e8f5b00003c85e4080076d023b348016080061f07f26080b65fa29c0028080576d029c1c805c0e82140022035988000208030fd048a1c8022080051100f8a0801a082904d000104807c13d3ac007203dad0001808000c508002f901236100205940a000180801b3106d910800a075aec003c0476dc00961cb97800020b3204002a4a1fe000480800335034870800612631c007c080144d02271c801a0801b4f0094e88018cd4c780012046b940058837264008a080969d001740812e080154914641484b40561fc007808011ef25f5b482660800b0301994080f008093190003e08132027acc00060801c4f00541080180800445008cc080220801db7023bd4803c0804555026dfc802a9e025000185fb9800008ba92f0001c0975180018189c48001208008590610a4806c191e14005008001bb03e7c480664ef9e00028044550001a,
  0x80020b040c108034083c499000078803c080463300681080ea0b77d400060924f000180e508000260780d4004e0800acfce55688070af40e80048866448001a9afd440030080026b10555c80660f55780064080010d63c900803c08000c5764058803e16db3400a60800061080037103f3c100781ac31003ec0800fb53e2e38800c067ba000a03602a0006c080421f003a6883ae08000432dfd44809246971800040804c00006080046901683c80085d52ac001e09b558002801da7800500800251080026900ebb900100800a136edd08803c0800313032520811608003e50175f4801e08002dd0170a8809c8840c0005e0895a9100005480260800e211aed48805808000c7100638802c080033d005350805808000490bc70081e20c5ffc002408012df03f074800c0805bb1005f14801808000c508000e309d625007e92ff90000c08155890000b880fc080002b08005030a1961005808008f5005130804e,
  0x5235c0056080136d137bd8801c0437a0018808044ad00365081260800a310043ac83d60800251045ee880b611c734000a08c3c9b000048801ea8d8cc0032081d6bf000b388006b15ee4001008005d5014c64807e08000ad0d33b080140857c7d0001b8802a0800137080087100eb6d004e080006b08000bf0346e900340801a7b0859b0804e02583c0044bf9ddc004002e074001208008bd0044e8806c080035f01cdd0802c03e8b803ac08014a1001500801e094bdb300000c805611c518009c1821a0001208100a300065c804608008150034b0800608a551b0000248020080aae900049c8028dd07fc005c20f14c006408021af04fb6c808421fb7c05900804bb300037c80240afcc400400800089149f94802c0e9e04002e09003000326e0dbc0024080555b001364804c079cd4003e06d45000785e4a4003340800b038cde88805a33278400083b90d40012,
  0x48464000c080e8af0024a480340809f7d000aa4803044cb2c003c0800509011ea4806237cee80018b75af8000a02c2d40024080486d001d0480067449c000aa0b499400060800e9b0042e080341435c800a208002cf02af2480ea080010703c120805a06618c000202a2d8005e06d02c00127958e80038080232f029ee8804c250d4000920803d430010cc805a0adea8001c08006f701eb10801808002dd07d580804415b5a804d8080187d08b4e88012da391c000e25949800820800167084174802608006ad01556880160805c51001ee4804e08000fb5cd0f080bc08d2c8002a54e96c0030cbe234004082fa94005c03482c00045e19340032080803f00baa080040801ecb00607880140edf5000240809bb1001df8800c0800a7f00fd70808a080051511a754813008001f301a544814c0d01cc0004070aac003c,
  0x24d5000185c3340007808013ed000f9080780409e0000208002bd26cbcc80360800779017650801208d854000c0a47ac0042042ef0000408000d308002d701e3a90036080015d00ab3c801a080249b0430e880be080246700d4dc800e080004f08001670798d100361d9e54015c080010703963486c01b8734001808000670800167049ed5400a0a2e280092081b45100031480703ce0c400020418000066080422f043e1c800408008150041f48048080050b9f0d4480ea0800a7b00db18808008647c5000038805808001150800419017a4900320825feb00017c800408065a100026480180ad874000e08024d90092608016080cfb3000174801208001a5075150803c0236580038081de802ac0800e8f06b7708066081415500211c800a08005fb2bcc50804e0802a13003924803010854c0020337c240402186c7002a0080011908007e100f37100400866d5700015080900ea570005408001cf26a708800608013af17691c8014,
  0x343fc010008027ef003294808c08118c900040480780e1f0400243df79c00108e61c4001408001990ec464801208077b900061080220d4f64002a080748d000e58808c08004070405408060235780000414aeb800780392e800b403ada000300800409006b4081a620d5a401ccadf01c025e0802e1f018060800e08014b70470d483e802eefc0068080d3210003a4801ec24b68002203af2c00a2024a20001406d378001e080277f0b5e5c80040800a8b0c1e5480140803941001574806610c840000a0802ec100425480300314c4000c116304004a08002dda205e080ee08044db005874800807394c002808023c512924c800e08004270104088010080007102e33880660357fc00daa4c798030608074fb005d4c82261c4af0004208000e304fe0c806c03d97400380843a470000a4803a0802897003ab08354084ecc5000048803c,
  0x8004d55f80fc8004502efc00540800fb349db5c805c01b5bc00d65592f0028ac2cc24006a0800949061008808405b020007408019310b07588040082328d00064880b0059e28002214ad2c00a2080018d00def0848804e640009c0666980084080045d059000801045ab60000e71ec34004612ddb80008682f180064080002516e360800c08da08003808002dd17fe4883a605cb2c012e083a441000490800a03d2cc001e19e120001208003f5052b2480140429bc000c080e5070062bc80220e1a98001a078b3c004c08004fd097cd4805a223878001e080008902c9ac80440827adb000a848066080011908004930157e900280800dc90502f8810e039abc021e0800d8700f88082562448fc00f202f390000602f1c4007c7aec4400320579380136080006d08000ad3bdb1d0146029d700070080e77f0068108002,
  0x80151f02455480222cac00003806d010005208002ef00a58482d6080b4e5000840803208018d10194a4803c080003508001070f8f8d002a0800139080049d00d4310018037420004602955c00380803ffd004a2480be333588009807a8e801543ecbb00030080064117caf080140927b5b0000288156087ed4b000034802e0800935002a00806e080007f08004c1055e8d00520809a8b001680808008057ef006880815408008bf3cb8688038220a68001008269ed0007088014080aa6b000e60803a0800eb703291c8054080277700462c809208018ad0e8a608060093e8830000208042083451900010485620830305000138800c080006111db40800c08001eb6589688030080082900f25880f208042f103bd2c80480804d6500090480243ad194000408013870018cc8030037e84004e080006d108678803e0803b59007c6c802e0802335019530800602420402a80800dcd4451b480121ffa50004e0e9fd4004008007db003ef4803209b6c3d0000108006,
  0x11c2f0035a15651402be06af00008217f34c0026966910001616a8ec0026152b48000608142b500092c805208001b7167e98800c080026b008a30802a03afbc003808009fd01a2fc803608fb17f00004080e40800c41684f08810c08012b305da20804e0855b5500018c8072087f4b7000060803c0800175054af8800807af08003a0811c71000174801e1f7a18006002d468001a0801f01048bfc805a08099c700050080d63f8cdc0090080a723003894802a08000439a0ce0807208023dd005f4c803608016eb031050811008a0301000050801816a540004c34af58001e0340bc00260842841000260802408026c3008b288058037e78005a08087f7000c9c806208009590901f080129b44cc005e033f3003ae0eec74000e080f7cf00194880340801b2f00645080442a1fa80016584ea4008612451000120803847000d5480b208138110013388032,
  0x11ea1802f80b713800c025f12800f208020b102df94805e080007f024df880140804ce100092080fc112cb80016080016f01620c80600dd04c00860843b0005aa9f64c001e0800c110af1c08048082824f0000b0801225721c00700831ee50001bc801a081b86500098881560801a230009ac80102a0f0c003c050f94001e08037f7009a98802a16146c0096080040f007968800232fb0c000a08000fb097ce081c801a910004a05c78c01e60823de90007f082a40439f800b001b7d801b0080800b003c58801208016d321e4f4806608003590570e8800a0b9094005c0803b7b00aa8480ae1f321001d8180f60000e0800dc72c777c803a0801bbf08001080960848c1d0000548012080161b290f40803606348c003c0359c400061fd970000c081102d000378803c080043f008dc0800c08001250b5cc881080800e2f02fb68802008005990191688054,
  0x82ec5b0000608014aec628004c0800293080044f01176100620804fa50199dc801808003df48e44c811808017f301a91c804208000c1039bb8801e0800e6b06dd34805a3283c8005a0808fab000624806008a2d390000548062905f9000e4bb0cd80264080075770f34080340800fb30014b880e0c8cd3804560802a13002dd48052116c28002a0385bc0006080227500b7a8802402ee600038912670001e081735f00071c807041f8ec001a3832a0004808015c507d5f080faac4694004e080078b0027c0809008002e30550e080020c368f7000004813c0804be900236480cc03ff6c0012083266f000138806e08056d5000f9480340949eff00000c8092081034f00190080360832c81000094807c0801b23008f64805019114c002a85e3c800b8082158003c08002a105b4408176080637d01da8c806612243800280800cb32800c8800e043e3400101e3ffc00661aae7001ac,
  0x83bee1000104801e65315000400800407006210804e043dc4000c080031308003d700f0fd00240390e401b0080280d0bc34c812e0a1c680040199cc800980803191084aa8823e307e0c0134021934020e446598005c08011810117b0800a061e540020081624f001fdc801c08002838585f480ae080b7d10015d8801208233fb00042c8002080d4ab008240804c4aa67800d4080004304f900804e020cec00a8022e44000c4d51fc003a08014d50024d8800608026ef053454804407efbc003c099042300001c8042043ca8007e89d79c000a05d28800120800125d1547cc0080800a13010504813608018ad0c47e880200801cc903d418831e2c368402d4080064916032c80860800a9f26984881bc1c8fa0001c080006b080020b04e13900183e3358000808e11f300003880647a72a0001246f08c001841b5b4000e082db650001708010069b100078,
  0x7229c00100800509003c0c80360b1c9000623db54400520800e5701387880960a88b7700000c80326d944801cc0809c4900210084ac080038f01ad988024081ab9f0001608004265e48001a08154d5000efc803a554bb000b608008338c141c800a01ef30001e08008dd00efdc8072085e8730002708038082e02b0002208036099e5c0072083c4d9000470801e081a73700052c821a08001f708006b9008521000808060790033508036080bf3300a9048082080033b056e20803008012470b40008036080011500d82480120800029145950808a080179f003804808604fa3000f4082a137000198822a04c47400c01ad034026ad5c5c0006c080015d080017500c5f9005408007517739c0802e080266505fd0c80140804c73019564803c0800d3f26767c800a330bd0005c1c9e5800160800595016e9c80121faf8800c6080037186228480320818757000208804611f1fc00a20800d010f8e9880260b110c0078,
  0x266eb4001c0803e0506681c80142493940052d64a3000b0083d33f000050802a08029ed0033348034516d2c002608234c70003f8810606d56c02880800c0b002574800cc476ac00604c6d64001413c14400ae0358d000d2ca4c74000a08e378f0000188032b5366c0006304238000a0806227012f0c80447ece9c000c04dfbc00162c03e8001448b800009c080030100fd18800c0554b0005209b7f5d00000c8006985e0000200801e7108e940802208033830720cc80600804d0f00210c813a080103f00275880b201beac00320820ec90005808448080274d007470803808000a70800463039e81004e4b7dd4003408002a1c390fc800e0428e00006b1abf4025208018d700133080100f5070001429a088002e08001d337e114802c71b3c400c408061cd00137480c8080349700058c80045de3ac00240459fc0098,
  0x1f8a58003a54dcec0450084570d0003e4801a6cabb0000a2c93f4000e080ed650010608072081013300151c8066080014b0770b0805401df9800227d5ac4000e0819f7f000358801613809c00322400c800466455ac003608030bf008be08048567b1000660824421000174804403a354003a0800a1f0033488042080933b00b46c806e13ff28052e06b774005a080476f00e0d8801e08012c11d8e04803645b4d0000611b99400de04db58001e1dcc2c00a66f006000c808011a7005a108180021830004e08004070075bc800a080079d085020802a0afd1c003c0811c5d00153c803035cf6400e40800449037944800c080394104185c80360806a4b000e588030099b7e7000018800cb55990004401fad8000a0807195000234802008313c30001dc802826a18c004e4982b804921cf16400120ab3600086,
  0x802965023d6c804a080a387000358800408013c301be1080b63f247c00be08fc7ed00001880d80346980002082244b000c2c80e201bf9000d80801b8301e2408008080269f0f2c908012080112d001fcc80789045d4008a6906f8000a0800083080019113f465007a5b3d8000180803b89029710800602038c006c080002f10000437dacc5000a080eac70002b88096080994100273c80780843fe100005480b6aac99000f0025d5000a2080320900070482ee0800655087830804808009a3022b4080880800a1300fe10802a08004d51d5bcc807802a38401140803995001c14803c157bfc00381e81d40006085b7e9000190801e0813c7b00053c801808175a30009bc8072080b0cb009080806a09b17fb00000c80140800aa908e72c800a0802fab00e8b080147d7fe8004608029750dbef4802c0b7bb4000605d6c8003a811efc00f204c700001008013452012a0828808033c103f210827208003f52d0a9c808a,
  0x60c098004e080014b0cd45c80408cd06c0030080017b0d58f4803208016130015b88016a6b3cc001208037a903e418800241d66400120ba4f0001c08023dd06ba1881b03ba3a800364e54fc015c080218500176481200801583001eb4828e08045ef041aa8802c053fe000662b2c940030080690b00ee3c80ba080f607005a80803c41c9d8002428d840004608009fd002c4c804a06d9a00028287bb0009e08382090000bc80240802947004424809a08005ab379ab8813408000d301649080180f2b00006c68e8c8000608032ad0041fc810e08359dd000200800408021e90536e880c801acc800340800ed5180000800614067c003c04338c0054028fbc017a088eb3d00012081d61204fc02a408025f70164ac80de080009d05e0b0803c080420700052880320800b6f007544801e029f68001e37f334004808597af0001c4801003303c0060,
  0xcf87f00002097724007c0442a400200800139080082100e2f5005e08d46150000188038080220303dc48803a0802089000abc830e080014b030cc88334c5c1f0000801c820006a59208c00180803e090170f4800e0806e95000ac0802a8c2bbc00f608005b3006400802202979c01b208136c90009e88078080368f0005a88064080d43b000ba0800608000b3080038b02c1e5000e0af1df3000008804c080acab0016e0807209de9c00b008087a10004ac807e0800bcf2e9820801c080037768b21881560801f750035348030080049307ae14800e08035d5001fc0800c4e1168008a080131900820c800a026a000062080103f00161c804e17f420051406eaa8003c04da00003808a29000244770980030080034708007130070790070080029305e4e8812008016db0011b8802a080327501433480f0048e04000805a8ec0090081235b0001348096049178003002735800180800f250160e88060,
  0x1d973c0044080238f0045148028080178d00129c805008005f30047fc802467d4ac0028075bf400d2bb2870001a0c713c00280800e5900747c809e058eb000dc5ccb98009c080184d000c60817c08a5a510000b8806004da08003c6136900016070674003c0800e4b00170480260580c000041e9438004408010f10107308010318ed000329a84c4003c1871ec002a0361a0000c080121d001bc8805a0827b6f00072480a208007e1085e7082080803745004bc0831e080fcb50008f4815c08001c9018eac807a0857ad900005880420805ffb0003448054c84e4400be08012530050108026761ccc002208007ed0158a0811643a1bc004204c9100024080033b1305e88030024aa80010100368007e6d9f7400540800641040e3c801a0805b87001690803008082cf011d70802408017772998d880ba080135d009a1c809a080007f08001010e85010018,
  0x8006a305f89080780800a5702b90080580800e57005af080f236689c024408018b3000ef480620800035080077304eb61001651d1f4002688a1f8001607539c009c080062b007494807e51d9f80014081b1810007608030080058f00304080ac0833ddf0000a88132080051700de6c82e40800509005b04800a4783f8004a921f8c003a089fdd3000060801402fbd800c60800377415b0480220804d8d004ff8800603206400545bbbc4001a06e140001c0808ba3000198801e0ce1cc0056d4e7600036098af40006041468000a0600840036770c58001a080861700908c82bc0989ac0338080022d110e94804608027c5000a80801e087f16300015c800208760eb000140807043b1200006080012504ee6480243394d40036a408e00050d29700004002b08001c4b243a8003c08002c5027280800408001a34a0dd880ea65139c0030,
  0x8008ef0039d8803008036b90435a8810804ad4802b8080020b08003770070f9042608bd05f00009c818c14ba1c00360800b2d074958804e0800bb705b464802621c40000185184d0001c08005d5930378800e08001010180948046103710001403a508002408f98000520798540026082022b000eb0800a03915c0012a99ba8002a08007f700db24806e0809f230001b880480809851000538802401b0b0007e21bd040036080d7ad0043e880fa085294b000204814608141ad00209881c601f53c013a08006bb002ee880de66ed940018b129ec0006ce4590027008000a32bdfb08154a26828007205aad40002083b02f000700804ca2cee80020019e980010339978002008055790002a88048080013d00bf3880460803eef01adfc806c080024b0800335038b45000c0801afb0020648024b0337c002a0916e0004e08162ef00246c800c08cff5b00003c803e,
  0x194a4c00b401a02c01cc05292c01d00978d4d00001c803603ae8800b8080089fce08c88026080dc7500035c800a08016af002f58803e88051c005801ded4002c89fc3c00ee0801105013db880620800eed405254800a079680000208029a100b54c801e083b26100004080460a5ad400981c9334004208271f300050080460801e6d04c4dc811a0800065080008b374f41020a080a52b00041481fe080065b0b2ad083060800de707346480d4080b105002b84801801fe1c003608f53ad0000208004080078b003bb880a8080004709ba78802c0895dc50000b08012080035905bd8c80061c4200002e083e179000624807e082574d000bb880aa080605f01d8e4803008005518cc1dc800608002a500c118800408dd20005c08000654d0968801208037f100140c8072107da00060080049d0a9120802829ff10008c0800e9500dd0880601d3588005a08086a700137c802425edc40004d0a7e4004e,
  0x808cdd0007ec8024080232f00b2d48018080069d01a8d480620805ca70056a880062379940028084e1bb0000fc8056083de61000080807c01cff8000e08002bd01508c800a4d6e38005a0dcf740048081d98d00014480246e15f40054028b2400bc0800fa3081c1c810c01ea14004a080e3d1004000844a08423a90002fc82644a6a740078044f24000a08168df00246080380805fc5000410800a01fdc4003608acd2100009080120437dc00300800dcd12a674801408011d70011bc807608003df08006bb004ea900c00801241003138801808a703b00001881764ce50c00a21ce2d800480800397271f4880701827a8001206e2ec00600800edb00441c802c31ae640070080002967a49c800e08002bd006610805e08080a5000684811a100003d0dcb60815e08000a307c94c803a08000c727255081640a1380300000880100807dfb002bf880ec080025f08183080a001d790005a02c9340014,
  0x8e1dc1000060803608000e90dca4c800e0e2aa8001c5c8aa0000208001f7080024b0149bd0058053d540012233e68003c080006721da70800209b03c001c0809ac30001ec802c99035c007e2ca64000e8080076110dd3083d808000ad056ac080ea04209c00de0802dc7000870809605085c006211f9c000c01dfec000b81d39100044021a28001e0800095080017b0699dd01246ddcac008630b378004203acac0030cf977c0052b1f750007808086b3008640800e093924f00002c80180a1c240028160aac00080805747002a4480160b39b8006008055d901c6f8806808033c1001d08804208029e9043ce481aa08003ad006a0083d004ae20008606f86c001c0512f40042678df800b4029fd000d4080345502dc0881fc0fca5001761845a4000c4d9a4400540606dc000a0600f00006,
  0x93b4ed00002c807c0e943c018e1c0d1800a208054a9017fbc809403348c003e04891000ac08011c510c9c8800e4b9f440070069834002a0243780066081095d002a0c8006080243d000a50804a081646b0025f4804c08001190d8e64803e0a5e48001002e638019a080033d7b068c8124785d0c036e080016f1b3bb081cca696980110023a2800fc0805c0f001d8080349df7280024082bce5000c3080320803cc7007c248030080019108003f103dead0042cf94e800580800d85001f08800c08667a90002408008403f900052a96cd4005408008ad00336c801e0800745032598801a0860dbd00003480247cf63c00c60636e00018021f10001c080065b0098588066080068302f67c81be13c6f0022003099001dc10f46801141c50b000d803692001924e1d5c00460801669066750803002ab7000121599cc0006,
  0x8021af010890802a0616d4006e082d78d000280806c080269b0689c88016080049300873c80140888b0b0000dc801e080005343b4a8819c24e6a000a80860e770000f080d22ab91c0044082436b000374800a4bd5300014134588001819feb800160800c6d00177c806c01acc4001a1c42400126081e1430018dc83b23fe6d0016e7e7284017001d9e40114083dfd30000c480102096640026080179f125440804e39484c00220804f85008d6080328d64b4007608016ed1f2f90801e080062b003abc80b69e76f8002e080009d9f6c6c80c277efd8004e01e88c004808ad1c0010080b3270001a4802a08000e908002cf0b81e9000c08264130004508032054a0c004c080016f20e4dc813a08020630034a0806408013c3000be882fc020360002e092afc004e39e2f8003e080121f0073c481de0246900014100768002820fb680056,
  0x27c740072099ba800b211abac0030024d44002c08516b90000ac80240800649d881ac8004364e0c0078357504006e028510004c0801c9902ba58801806f8e800de08002ab01b66c815e092f14900001084360843fc005059170400280800a6f0456e48014116914001e04ab90001c0800755005b6880027e691c001c030174001e08001cf08005950187e1002c15c4880040172b7800f209a10af0000148004080201b0064d4810a02f0f8001808020a1024988803a080124103ae2480300bbc74006627a3980240043368007e172fd400a408001e7080042d00829501ba0800b51097a408258b5743000c20801d23000cac800a628bd800080801dd7001c788012071cb4004e059f1800240801b3101a96080220805e3900f1ec80784b94ec00680828745000224803008151330013c4803a205728012608004635117948006,
  0x80295d098344802a0fa3c000040802479004db88012080004f03acbc801285da90026a23084403da0d1f68001c0800a61057390801e0801c4b00aaf48014211da4006a54a0c8000217e724003c19387c00120c03b8004c022d400060052080000c080961f001cc8803c118d10004ea143fc003e0800257959f18802803961800140805fd5001a20800a4f938c0116179120000c047bd801d40800c91003ca0800a080188f1a3e5c8048090dd770000248008066bfc005e01c650005a0643bc00084af48c03d221f81802da0801f9d00b4b480080cf22c00040ff324005a079c0800060801945018834801818212401200827af900012c803208000bf3515d8805208041f9003fe48008126a2400a201e8b0013808007cfc7bbc08060080010f49ac0080040802b6f0213d88060084de030000788026,
  0x8060370056ac80021c16c00054080189b007a48800c08103e5000c8080301fe920000a1cabd400840804ec10014dc806e183d78000c74afb0002e080184301025480740800b03019bec800a0832fa70000d880500811d8002e08013070299dc800808008ef06469c8006041f2000120800dc70013ac806c08015910106e4806c0801091046e5c800a0286f8002a07a454001e0800985033798803604974c00380800eef08b7a48048080431f0094dc822e070c6001601570e000488309d0000808002ab412a00800a31f4dc00b40730ec0006094ff800540809b350076b0808c01cc180016080025148e94c8008080251901641480160522f000440212a8014a0999dc017a081b01f0001408216032ef40004dc7d24002c080afb7000fd480162be1080056253244001662c670003008000ad02c790803608002d700d98c8068,
  0x5b5dc8008602db6c01fc080003b080006d03d02d000e080914500b2b8803601f31c00160d6dd000fc08011ef0011e88024295e90000c08059e900043880aa08e4a4001208005810041e0801008003732dfd8080bc080025f01a878801e081b0770002148010092ed4700000c804808001e703bb14801e0812a850010e0819a0551a400840a063c013808007c306c79483d80801ca300d18480540800209010154800a08018d101ea9880f621f50400ba08008ef0844c8806808022090ef1f8806a080217d01e864811637f298002808001e701eb88801e080034701c5548042081c96d000678800201e62c00120404e0002408296770009b880040800119066ff0804808010c9048a8080146404d8004008008e100f7c8802408012370591f080cc0f0378003208003d105f6fc804c0800e09004e84806e05b5e0008e0a9597500000c81fe17d168042629dec4029a01e708006c0803dc101ca108036,
  0x8005990ef6a0803208000ad08000d32f1675002a080336b001528870e08a533500002c8006158a8000b80801327001170801a7eedc4003601cc10002e4c5e1c005a0a62600036059a8400183213fc002615b0a8008232f064005a080016701eb40802008306c1000080804807ba90000a08000c773059c80066449700032081a16b001324802808000670267b4808406204c00a80800a3d03618c80c2048d4001f24188ac002e080001d080023395df01003c02425800180800829005b3882280838c2700058880e6080a87d0019ac8028142e3c005408010fd0101348038292d9c007208006650b7670805a35761c000c08091510004c4801608516cd00013880ba080017b024084800c0800a9900b004802a024738000c09390000240800b8d173ec88014084216d000050801c023b3800ce086784100013c811408050b70377bc83820802e93002e5080501443700064,
  0x800aa9c2e5b480900800a9f01362c81880cb764023208004271026c080144ba7c8002e07bef4016a14fd9800dc08006bb0b5d10803e080848b00884c806c0800955010dec82140800ce3001e548164080da3f0002b4805208003133304c880180861a80032080621d0120c4806a08011fb0041a08072080074b27375c8008082f9ff0001648024049b440096080771b009d48802a158b3c00540fecbc000a08058a3021af8801203e484001272f7e000300813913000240803808008a50268d0810008026cb0a05f082ac08016d906fe588024040a1000980800043055400813e08047b100094c82520802e0702fce0807c8aae1800480480a800360801e4d06675c801e982e3000420800f670014dc81d0082d707000094800a080d8370001f8800e08129c70001dc801001beac0008102c7c00340808c5d001b24801208002651589a0809c1ab3f8001a639604001808000e90184f48052,
  0xef09c0036561458000408040310076b08090080037301b09080e6080097117ce948100081082300018c809808031190052e4801e088f423000028802a1b284c005210992000720800641017d6c8066080827b00e3d0800e08074890023bc805a0800067080015b0252a100c4080006b8202a88246b4aa4c00420800a6106e418802408000e30a2180801e086810d000114806c2d39240062080c7d5000de880a008030790062e8800e4e631400240801feb0015a4800c080f99d00511c807e08011ef001550804c080100300616880da04fdb4006c3364cc00ea08048470041f8800a927984067a0811fe30001308046080151100840c80023e5220006c080041bae76b8802e080f373001f748020062f5c00a008003731c17cc800c0386ac003c6527340006080154912f870805a0813d8300015c800e29f8400052071c1c000e0801e490447808022af0a1c010a08001250135b8800a080026b01fbcc8060,
  0x80052700d408801602120400485f0acc007415780401c008038350009e4866208018c100826080062a586c003c0803cb500068c804008006470253bc80421a8638000e3ca034003c0801b250f31ac80100814669000d1480e6080465d00e4f880360804fcf00144480ee1bce700018052020000e080028d00e824800a08000972715908018080f521001b00801e08000a304b87c800c0a8bad500000c8078cafb9c001808017f30018cc802a133a5800207f2ae80066190cdc0012088691d0000388048080063d006578801e0e58c4004e080107b03d06080580800cc71a22f080660800241080027700f3e501e20434600346105b64021897120402160861027000098805208000df080013301265500125e04d00050080191b003bf0803420f1a80042080692900210c807ab9db30001c080015100ddb8800e0817c8f00013c8046162b10001808070e5002160801a0804e35000be48024,
  0x80015b00fbcc849204b5c80030149cd8002e081799f0017dc80900800853313e8480ba0805713002fe88042080007104167c801201db2000ae22c76400201198040004657aa4003e08022b706fe00800cba7ec800940802eb10012c0804e232dac000c230e740018080029301bf3c807421de8c004e081844500267880646c2490003c0805cc9000918802c0559c000660847dad00004c80402a291c01a60800b2d023668801203f29c0004080295d002cf480ba080c9b50073088084081854d00078083f00c4da0012c0801a511a4df8801a4404d4000a082b11d00090080080bb910001e0804a6b01204c801c080234502e824818608005d55ea3d0800e809b6c00f081b68400a808092bf00cc4480b2080048b189fc080327d3d7c002a08d5cdd00006880340c5be000183f4770000e0803f6502c4bc808a080e16100604080360800bb90e3d048006,
  0x34e11400c0033e7c006208001f300f4908064080a6d500274880420800f59011fdc800208003d7027a60802a1524a40066080006b0800071097f01006a0801b23000a8c804a38a5380018312ae800240210e000400800035080016f06ace10002080010f08002f9023475005e9fcde0003008002b30b7a80806c08002576303a88018080c7630003788024ca57b000260201f4009c0c1317100000480be06a41000fe0807a9f010aec80780211cc0204080bb4f000c04801c02d4bc021e09564801f8909ec80034080010f0bc25080e40c9d68007e0875515000054806c1fdf94000697a4d8004808001fd05b8d88050b6d2a8002808231bf000078801207149c002c03502c0034a5306c001a0802c35000d70809408016c3008ad8806e0802c09007844815605578000484671d0011a5365ac0006080048118bc30806605c32c001c17030401b8,
  0x646f8000c08005cb22dee0801e03ca8c004e08005cf00b8c88084080e747005dc0803208018370cd0dc80d0131db4003c08004fd005f7c819a9fd9300024097258001c08028750047108020082a23f000110801c0bae5800262164fc00285c7c54010e080045d00c4e0801408018fd00ea88801601b174003e080202d0ccf50804e16a72c006c04144c0340086102d0000e4819208052ab0006a881c808258a300016880445270e0003676d4bc000c0d916c002e2e3b000048080004f096ed080740800fef008c4880160805ba300657c80480802f0b00ed0c808a080098f0034f8806c0f5ee000540800abd22ffc880020482d400123bcbf0000601b4240048172d0c0066056378002a6c11d400220800599d78650807a0802aeb000b2c848a08043250370688008080017f114608800a0800c5b0013ec809eaeb878007210000251d5dfc8208,
  0x801529000ff882e8306c38005e1140240030571c8c0002080175d01d558800a0f5a5400420801343027ed08036080a3c700eacc80120e8260001e085302700003c8012027c00006050994000140207e8001206a97c001c13cf2c0014081b20f0016e480a20806b230026f0812a0800da30012fc81520801609015da8800403d35000d808046a900426080aa08029870015dc805e0800949008f1081143ca4b8005c02f030000a0556a4001e0587a0003208186a300044c830c03de14000a080398300cd50801e08039bb001284805418992400320adb78001c459510001232e614008c09109f30000148072910df001865d8a8c0040080195100bfac80320802441023240838a0c8a440010080d45f000d5c801e6a0ef000ea0803f0b0015fc801e081cf010000c0805608007cd10499c8070080008307b3e4800c080bc770002648072,
  0x8003770272d4801208a30850000c880300802a250005d8800408001eb73314080b42d3858001e080015105bbb4806c0f4d1c0188a1b5ec00dc05705400e404c914001402cc2c007004b114002408049ab034524803e0806aa30058e8804e08092ab00070480c408000f101b7148042080023308003df0111c102fc2c5028001007a3280044082a0f70000e0808e46404c007a080035f00461080ca08005950b36f4800e045320009c0806fbb0008a88036272a740060080091d0525c4829e58dc40000e16fd24008809a1c4004a08003f1080056500ce8100a0145ec0001a06f4e4000608001d312f200800a08710b90000b4803668898000089b60500006080050b08f3248046311fe8005c1f2b60002808002870ee890802a0405b400140800e3b0298dc85ce54c8e8000c06afe0003608014b7000c24805608019ed024838801e083850700058c80ea,
  0xd2e68c019c080026b03bb74806c080010d0a008c818e08031d503d408802a533edc005e08079b10001f88030089e0ad0000188006388aac00b62014d0001e0800a93180b14801e080a88f005f7880340800be9095250801404c1d8011a085555900004481e43003e4028a0800b5d0b3de880c0090448001e080546b0002e480a0029acc0018354264004e04a130002a08006a1005cdc802c08000e908001af08a07500180807c1900838c80580800a8527c1bc80a2080006d6bc3408038081716d0009d08042086618d0000f480302bae4c00a078c3e4007e12c150002408017cb006e588230081140b003c388112031df40006085fc1d0000488012082e9430004a480980294bc001208116590003e0827c7a8178029a08023e30014d480d00800e5907629c808002d4c4001c080189d13abec801e08017e1001920802a23d00c002a030588010a08133c700425c8018a0276c00b4,
  0x8038c9000be0803c390aa8002a103594001c08005d50f7a1c808c0800b890083cc800a0249f00030083bbbb0000908036100006d5b8cfc8026788ae800342948d0014019cab00076213b94000803ea0400526a7bb0001e0a5e4c002a055e0000d40800dc9003568807c08000671a00a0819e08001f708e17c81c208001b108003cb026e2100e60803085000c7c8076080085310f9c8808c0801915000910807c08d60750000488222034a94002608000c105f278803c080c4a50001f080dc45d758009208000890e857480e2083d0eb000690800204187c00480800283006904801e1456a0008a037694001003b0dc00206718e401120800095031ba8800e05971403420f5d28003a1ad54c00200803055007bf480b4088392f0000d4801c08010e711e7348036080099b010878801208004bd012474805a080c1ff002a9080f60332f4008608406b7000058808a,
  0x889f7500014880161608840060086ba6d0000b4809808487400420802eb10006f881961d304c004a080048b0108e8801ed0427c002408005cb04b59c801002a42c00300c216c00420800943009300801e083f85300009c8044080149f0ce62481a208054fd0008e8808c1f05e00174530848006008025b100e828800a0807c69014c648018aad3b40020080010108002c5035a7d002808666e500006c801e0800071080009d50c08900f80803d3704d0c8802e08000df01655480487029840026080095f0c3400825c06337800420800f3100237c80680a1884003aa70580001e11e374005421fb1c00188fac54007a0801f7b02dfc8804e51e33c000c0860e4700026c807c083a5dd000174810a080088307b4a8804008000b301ff98810a16b46c0340080bb430001d4803c5f781c00c80b97dc02ee080022d075ac080109bc5e0000c08001f301a838800e5ba8940006,
  0x800c410155a880f62cd6dc01aa0800bf501989881421bfe6400021379c0004608001150c0c0c801806e36400660fe178000c682020004e08009d90369fc80c8083270500010480700802bf900051c81b8082eea100025c806c2c338c00cc1a4a0c02ec03dbcc00921094f8000a039da400a408047890004e48034777a740266080654b01d9c880421ec62c008208550a30000608006081fe8b0003fc80200281b4001c0804d59023fdc80120864e11000048807808002a506d54880ba04a46c002c4461ac005a08002770061d8806408006790033c0802c0800151047f4880420809acf00b27c802208004b1589b6080f603edcc0056199978005a082960b0000d4804c087ceeb00003c81f40dc4ec013008070a5002f4c80360800b51002fe8809208002dd2cad0c847807023c00020804165001090800c1d9768004e0886e400229250080008,
  0xb802800061920d4006005860c003a332e38003c0801e3d001b00804e080026900b5a4802654a05800360f322c0006097dec9000020806008002f5011420803631931c00180754b40078da3c8c016003ec1c023a0862df1000060837a021eec000a08006a317a108800804b7b8009c0804f630370d080462e05e4003609ccd800260800af1157b4c801208000430800527041f090082080048b25b03c801401ba5400060803a130008f083a60802a13000c3c800e08010870083f880a6c6cedc002008019a90019b4801c0522cc000e0805ba300afa880520a144ed00000c801a0e96b000d60803bcb0006e4829c0d67d400160801f510084008044604918000c080b0ed0084208022081f8ef00009c80f208032ed00e3a880660802a4f000754800a60cfa800300800277015e288008087448b000088801e080affd00c4b48004662a3c008a01c4d00044,
  0x1e7d8036a08049730005348002020440008408005fb442be8802805e488000811ae180012080132d14f33c80660ab7e8002269e67c005a0543900092080467f02ac74801208005d52ef4f880700800a7f0e57b8800e08011054265a480760444c0004e0806e7b000b7c801e7b62b8003208a10e90000648066,
]

theorem S0 : RSFrame.seg 52999974000000 52999974997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000101551504010555514554400554510101455450555450555554514415554515554415514115555555515555555515515555555554515555554555555554555540555510554455555555551515515555555555515555555515555555555555555555555555555555555555555555515555555555555555551555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999973991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52999974000000 52999975000000 52999974997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000101551504010555514554400554510101455450555450555554514415554515554415514115555555515555555515515555555554515555554555555554555540555510554455555555551515515555555555515555555515555555555555555555555555555555555555555555515555555555555555551555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999974 * 1000000 ≤ n → n < 52999975 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999974000000 52999973991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999974 <= b) (hhi : b < 52999975) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999974 52999975 RSData.cov b hb hlo hhi
