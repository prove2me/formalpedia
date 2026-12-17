-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065482
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:06.208488+00:00
-- url     : https://prove2.me/submissions/4ead16f2-158c-401d-a539-d300bf3dd5f0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065482. Every even n in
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
  0x8001c90094c880246edb40009008000bf02dc60803c4aff580002040264001208006f100290080f608018e501ab4c803480558400020809ca30014a88048064d3800783d4138002807eca800860801e6d0019c480160e466000200808153005ba0801208327bb000334807808005930047a484aa0885880420080f2930002f880580800a3d1186c8803801cdc800586be0380056080365308219c800a08051a30002b880540565800012080051b023ba480200805215018224804e2e568000340801367141858803c08002ab72c66080426cd4c4000e25c30000340807a590140b8803008025070006d88050260b48004c080149f00ab0080245ccf28001208045d9000774800808005170274fc801208729b50000e08022081df450000e4800608005fb00dd708036149a84003208072d9001c4080340f1f38006c08d60000260808e2500823c8040085b44d0000fc961e,
  0x80021d080024100870d000808072710150a480180805507028d3c8004080c1970001ec800208e1ac7000050804814e940003c09a59800300801ef7018538801608013bb000c848048080074f08f57480240800cb300189c807243b900017634ef44034231ac3000d80d90a0001008001070800139029ac1006872a250004626b76400364776780114080175d04dd90807a734aec004e0800be90046408072080cfd100190480ee0dcc80008c31dff80040026988000e01b59c00064844c0000608007db0036ec808208089390002d0800e071bf4006408238210006fc800682c44000ae08286e1000204804e4c018800da01e80c00f401e2dc01140b99c404c80854a57000354800608001390a1fb880360229a4000e08049190003a0801808014d5000ef0800c0806c83005a08803c1a8520001834e7d0009c0805f35003fb88004105b100054,
  0x8004e100bd1080286608a001160809739000ed4800a0ff12000140804bf1015448804814a2a80016080370101bdec801ad9a5b8000408024df0798c0807408025cd05d74880de05137400160800295080cd08002351c1400d608000c108000df0b55c1021c0800c5f00193881860ab30c00a497aca4003c080127d0546ec822c08046e50168cc802a08000490537f080201bb6300006081c4950003448066080025714e0d880180e34f80046047b1401ee450d600078080026b09289080d8070840002e0800be92c345480020800293005720801c08002410395588012080a53b0007ec806e0893df7000038801008a67ff0000188026080220f009e2c8016080856f00147081200804fa901f6b0804202af9c021e0816d17000b9083700800eed005eb080183846000042081606900201c81ce08375e5000120807408063ef006a88800c028d2000580800419005070802c071b7800d008e78801ce,
  0x8000893516f080c06c42f0043e0800a754238ac803616ac580026080008908001eb031aed005873dc4c004a08001c90800923008e7900068eb16c0004080015b00ef7c805008400570000a480300622b4002804ec3c00fe08000c12459a8802808009890af368806008018850009d88026105ae4006a019d28008608020a1011f248004949c5c014a01e2a000e6080044351037c801e080481d001178802a080038b85b274801e08001fd008758803c080025106cd10800a0800ce5008d3c80ba081ea4300007880b6080ce7d0003f4802a08019a91bc2c880300800e9b0d6028801208006a3007684801808124cf0004fc807c08000250c5acc84f81a609400143d393401801b8ee4000408001a501413c800e08737bd0000e080100820f2700024080180800083080022d13a2b1009e0801bf700148c807c06d92c002c19ee8c002e080bbcf000288800e080637d01aac4804c01a40c012c180384000e0800745319d008048,
  0x260b6001ec08000bf080013d491969013204c814011a0801d63000f5080700800b930028b0804208001910800469013b2500ae02ca9000023943ac009a090bd31000018803608055b70016d4806208015d7026bd8808216cb3c02b40d2b5c0076067890000ed1995c0096080998500f998804617ebcc003009f35fd00000c801a08008e189afe8806a089192100006c802c0800cc70453dc806405bd1c000c0a1b44001e08000e5080016101eb410008021eb0000408078e5007428805a0800223182574807810650c034a080202d003010807e2b7bf400b21893300086ac760c0078083bc402d00dd2e4006634ebc801e008016b5004c5880fa19be34002408000e9080014b17fbed00260b1aa000101fa340000608002690160448018080c293005f94800e080205f0009c8805208013d91bfd1480440801951000a94806a09ab64f00001880e008000fb0a2988805e0806a75000a44804e,
  0x8000ef0800607011775003a0804a1d01bb88801a0800a3d6eaf748028d97064005408004090c55a48060080a53500015c8078097398100000c81140800043036a74808c09a98400ac08531fd0001d4812015a3ec002a0800419004aa0815c080013d0a5078804a0800bcb218f1480b4576f74002808006d900462c80f60fe97000260800f670011d4801e080246b00fdd88004080183700bee080200637600078080016708e27080240417f80306080013706835c80f008042dd02dd6c800a08009e30bd9d880140848f4100034080ba2056fc0076083b5af00012080f20800a751c58a4826e0382e00186080099b0057b48050080118105a19480d20804729048d9080520800b47b2845c801e080015d00b2508006090933100003c801e08002ef788c28801e082f339000a14801e082c8910000f08018080022d1c4280801e0b24ac00260800dc7015308801c09f9c0005a0858cc000e5624b0005a78ef54015431ed74001a,
  0x806cf50048e880060ec1ac0064080146f000f2482a20d8aa00058152bb00062807b84001e08111fb00431081ea94eccc03064cad30004808055e7004080804e0800653003a448002080179f027520805808077e90003908002080483100040480180803263006a4c802a17a958008a04ac3c007e1084a800100801877012e58800208007f735881c801008645dd00002480660802b55000d9880860302e4033a0e7108004408004cf0132808018019c1000c6140924002208003131e918080780f921000260800edb6c27d4817a0801ead00127081680800097080023b02968101f20801a2300f404802e080009595cac0803212443c001e080ddfb0025a080060811327000d0c8016080025f029b6880122fac240026080121d005518804608022090a25c4801808059030013a48012080003b080043f092389004a0300f40006171f88002203bae400182c0e4400480800115048e7c808c,
  0x26010005a0839d5d00072c802a071ce8002609e6a4029208008153cc558806e08de8bd000014806408044170006cc804e0807cdb00c2e880141ed3f0000608009ef10c9dc80248e7254004608002f90be230806c0409f8000c08005a758bf60802a0808215000f6c8026b1e1800406055f8c021206f130003c08177df00048880160fadf4007a01b9880004088260d000150801e082534900009c802024f5cc0036080c8e3000628800a0848d63000054800e080420701a6d88006080810d001e7c80960800bb7009160802e1ceef4002a01ee70034e081ecb3000c84806808081590003c480340805d47000c24805491050c001408010bb4098dc807008e3a5900003c812e0802a1d00b2108196080011908006bb00eb45000c080153d34704c80320ed5080022076c74000620c808002a08000e308001390a6f7500141bb7c4002a080177b0568a88072030bcc00100804369014c648026,
  0xc0a2040096661b280024027f40000a0b1c84003c85383c00fe136da800340800b110196b08036100000d5d209480681cf7e4001c08001372e692c80180800eb16db444803c0801b6500609c80c80800089038bc4810208000e501322080527d2674000e0822f8b0000e080360808c5d00360486c008040210010cc80160808d710003a8801208000c70233348012080296905220080200809b9500e2408034080059300c94880b001a12801c29f68140004080072704182c800608007137e4b60800208008ef0ef5c48046080001f080004333e911001808082cf00c1e08018080022300b0d0800c08015bb0030488036190f44001e02487000260804b770004b4802801d0940008332c14005e0801ddb03ddb8803c0800ad948baf0804a60d78c00480800e5d029f2c80ac7e1974006c22626c00720809e53000498802c080016f03a940800a07f2cc0048080064d05ccc480540800c7304cf748012,
  0x80280d00d700801e0844d25000514800c08829eb00013c80a0082674900008480120803b2d0016f880c6082766100050484ce0800607a5cba08180040e60000c32fe680068080074f0bed08804204ae3c00360800b23023bd880060800df3719824801202cf78001c0800283007620801e08072d900f30c80620788e0001e080358f0540a480060803b230034d8801c081c28900042080560802da908eed480d629c418000c0811d650003f08006044ebc003e914a28001008002bd6ba1f88074082222500146080360817429000b1480160808617005d4881521496cc0016080685d007f088014080ebfd0011308028080d033000780803e086def500010c801e080041938c1f8804274d47c007006a89c00a808002e300f71480381a765c05ee1ebdb800240801c8b002d80802208246a9000174802603e210001c84a9c8002a0800419754374801208016eb10aac0800ca3e648007208196b700009c8008,
  0x117ce00016024c24000208779690000708018080032b2c80008040380880000c129798006c0801b4f0030f080ec080050b00d208801008092d7009ca8804adc30c4000c04aaec000c08013d9005d2c80120808eaf00037080122b450c00421976c8000a07836c001208028610012f080600800e711d3d3080420801da50010ec800e0e8db00018d837c000660808da700b90c80040236ac0048080475d014fdc8486080026b08b2f083bc0800f17000e988028083f49d0000a8802698abec001225e47800520800259170e2c800803334c002a08010870cccd08046094d1c0006080610f00f2b8800e02bc0400820803fdd01093880aa0803497036b44801c026a0c001828f92c0044171a1c0060957e54002a0810751000280808e18303c00448478bc01900803703010cd4808a02ed28005c02f5d00048080be7f0001a08030,
  0x856b270000448028068364020c6a15cc002e08032e907ea80806c0b67780006080f9370001448054094cbc00b40800c410193ec802008048ef000374807c049f2c00f21033300022a6488c0036081a6390000c0802a08002f901836c800808045d904d77c80725b3aa8001c0bb44004802b464000b6080187d002f74803c080014b08001eb01f7e5001e08004190066a080240277b8000ac6555c003c08002591c677c804e0213f00032080e7d7000664804603bdc000d484e2e800120808f1d00031c8010080064d0558248008312afc0048bde924000a071fa0024062976000720800295009e9480260800469a848d08048304ca00012d0904c00060801db7018d1080701358d00192054e64064a0800223495158802a0321140024b212f4000404e6e4003208e46590000108046080066501611c8056080071f0718b8803c,
  0x59d2c01ce080e90f000d608024080283f0b484880e40a52f0002208002410253d480306c46d4001408000970d802c83f0b72fa4022208001bb16e4608022080013901e984808402f184002a080210d02a3c08060080017f060780800e080205100a0ac801c08002b3011bd4819434208c007e08032f90005c880662790a4002e080018502c3a080d2081aef1001524803e185240004608001510d2474802a5fb1a0003001ab800018080092b4dfc708012080076d01b7d480928ef1c800f48bcda0000c1d41c8000e080016702bcc482200806467006924810494d20402ec03e5440036080c2e3004aa0800604dea400620803139016070800c0f94e80090080f80b0010e880b2080802300266480800803605000a3c80462f203800500800043080011554d9b900b408001390141e080780800f2934ce7080400802a5f00c810802410f60800680a0518d00000880d00802149014f88807a,
  0x6d19ec00545559d4000a08000530800277223411006e0800d1f3004c4818a08001b108001df0324c10138080074b43cbf0815e08003731bce0c80340800f7f002b148066080021d058aa0800878fe90001e08068ef00257c80280807ead00044480f232ab600022080143b0fad1c802008002ef615544802a01e33800420803023001214802e080247f00781882cc08000710800551027bf101ea08006f70044348036551250000e08dcd3f00001c8028080118d34c644800e0814f3b000838800c0806b95017bf0801208009a301181c805a0800565037838800c0803d3f04c840800a827784001a21bc180016081405900167480660800071501f008126080b66f000f24825206b130008c01fcb801cc080524503012080b408bc2c9000018800603738c0038080d9a90001948046586b90006c0800fd10f14b880140800be90435108006080013329fffc801e0804193000ce8804209dfb400cc309a04000a080526d00853880aed4ac540050,
  0x209e78005e0c62040006080ec7b0032a081f45d66c8034802c1c8014a086a2fb000064810602e66800145490a00046080a897000edc80027314d00010693930000c0800469a9d3e8804208009771dc3f480aa080dc31002f0080ac08011150324d8806cb792d001320806f11000ffc80141aa664000402d9fc007e080e4230006c08008024e3000100801c2d004cb080186745200024081ee770001c880060801f7511b9d4803c080bd1d003894800e092de8003c082ea7b000580810e08076c30008e485d65377e80246080c91f00127c80960808ef7000800800a02783400364b2b8000b00803541005620802e0800a75015aa4806c0294cc002003b0ec008a0fb858002221423c00122da9b0000e080854f003f948010080050903618c803008025430a0854801a089f200046087d6cb00006c803808090df0079048034080003b81588c8008,
  0x80002528c440802a13878c008408000b503216c84460802089008e288220080483d001908814c3abc800024823ef80058080028d07fc98807a6ac55c001c2e893c00020801b310012e880c60197840028082d8c90002ac804808081af000384800e080040903af108010080eadf00159080360805aef005de48026080051b0dc6e880280800137168af8807e037b6c00200803437002bfc800c2321cc0198080194900169480dc0d0494000808056830009a4803c1fa14c017e080011527355881e2c17df40190080b59900a31480960e2d5800080802e25001ce8801609dd54100000c802a0802ed3076ba88092088e67b0000dc8072822ac0004c0801069003a98811a08483b50000fc80f2a19bd000280333c0002608021e90020d4805a0800fbb00eb4080760800ae50017ac801408041ef00328c8040641ba4000e0801cc900f89080f6080065330cb8c8060613c94000449dc4c001a,
  0x8005e702df2880726a7adc00f4109404000c081c30300021c801e080092b0019c8800e0af0e4001c08001b71070c4804204a28000686b6d7000460b334c000c083323300006c804408007c900f3bc802a080686b002ff0802e080011504248c801208bb54d000030801e081de1900027c800208001a3013d308082086cd9700003c814c08007db00af1c80343d23b400241c4db4001808e4427000054808a0800a39001e6080aa0800427006f74811a080028d0bfd0880d008028df031ea88048066a68009c08001af91b2708302ce4c94005e058ad0000e0800abd0389bc806030c5cc014a16ab40003c0a632cd000008805e048a74003c080368f0024e4808c08bee2b00003481bc0804b25000a7c803093f9a4000418ea9c000e0813ccd001600802e0800edb002f34801a088770f000050800a0800b651ab13480665058f000421e25d4001ebef4d0000202a0440046,
  0x8f08c800020800eed00266c80120802fed02a2f08012591014000408015c50037748054080006dd1c0ac80540801a7d000e1c8066080241900154880240801645006360801e0800209172adc80ae8f63280024080000d08004433744c10048238fb0001a0800e1701af0c80063d115000245dac78005408004fd04b4008004081fe4f0014e8800c080122300546080440800851044ba8800675d04c004e084bcbf00031081060804c4b00060c805008056d50118cc822052dfc405100802a970049bc802c136c840004080064d038fc480263bc2480004b002b0001408155d5001c888012080105100b68c80061887e80070029fb8001408099290001908052080c46100084c8020080161b00572c803a0804ac5041b08800c0c70200056826324002a0ff7a0002a08010af00185c803c030eb401bc0800e090ca83480c4af2d74001a074c2002be04e4fc004608002dd0271088350,
  0x800955877c208056085bf070002748034080006120e6bc803c08391bd000474802ac441c0004408007cf056108807208000830c43b4834c08006df154614814608053f5002630802e6c5d54006e16fc8800e8108fa801a483bfe001dc08025970012b88078082662d0002d8802a08003b900977c8046080003d08000531d2f69002c0800463004780808a0784e40082081ebed00181880240827059000f6080060809ff50007a4801a1f586000280802dc7000690801408159b30001b8801208000830689a4801602d34800180aed980006a4d15c01a40803dbb003f84802a08000592418c08078995a3000f8080023300a0a0812008000ef06ad2081120804a570004d483325b281802a61d339c002a0801ddb005de8803c021e80003c080037338f158802a080b8d500020c80700804bbb000aec808ac198c0001e02988c00301946640018023934000608008cb143e088012195f0c0036,
  0x800755003b8480300278240174024eec002212c738003c6d1f10001a3e40ec001c2a49d400140807b5f0105c480c00814a4f00100c80100bf52c00080802c390265cc803601f2e00070024000000e0804a89004c24807803237400a69f71e8007208031ff011d0c80cc287c1c008008006a300ce2c80b8829e54022aa80f580048a74dd80028081f555000078805c520270000c09dfd8007c4e27c0002a02259c00360543000060074040002a18acd40096081e67f0000c0812e0b683400d208002ab1b98c0803624f4f4006a0800407030180806c08002090d1d488026080460302245c80a20801dc50012088402080134f0924ec8006080877f00441880d608016cf006e04800c2d57e4001e08009f513dd7880540d49a0003c0806f1f00bf58800808c84cb000098804e65f02c00702804dc001e,
  0x80010f325dac800c0c0a5c000c15f354004a0211280034080006b08001c90fc03101700800e952db6b081a408004a300d4d880ae080adf30007dc8030080003b0e8a6c8186080463900fc8080640804e37003408802c0f36a0003ac731f40008077614004008005ad0042e4808a08e45d100001880a808001af08001f30707890050c6ed28028c18144000386cfdd000540804897006c88804201af740052b19900001e080052901647c802c08040a9001e94800a01d298003608071cb000b648086113ba0001c0802683008b3881d40813a81000900811a087572b0001a4831a0d9ec80004080023b0891308048032a00006601de74001a088a28100010080060804c79004f1c806c134b6400064368100004ca8c18009e0b8de400540804937000fd481e4030024004a08032e9000f98807603b1b400120813a990005e8806e183c5c000c0829e090002448018,
  0x8d228001aa334e4008a0800bcf003220802a65ee7c001e0808a23001870801e3286cc000608021a1000f2880580802669026e688050080012508001bb025d19013c080011b051b40801e026e2c00e4080081500627c810e2311e000ba082499500098480500800b5d0057ac806a02f0e8015c08000130c0d80820a09e8a2900000c806208450530002788042083649f000464801608a0637000078801408048550052d0801e032564000a0ceb80004a0c008c00601205d4000a536178000e08012df011d1c809c04cf04006c080817f006a3c817408017b904e1c480e805736c0138082308100125481ca06e150000c0c4e0800400805a5b00e6e8805c975860016236d1a401a223e42800020805d950093a4807c08018e500636c800e16f9c0003a30deb4006e08114df000230806c08017f500a62880ac0801583008340806208341d50005cc803c145aa40034,
  0x805d4f0012788038cdbb4800f6222ae400760800a8b0044a0802408003d702a588808408000670cd9b0800808342230008808084083b9230003e8809a080386500087c807e0262c800bc056ff00010081ce89000510800808017ff001b2080660807825006b7480640802dc5007f2c80e00b70db7000004803cc63f74005e08b3980044080a17500041080f40845ea1000048802411c6a0007a0802e93003c44838e0800107080016f05d6f1008c323668029e080021d01f77c80080802d89036d6c801c02f91c001408005930175cc804c080121d265314808029879c0030726d0c001e0b0b580004128fd00054048e580354080022d080028702c101000205bd44000a2679a80026080025f0099d4800408004ff02dabc8006080071f0404e8800e08044c9000dc4803c08089ef003efc80ba0c5f80016011b740036e01b79c01124137c000363674ac006008031d500069c8036,
  0x8002233f73c08028080ceb7000a50806c08016f7163b48808c398980006a054a14015c02facc012e03d3b800cc080402100040080520801a930419c4801e0800061080037703c96100983cbcb0000a080391d0009848050080313902774c8012086ecd7000118803404d4f001ce01b29400740ebab4003c08000fb00efec828002fae400680800529134a7c829e5a6738002608006d90f196c8082090ca5d00001880240c40b0002a0800053031d948002023d58004c0800935772aa080fc08009a3babd7880320800cf1286d9c800401b9240018083152f00044480541000017080002f4a91fd001a06f11000540804e1701ef58802a0a606c004e08004b100c718821002da280078081bf2900020880584b4ab8038408001fd41a1b0800c08004698ca348807a14b42c007803133c00dc0800e6b533fdc812e3effc000a00800b2d046b008012081ecaf000234801208002c50454988048,
  0x80340f002d38802e080035503e69480864441a0029a071efc00d008ac6330000248008085b1510000dc800a07a14800300fcbb800b41dd660011a08006f14e46d480080809127000a7c802e12d080001e08143cb00014480080e132c004e7f8de8006429fc70008c08001b7043cd88012dc31b40006086dcf7000098801c0aa1f0006e09d47400ca08007bb861ae0805608029ed006eb481ba2570400134020b48006408001613a02f0800e08567df000134822008001cf0da9ac82cc6087dc01f808051df0117048004080326f02106c802a01cfb0001826baa0000608002f58ecbcc801a08002aba9e520809a03b1cc003006b694002012559c003608072f5005c60803c59852800340802fe70837c080320806d730144c4800a080086903cf78804e0815d3700017481c20803c17007d8881b20279740012080079f0042e08012080881b00539c80de,
  0x8008dd0035c08016080015d0361d4801a231ee0005e0807bb3001404806003066c000e08000970e52288094080fb93004920802a08005ad02139c805c080079f0046c4802808023c90135e48036019ea8001e57ad7c0006080009506b6d0801a02e4b4001e080015d0506e0800a08001853ed654807a63ec1800100801127020388803276673c0034080443b02baac804a9f84c8027406543003ea08247a30001ec82d66fc1b0002608213af0001fc8006050858002406c4d000300823f770006508022080417b018e4c8042080084103ff1880060376d400500810b5f0002fc8046bec290006e08004e11e205c804c08002ab3a643480260bf5d0000c0dea58000c103ac0001202f51c00123a8d580024088cea9000070803a080014b063f54800808005db01c8048054954b8c00e4084370500016c802e080015102b320807a080ac7f002b34812a66aab802a8,
  0xc9821c00100819b7300039c805a28c1a0002a080184302a60c80080422a4002e0802e570055e0806e0810229002794803a148ad000d2080071300216c80260800419004a60803a0801a3500330c808608557510002e0803a081f5d300030c80205a223c001008000e908001a50a3b85000208000d304f2b8806602406401ea080027700ab78869808005bf008a98801e0db68c00043878ac002613aff8005a6148dc00ee080009d080040901984900480fe2c80012085b09100003c8014514604001c598fec0032034360001e0800b1b0071bc802e080245f07864880061be3c4000e0832b370002208072081b7af00022c800a08066cd009b8880420a803c00120810e170024c0800c0800eb10d8fa880725fbb54002a0811aa10013b080020637ac002a080521f0005a88088080011b09d9688032036d94002a0806f0d00509080846af1c8008a128b84085e08077e9000908809c,
  0x809af700437c801c080fd970004448006080082152e96080249aa1a800261ed13c001e0801c450faf9080120806f17001f548094082e691000144802a06ecd0004e080824f000bc4881008027e300518480060814b5b000588800c08015b5218e5080660aa2ec002408048590005c4805608008230a2f10800a0815db1000c0c80263d2e500024080013901d0688060038db800240810c8d0006e08028080408701fd10802a080153d0930b480560806b2d0010708006ad467c006a08007e16805b080200800eef008ef080060800c5f00fe6c80280800d0301620c803c37bad4005c094214004835ab5c01fe0843f5100014880de0604f4023a0800257163c8883ba081e8a500091c80280800101027d8c8066080227f0048a880480800f6b034d8880260803cf7018a9c80ac08054e900077480260800d210b123880be08059e901d9ac80180800463005c648024080c9eb0004ec805021514c0016ad200800240814f47001230800e,
  0x564d8005a027e7c002a080013d0181b080140382a806360800f5b01494481200e18a4004e024a40000a03942c001e27aa10001e0800097aaf3ac801208008dd32e170802a0800a7b032334808608273b90006108054081c7d1000098810823982800a27d6f3c001c08027730f1494800c09a3a4009608003130098b8801e3bbcec009c083e95100003c80120801feb003f60800c08032990101588054c3ff6000540800f0700733880320825c810000a48036080d5801ba231b6401320e10f0034a0800bdd95dde48198026e1c00040999840054072294004a08045490502888010642168000208cc21500001480965db0d80012a48d2400fc0805c3300ee84801805a28c00100237e4000e094c90002e065a5400260803143000c288064028d40001e08627430001bc8066080a349001518802a0801a8700cb4c8020,
  0x80109300de9c8066041d1800063a7d0c000803923c005e080016100b790802416033800ce08003f10b99d4800a08002ab029aa88038080413f007d78805ed8cc9c00180802d1d0114fc800c2d7c74002c0b55ec004c17f5d400180800a210d15d4806808b698f000094802e0955d2b0000188014039b300018092d40002a6136cc00281ae62c00320831cf70005c8804e042d6c002a08012b3286f18801e045c2c0118080001f0866dc818e0cc64000340322f8030e0809299001084813e080bed90026c08138202db0002a080024108003f50120a50108032c9c014a29be58007e08033eb07d914801c0801acf002e14800c0801567000e7c80060804c67000f008068b2829000120807a0500038c80340815eef001c4480542dca2c000c08007b5067764802a080013301c2308048080067913e000801246af94000608005b322869080200802eeb034d5080ac,
  0x800683008148801a08023f90d604c80302f5e9400181c4c3c002a46e460007c080c41f0003a8801401c4c0004631bc9c001810abec004263f300002008005e766fbc080040ad838007e080178d00be8c802a3a864800f008002c5012d0881200800d2b1322e8803009d2ea1000018803c08004bd00a1108002768f2c01020800935154dd880100802d9d04fed8805008230d10003688036084086100016c824008002bd00860c81183d62fc00c808024670590b4837808044f9005efc801008becc0020088998900006480ee12cc900036081d791000234802adc3230000e080262704be14800a041e20004804b0f000487332c00032087e5ad0000f4800a08021af09a9388024080005341df00803e080107900134c804608046250197588014039e90004e084d95700007480f60a21b8004c65adb000c0204cf001a6080083f59efdc815008091f90006a484a8,
  0x802b13001350809618f7140032080047f331b80802a20b12c00280889ddf00006c801a081580f00039880c60824ac3000584802407b3d40082062010009e080065500464c802403d45400180802c690387ec801c22cb6c01ca0801b910010f080040b77f80014080917b000220804e0d65ec006c1cd31400521000101022b7886900800503006d388032241ea4001e086f307000118800c0800b6500143080281983600024080114507db08801e06d2e4002a0802fcf0553988098078f380010dbd668001405cd70002a03c794010e23ef60001c0aa478002c0836eb30001f080060875c3700010c8046081f18d0010f8803204099400220800c0b016fb08008080143b000dc080484edc10001608017d521f114806803416c01aa080070900dbe085f8200c70002a4fcf5c006e100003b94d3c08010080144d000d2080120a47b2300000c8042,
  0x9a597900001480a209efd80076080044351a644801885842c00120b0b680006080074b01c95c80243482ac00f6080030100f61881680800175519f7883b4081317b000b1080600800ae763fff0808a0805f5d00384c801208004070fa8488102080404500273c800e442178002ab1c3dc00060800305009628805424e0900018205040010808002870a4530802a46cc1c009408002a5065b14801a0801345197b00809c551a3800040800e4b00144080180213f00038119e60001808003cb0bc810800a62076c0030095e5c003e080637f004400806c1c8e78001288616c0048084ed3d000064805208059e30025b0802408014e7000af8818849c258023e31f65c03440800b51009ac4801e0805551028c58802a0802ba500c524800a08032f3002550803c0458e80012080029500837c8108456d140006080003d08001a51ba87900200813447000a488006100009d1edb8c805e,
  0x808e7900031881045af25000a8130280024ab9649c000c0807aed01728c800808009f53096c4804c2f36ac01162d790000a808026f5003250806c0836c3d0001a8804869f75800222d6d5c0224a0178c002e080079f01a46080200801b73086420801265619400fc1a24bc00dc080007104f77c804817520c001e08018a71b5e8080780957f0001a08001370800241018305001e08001510183e080223b15ac013e0dcaa003e07d20a0002e0800cbb00be44800e08000c106ae98800aa12e3c007e3619c80098080ba7f000208802212fd74003801ffcc0018080152b0011cc8010080021d473b8c803c0814c1d00099c80260803bff0025a0809c0800a81101768819808154ed00044883b404ee300072080286106226c8024333c7c001c17eb6c00d208003cb0561d88068080161b0b60c880c0c2fdc8004641e83c005408080ab000f54805c,
  0x8022bd068c7c804e08015c10eb8a8801805da3800c880d02801ea08130d900015c80ec08006a10260b4802e0803e77000900800e35e874002a0802e970025d0801602c70c009e080024b00a4d8802a4b3cc40016043998003c0800c770041d080600802a6d00069080200a1e5c70000108024a7f81800e808596b300016880ea238bb400600808ebd000834800e1000115053858804608030bf0008dc81f40227fc000608040df001bf8801e082654f0000dc80b28d940800d8080006b3a204880140814c2d000c108012082d599000094806608013670fec8080240800745003368801c100001308001390f810100020800425170a5c800a05e5d800440800e1701a260802e080293f092fac81e805491c009c08068390009bc826408ad7c018a0962a0004e0874c8f0000248006080bcb7004368802a02169c002c080010d0139948004036744003208000b505cd20801e7000fc000a090db0009c,
  0x800b2d002de4800ece921000340800139157368802a080035527caec810adc32e000d6083383f00006c825e080015d026f28804a08046b1000f34809c080e095001ffc800aba23e800b0109f8800f60219940198080f521000e2c80de080269f033220812408aecd7000018801208017c904446c80120b3070001808000c7137b20801a0804a1d019264801805113c002e083ba850002a080ea3ad0c400620802ee7042bf88184061b00006e3299ec00704bdaac0122080002b0800065631f0143ba036a34006c11458c001c0803571005e74800c080010f080022301bc850024090268b000024800209330d9000028800a08177d300012c80660800b7b00532880241dc07000420830fbf0002ac801e026190004e2b33bc0092075e3000840806409003ae8804e080832900e1ac808208001cf0120d8809c08052db001ad0805008004eb005630809c080205f0f49e8813808007cd04659881380802975000fb8833a,
  0x6dd94009808007c3002804811e080c8e7003948809c48f69006800800c730620f0807e0801723001b4c8010269c4c0008175f4c004608002a50f15d880060820ec00060800d0313ac4080083cccd0001020a7500036080ff5b004f2c80240800679002f6480860806cfd009a70802e1a3994001406dc6c00100800949039c9c802a0801ddb084258800c08004490084c0805a0800e7500215480121436280014414f4000282c8770005c0931b8000a080421901284c806208032f9007460801e083bc69000374803c08001d3019b64815abdb268018204fa5c01900800959004f5c802608191dd000508824c080e16d00023083de160bd400400801cf30bc7e4801e08050450007c880120800133080015b00c5f500e60213e800420b79140006080364f002d68801e0a280c00460804d6b002bb0803608028f7000fcc8018100005305088c80660821f7300019880180800281028f988006,
  0x112ac4002a063870000808019fd0588e0801203df9400be0801835049b0080f6b28804008a080e93b000c00802a0802e7f002c7c802c08001996a04fc8040080179b00284480620232d000163d1424001e25bdc800f80800a496d94a88022080007f02cc648032113350000608d5ee100006480360802a2f0007b8803608001390aef048022094662d00001880501bc9c8001e080e9a1000254808a080107b11aa58807c57b100006c08a4df7000018851c08020a100195083840800313074fb8800e086f481000074803c08020690075dc800608bef8b000028801c08000ef1134f0805c15c868003a036cfc000e08080f5004e288048259468002e1af4b4000e0809cfd003c40803605aa54001608003050304f8809e080703300496480727b77c8000c080020b0800427007d91004208065570003ac804ea4ac50000c0887e0f0000c8800408001cd301710801a058444004095904c0024,
  0x8001cd1dbe608026cfe33c001e084855f000428802865b3f8010a08002a100cd34802e0225d8002044c15800160819903000ccc801a402ab8003a0800283a56984806601f7e8002612aff4000a066258001408001c901961080280807a05001ce0801e09e94c00420819bb50004e0801498baa8002408016cf156e908090097070002408009ef007cd881b61268a4000608dfc5100001082bc08021f50052c881bc15daa0012208010f305612c800c080025100a424807011b4c4001277a9c0003008006c5071760801408008411832088016080118d0b070c80e42c177402c00802fdb0185b48010080aceb0007a4801a3896f00018727240002e160f5c002c0d9d8400a2be4c68003408007790059a08032126dac035802732400ec0808a77007ec480040e7564005008004cd03b23480420800a7502b718804e082b5410003dc8094,
  0x8009d9006e7080240a5ca8006e08000fb13b58c800c0576a400100984e7300000c800c080013d080023302a3b50044067e2c001ea5d4380046080026502115c80a43c3c4400d008003fb0dc7948122193480041408020ed00b7f880e408562f300011081b00859c470002f0815a08001e737bb1c801e08013d521bc40803e08005ab09aab48012080258d006fe080400802383004620806c0800107643578800608c458f00006c802a08021c7012d6880266b8bbc006608019ab0027b08066082be590006648016080004308000fb1b85990026080232f001c1c80126319d8009423b8c0001e6320340006096e28001a0383ec0106714c480042080229d004c14804807074c042604240801e60802ba300849c802008078bf00fcbc8078082482f000104801e0800fa3126560803c08007c3008f9880040c31200126080a231006b4c80aa9e4100001008000a70494a080380801f490023f0801e0800b03002f6c800a,
  0x970dc4006808004eb00638c802408012730118dc805e0811c0f00480080d208002a1026ab481b8081cc970000f480ae08014d502d7f080360b5ae4001013722c001e0800277125508800cd8e730014c0800e59014c48824a080092b016e9c80865929d801d2080899b0078fc817402c6dc006edc3430000408006a10063a88006087571300003c80080803401025d8480060818f2f0009e08004dc34280020a231b8003008002dd0c5128802e080008b098154804402c6d400de08318410000888040080017b0d0d28800c100003d0465008032978bb4026a0821e0b0002d8800a0989bcb00000c800209f290029808012530013808380085dcfd000280800a080023902673c80440870bc0082080413f04d6a0808c080016100db088096049904001608017f3002850805a7f16c4001e08000ef08001d3109c81008c323278000c026990002408152b7000b488004080049d07bf0080085ac4900040,
  0x4bec0400cc24d1ac00060801e9507d5c8823c01eda000120800d030061e4801e0800035080003d05ce41000a0c1b9c001208004bd230b38802c0a72d000fc08016152d50088094080130d2a2f70836802504002da08039dd00a2fc8008080033b005da48082080010f814e78801a080285b00182c800a080cc91006e10800201d81c0046830d600044251e8800640803bc3003450800c0804d9b00322880080802e7f0007d880540807d75000b00802808003df0fb79080321bcc6400c4080f7f10005ac80e0080011b4ad1cc833a01af700078080ca9d0091e080e60835b0700050c800424d404003e0802ea5002630800608027b900616c80a0080091dad9b5c80480800a13239d5482580811c3f001aac8078043b9c003810afec001e080aee3001538805a1becec0006022b9800e408047350003e08060080010137b9208064a79aa80002024f0400280f5c1c006608009550031c88012,
  0x80154100144c803008064090009b4801e1b3ab000508d169000941a4168002c080969d00061080460800335029b2c8024080b1070001a48018080008b01cb6c80ce863ad00532080963100873c80b6080b00500074081000225c0006821f2300048a1bf60003a08114df000c9c811408353ff00006c80b607e298007208054a900d2ac8006080074bbcd428808e6faf14000c1d0bbc002c4a068400160800a671b2b508084080118d00d398801208016af0d497c801208720ef00006080380809247000890800a07ce6c0012080013d00c1c8801a0630940246080585b02e38881a802c0580596b96a34009a080232f002c5880240801e01009c00803801e23000120e0bcc001e08016f7022fd08006080138b05c6b4801e07fda800101e7e180036080264b000774805412873c00360802e9705fc28802a08007eb0035048026246578004604a6ac0030,
  0x34c2180020080207d12eac880660260e4001e08017330feff080120804505005d1c8076080003b08001611816e1001208013d5004b9c80021af1f8007637ee94001e0800067023c7080660800e8f47fa54815c08060f5000984850408000df08001d30528e502f458317c000e08057ef001480801208000f1020a448028080074f24ab6c803c080d56500012c800e0807b1d0020788010080286707dc588044082d5290004f080362c6a4c003008000610247fc800408008231f3c4480749b1e3c0090080540d00050c804c0e62bc000e080122b46b740800aada54c0074955e5c001ebd2c48000408018c105850080120803db5001224810e66474002a802a1900210081b3ef000f5080c608032c906d8ac821415f8c401520800301042f288018039fb8000c184630001e08001eb07b0dc80e408004a9008edc804c9457ec002403437400860800bb9025cc08010139320003c0f9ca8001e,
  0xadad44004a05cdb00072051bec001608063770031e0804208000a307e234803007d69400180803631006b34808a080078b08bd5884380800329005b6881ee081c369001484803a0803ec9004008800208000ef05660c809608082df003698802e08007ed0949bc817608529c1000040809c6f97580094080189d003ae080140800b8d0b87d8801e080384101f034804091f34400140856e1b00025c804e0803acd01d308805e07686c000e22bfe0001080ae4000240800511d8c9a880360802a6d0028ec801e080043f0ac4708006080048102bd048048080835101245c802021c3bc0024080040f098bac806408003d10232bc83e62cb94803de0802bcd01715c802808010e701abec80662d12c000200da08000160802737002d9c801e080099b625d888012039534000c081df9900177c80960800d3f02bb90807e080014b08002ab0463d5012208002930b99b0800a081270d001194800e25cac0009408004e11b72788030,
  0x80063d03240c80360800e4b40eb70800808000a7080045507ae41005e44aa8c0030080083303d4f4802a865b3000320846d8d000034800a081c675000198800e082e25900012480645000f4002a0ea7e0005a08002c506b2ec804a080075505d1e88036399454002a1d855801e40800107121e9080321b841400120800b5d1e1f488010080786d000678806603c474004808009e301edec801e080183b0972f0839e0803ae5008a14817408020270616fc80820800241080027701d539001804fa580014081a75b0007908058080f2ef000c6080200b76e000040801e07007038804808009850017e8803619854c002608008ad097d5080060800ddb0c01e4803448fe7c001e080025700c4e0804a0822f210002a480f622dc6000520a2504d00000c802a080205f0010f8801208009591b70d4803013464c00a4080009d152144802e08005b3004380802ac6f57c00e4080a80b00021c8018080018503d0bc80320802965000cb08046,
  0x801607015e4080020b320400a80cb386f000004801608024c500bf40803208071330133e4800a1f6968007a080127d0015dc80600806b930186448016d2b838001403f5c0000a0802077001f2c804850352c002606d01000280806fcd00078080125ec88400020801625011be880640841c770000f0802c063f2803ded7cdbc00f6080ae1300073080820801aab01c32c803e0801d21012eb0801c19453800f8080085d20405880480800481080065300561900fc10636000768ac834002a08003fb00e160804e0807d59016c74803008652010000cc802c02aebc0048080043f364c2480100802b3f0482c4802a20fad80024080003508002e72f4d81005a08c95e1000024803208003358c2bb880108830c8001e56e68c003008002e3015d2c803e1d519000a6080095f96387c812e03f218066616b0d4015c3727f40016080010d080022301696900120576cc000e3523d8002e,
  0x8000956dfd64800c08069df003264802a08055e70045a881280855c4500003880640355b0002c029908000a080bb97000f6c80060802b3d001b48806e746014003408013f9009894801e180000d157278c03215a1bc00340800a8507101c804e01f95000120800335066444800c0803d330053348008080018d29d22480701d3184004803e0f4005a0d35c00030080006708000e3063ba100ae08018770018b4801e08048f70011288042080d9a90008348044026b0c001e48000029fba3ac0a0099b4000cc080038f043638801a1e545c004608005c9231d6880140802a1d001c408088084511b00015080500800773003490806c0a143800a008013c31fe1f8802a08020110a91c4800e0801dc500695880520285b4003e089b4a7000058808808008215b4c88802cd3d180010e0800c8900d9248370165c5402580808bd90014ac82364f3a380114059e4000180800269008d708004080a0fd0018188024,
  0x13c6c80032080ee0f0008a4803a080002b08001152eb12100180efeb000360976ddd00000c8092080125f0573e08088080715f0002d08048019980001a082b0490004ac801e568b70000cc334a8005407c730003612b9a4038ab036b000280800dfd027a8085400800977009c00800212f034006c080051b05be5c802e08003d7069f488008080010f080052701dd890012082170d0001048054025dcc00100821455000dd4800c0813b610002ac80560805a4d002248805208019fd0317f480180edbf40050a428f4006405c70c002408029e90721148030080c77500147c8006080119b0390488042040164001e4eaae8001e08013190044ac8048038e5c00660800b9b010d40806213f92400120600b80030080118d0788f8800c1fe46000a244246c05e845c97c00f60dd86000940809c650005e88074080025111cc30802212f57c002a08d2e80012,
  0x802615065484805609cfab30000108028080025705bbc080500804751000ee0804208411af0004048030d20ca400121654b800400804445005c888026465d64006626288000c408015110024188018c01338010e041274002608063ef00412082a401a898036063b4180150080055d0060d880cc0800161071e20808c1fed5800240914373000040805a0819aef0004e480362e35e0001c0803d1f001248804a211a3c0006080022300bc48803c024a900012c008a400340800a57002bd4803c080013700d7dc802a05e87800204a6138005420f9f0002e08006fd006fe4801e080283d001008811c08005290fa7c0806008001d3941a80805408029ab000c88812408003cb1e0690846a08e2823000014820808716350001a4801e587cd00152080230905cc1480220800d13513f4880021aebec007208014e703dbe0802218030c0078080042500381c80268a47600034,
  0x80146b000d7480b40732cc00b4080037793ef1c82e80800493d31f6482a2080d7a7002060800a2fda440020080165500190c8006083592900064080120388cc00101a9bbc00720a555800980809e2d00e9988004770b20003221e7940004b24a8400143b6fe4005e0800fd1013d70801a1e02d4002e08002d792c58080fe0800b3f0057c4804016467c0014080c4870033ac803009144f9000014803008003fb7aceb48118034efc02a80800ffb016b648016b132d0000e019eac005a0806f9b00022080c4088d90b0000788008081b49d000088803c4a6f9000640a0ae8010e0ec97c0186080035f2602e080480f177001081a7f00003801a6300096188b840162080038b009ca08058080465d0085b080500c901000060d049c001803151c001c0215ac026c34fabc0036080051536879880ccb47c000022,
  0x8001150800503027119004c0444c0005a43767c052ea8c0f0002c08019c70085588042080039700fa64801c0800151164ab4802c03f4b4006008437870001b480280561b4001e0800827001de88024080389900fbd08036080721900d4dc800208001df0c1fc080160800a3d10fdf480b608015b501446880543d6a0000b41a4bf8013c4ab260003608011d12186ac8038081cac037e1c42a803d80809d9f005d388012dc00dc00762306e80018128268000608006df2744dc80020800883137108801802f8180010080def1000e88800c090120010472ce4800960367dc0028c2d30c0006080127300aa10807808004e100426080245a1e1800540441f0006e08006b901823c802e084d44d0000a8803008017f501cb48801427715000300802ac50cd1908040080135d026730805401d05800d2080111500b06481c408006a3002f448046080064701ee108036,
  0x9ced4003408003ad8d92948018080178d0ddebc802c0800aed64991c800608004fd006b9880240813b6d001180810208016e50aa594817e0802ea300258080a208001cd008514854634179000060d05cc002c08001150169e48006080006136634080820800ce54b56dc80020806b5f00c5a880280800281047928800e0600d40036582860014419260800a83d3ee80046131424006808004eb9670b4800408128e1001c14801e2d8d78001a04a79400a02b03440072080033708005db0071d1009808028d50019a08096084ae4009a0800283026d0080c80819b17001a50836408010791fc038802602fef4003a0d0e48000605d66c005a29059800360826b7500045c80ce0d19600090080024100a40080d60801fe100318c801e0800c89037c68801208005650800755002f1d003e076c58004c542ee0006e09ef54014a0a31f0004808000a743c6a080f0080109300230081d4,
  0x800185015c98803408011810e1d80802a16095c001a81c298001617996400122c63e800f808007eb0036f8802a185bb4006408003e504c2fc803e13076000ac080f51700076880120800b6502c514806c08073ab00029482280556d4015c08047dd000b7c800c0393840032080050b99ac18800c19b3d0002408034570004d88046080061134c6148002086c81b0000388064119bb000666565d400ba0805b490004b0824608018fd003a7482221c7580002c22d608002a0800b51004544800608001cf03617880e4521000000c080290304a4e880048311e00068080366d06a99080160800ec300387c810408191cb0022c481cc08005cf3ee7348020057ee400c08f611c009a04b27000d402bfe8008e0812cbf00414c8026080fe4b000140800a0a13c40036080006d12bf40806001fe000054080019108001b10156d90012081110b0002648032080021d0870d08006,
  0x1ff1d400180c3aaf100000480160805f5d0008b882581014d8001a08001f703e314801608007510243188014493fa0008209d9a7700000c80060800d13628d708104b1ec38002408003df00b6008088080201100339080780801021003c0080f003642000080d47d005c208047870175a480140d6c84000a0800b2d001d708032c23aa4005a0ccc98002a080025f0b753c805e08003d125ae988074087c039000040804007d04000c2084d4250000a48016080281b001050803c03703800060835a29000474806e344db00036080075500415c810ed554380012080038f025cb480a8097a505000014800408029d7068f648008080101f004004802404c0b400840800295008f84801608000832e3260807e1f785c0036080028714f868800240796c0154c0cfe400444f109c008208004c700e28081a6019afc009a04f800003828adb003de2df69400f6,
  0x800a7b6ec1a8802a0807d63012c6c801a0aa1e00106127854029c0803ed7000f8c80040b4444005a080092b0349208036c57ce4002c080cedd001e7480e20800d8b0059e8801408004c725069080420dd944001e4881b0005e08103c300135c806008028d5010dac800608207590001688008059ea800660b4cbc000a025c38004e02e974005c09068c000c08000ad08455480301b952c026e080094f0172b082001b9b500184080302300b718802a7accac004210b5d0002c020ab8001e08003b90084048126080065b017c30802a08007cd01b83c828821c5cc00222a232800120256d4007a0800ddb339a30802a0803b03005314802eb0d420000e0803a6300595c801c2e0b3c0012080079dc72e28805c5136d000280800139055da0809c08014b1047208802a8515ec00120a21b000420ac08c009c1f13640080,
  0x30c824004e08000bf107ea8800a08004b1809544808c025d140022080013900bb9880440800f530084a0801c08bffc300007880120807ba900039c800608038c900103880240d0c50003c08027b9000708800e08002cf0511b4802808d89e300002480b00873201000154827a080058f05059880360aa2a4003ca7c064007208075b90009f080442310b803d226b1fc00ac080c0370066e480800299e400408d56ac0038168d24002a08019cf00bf68814802a1c8000c0800137010a40801e080019106d614803008024d70089dc806e08023f90f53c880060801e710018dc80c40785dc000e03b378002808000c503643880600815aa5000e8880de08009c7001bcc8008080058f27040c80520801e0100493880087140f801720800125080020903b13d005c22d704000608023ef0098208096087747d000034805408102ad00011c8016080610f022c20813e233ea403202094ac00a60bbab80018,
  0x800925006b0080300801ad70253a0800a08001cd00e7cc802a0800ed50a375880840802e030008d0809c0800067040998835c08018df095ec080cc01a6d8008801c45800d20d8324006808001cd27fc648018080b8af0001ac80160bc688003008001b7018258802c080023300697080c0023db0002e0801609000ec480300a0a940036083448004ece7534000802758c020e0253e0001e0f49a40008556e74001c39e9dc0008080021d00a28c806436f23402180545bc01de080011508001cf03cdc900480800f294427b8803cbb8f90004e0b0c4c008c0802a1d00137c80fa0800a67452988821edc16a40090085e79300004c802a0800757004498806c770a200036205354001e08008710254d8807638241c0078080166f01e654804401ad5c0168080034700644c802e01f39800240800617014fa080b6080337f00475c80ee306ee800f2,
  0x89c1c03f06c2fdc017435ee0c0084026c1c001e0800527018210803208492cb0000ac8040080f0a9000594800202a328000c080001f0800191083711008e06006c0054604cd4000c082df790001a480020807621013af0813208029f302a86c80283cf3e4001a0802e37001b88803008677cf000058804808013190013b8807e8b1d5c000a080002b080026909eef9000e08024850443e4804285f7c8006c1fc310005409d3b8008a063074000c30223400243850dc028e214bf802f408108eb00487080de08006fb0274ac8034a7247c006e080bd4f0001d080f60806bdb0015d480a208001332daa00802808107a10004b08048607aa00048080763f0094b080180883165000120805a8bdb44000c082988b000474800c0804ccd00039c805008004810800923003de500ca080020b16dad881820c844c001608008dd001d58803e37a02c000a2f4d98001a9bf5dc002a,
  0x800d8502d0e8800c08002c5014000805208007db052614808a16c3f800142615600028044610003c0801c33001338805c09d8e0004c24ee68002009152800303a5a8800480877d610000c8828c02e740002408002811ffb1880fc0803f8b00d980815e7cfeac005e0800fa13b1af88044080018d08004a900ce8100b402aef800b40801b73003af081de0756fc004a080062b00d1e08078081c987000f10801c03217801040945d0000a29f13c016a029848012008277930004b880ba4068740016083fd33000078802c11d8500004039fd8003c08006df08fa30800c0800f53005028805a08011c5003bc48062083497900040080180800209074f30802e87660c00ce1fa728001cb6d66000060800de715e46c80969e8e48003c0865cef0000308020081bfe300019080180804fd903038080a60800e090124bc802a08053ab000360805c080220f0006888346,
  0xb33c3c00e404423400300802c81075634800a080f74f0001e0803c0803e3305773881ca08020b100361c802a080748900064080520846efd00009c80080acf6c003c08013df002a9480520834c5d000150805a205b6c000c0801c2b00093c80ae080015b17a0d8805c0efbf001f205537c00a20818449000398800c0800427022cd0804608003cb0835748098080f9fd00598c8010085583100003c82f0080a5d3000214804c0801d7106c7d4800cb18b2c001e0b9898005a3fe79c00e40806a370155ac8162100008006608019fd03cd448068029434003c080076d3a485480ba0804e4f000d6082a4548e68001208009ad05dc54801a05b3c000183f03b00078357d60007e091960b000044802e08012cd025e18803208003550125fc801c080046300e154800e0801ddb0dd8f0802408000df080065501215900100800095221778801a081f7bf00175c812a085d52d00012081f408269f90007788258cb4d580078,
  0x801b23000a7c805208002e306b41881101f1de8010008000491166e88038a774d8027603fd94000a080010d01b888800e4a4a7c00c408067310091448006080006d0242e8800c054570003c08009234251d880060803e0500f93c800c080008b08003ad03000d00a208026dd00dd7080201ea490006408007ed0085f8800e03801400180808edb0015c4807e0800d01003fe082580ca8d001b008008f90025d0805a08009590b8c0480ea080166d00717884561aa2a40024a7a4cc00a877957c0016080009d13c9c8801e080006d08000c5030a5d005a083ffa30001688048080085390dd588012080e0e30026ac80360800517011a18801e047dcc004e08034190426908008080403f05672080340ca66800c0080033b004b1880144151f00010039210004e0801093002eec805a0801e6d001aa0803c27f3d8000e39c43c0046891240001e08000a31026cc80561e9008004c6971400032,
  0x8008f90682c8807808080801220800f0700275c80be26ec680008059b28004608005f30029f480440d8224002408007c300a43c80220a5d08002c08003fd004d208102884adc00360829011000890807c080043f653fe8804a08002770154c4859e04ef480012080068500f3548050024394000c0f77240054080227f00248c804c0803841001eb4800c08001850698f480f88b0934001288f4e0002ed0bedc006004d79c000806140c00603d288c000408210710000fc801813a2bc012e087520006c07829800580e52180048080bb5b0008b8801a0808ce90018a480400800bb7006c6c80120803c0d063510801204992c00360800d211f73a080965d32f4017005989402bc08025ab04f86c80620461d8000c080011b929500800a2f40cc004e080055d0a64d08014b13dd80010080319f00a8a880e408017e9035c40801a,
  0x487abc002a0816ecd0000f8802808012d10506e8803008001390457c8805a080317301ad5480b612381800280800083023808812006a2d8027c01eea0000e0800b29002df4804207e94000d28e7e2401720802af1084c788014100002996c6d08054080037325db58806a10830c01a608278d7000c088048413158000c0390a0004608001a501fcec803c080249b0035f480180800cbb00414c800e0cded0003a0801763002b5c80020801bef005968803008014b70079188058081c3850000a880383e727800180801645001b28803c275f90004c0558a8007808026270201d8801a0869821000064803008000df17174c86b83b730c00b0723b6c003c02050400a09885fc0024d6b924004a080177b0025f080280623a000080814b19000130801e08010e700154c80100804f0700bdfc801a374e40001008000ad08001c90a6861003c0207d800261128640022,
  0xd02618007a146564004c0791c4000640956000f60805cdd001284802c0800fa3003194804603201000b0085f647000230859a04803400400804b0b00a50c80366c26700020080a5fb000e308010686550000c08572710000d8807a0819de1001204800408001c1026ed48018080060d0f5634803e080035b0b3390815a08000f1058e6c8258145a6400320806887000fc8800c35aef0003008020e71413108012080758b002f24802208003ad00a6f8800c08009a30053d0803205dfdc0046080072703924080560800e170290cc807603e1a8050459cca00002b0744c005e3e4060000206a414001604edb00014205f2800421ea7ec001e08001f3109318800c0805cbf0174d0800c51e8180034080acbd00bf708014024c68004601d76c0080080215b0e698c803c08c003b00003480300838c950000dc834c0847a4d000054802616a740005a,
  0x10c9a400141e877c0010023de4003c3483cc000608002953ff3188008117cf80006119ca4001008009c700279c80147d3584000c0c8475d00000480160805449008b508096098a9c00300a685400020884d090000e0801e0861487000254803608000970e95d8800cd6d9e0004e0cb8b0d000004802a0586100016c5cfdc0062080006d080010790b781001208011d700304c812c0802a4f00061c805a09c230004208024f7000acc804608001a5013bc0802c3e012806cc01cd50001889042000300afb4000540802221000698806a2c298c0048080d60f0002ac800208000bf0d44d0804c1ac3b8002a08015bb104db4801e025938001ebb011c001407d054006c08007cf003124800a080013900ecb88002080d37500659c80300800fef0069dc800a080469d000b40808a019d1c00600803edb01af94806e052750000605bedc0046,
  0x831edf00013c80460806305000e40801a0802573085ccc80060804a23009380804611b8cc00120806193000db08014082a1db000058800a082c70b00084c8032032630000608006858209f48010359f1c001408027a70014b4802208003a9161dd880ba080315d0006cc80360804bf702eb78802602a9c401680800d03008a2c80c409939c003e08010f300110882bc100263f003a20806608af67900009c802008148f3000194802e08000e505e128813840af2800260814d310008d4830628661000040800e4b001d58802a05d804000806482c004c0806df70064a480427b8bf8003c0820fdb0000f08062121324002a0786b800300a1b9e7000008805a05b72400460ae9d80042080009d056cc480e608037a9016a48806a0803bf5000654800e02268800100800c110c16388014080001d08001372f1e310166080058f00c09c82be02221805d003c0a800421a505c004a021bf00046,
  0x806c8f000a6c81ea46e57001040571280028080035f019548805008004b10445d880640806785000bd0800c0800f250073f88038081c5490006b8802a08005510c323c802a27a300002425f37801ea02682c01b00814801002bec80622d0640004e083794300037c800c0800449010b948046080094d055c80805a0808d8500021c8036081199b0017a0802c420cc800420d5d34001004671c011a11a6300200084b4570002f081f20818683000094801e08000c1033bb08024102f580034080014b0be6e0801408001e70b862880580805f95024648800c081ea6f0002d0803e0800871067c2480242df19c000c08418030003ac804002181c001e080e79100046880140803d7b00053080640800133080013d0ee21900b4020e8000500cf1a00058339f30036e0800ce5002044805e3b99b8006c81fcc0006008001e70153008096080007f74b2cc812c9b10840392080005305c7088006,
  0x29ba98021c0f12d001f2080187100447483160800259a5840080480800185563d90801211fa84000208027190267688018052658007808008f517343880340ee5c0000e081d2fd0003dc804c0804327000d5c800281f508003a08072e3001eb4804808005cb06b22c800c0800b23228edc80722000e8000c08000e3080016f032cd1002c0276e800545dfcd0009c126ec80090083d5800463f257400660803e09050640821251ce6c00040800595003f6c800e584f38001608007090d1664804a08006236fd7f880a00842fad000048818208002dd933b2c81da08097eb000bc0803a080085107923c803c080b9f900336c818e08150c100282880d208024d700085c800a08005e701158080540d9068004208006110168b4807a081a4b3000fe0802e09c567300000c807e036d98000e0800ab5003b5c803c080b1d300337480340269940158080c49100145481c077f70c001e08087bb000360806e,
  0x4fb45000a20312e40260080154100168481a2327eb8003208008bd094dcc804069a64401b20942bbf000020802a08020890073b4800c971d7c0006080049d036c088004080021d006a20812c076b78018c3d3b90001a0e6f7400120e9c4800e8024cd8009e80f26c00ba0373d800ac0814ced00078080482ff31000b6080034788d39c806010115c004e1e62d80064080a93100a620801a068a1400760540c0019a035dc4017e08001d34536f0832606e9ec0036182a380054080b477000170801608010a301c50c80320c59e0000c2411680010218e9800740801da500e200802e08005290167c4805a0800283007710803c0271c800209a0b08001c111c0000e408062ff0020e8800283bcc40036801b1800760800e5965f45480aa08000c508001e701ac3900dc0eadb000bc1664a80108,
  0x841eb1000304804c079464005401986c0032080079f008ba88090080a2950004a8806a0a4dfc009c080010f929e74807ac1032800dc080097100e9d080020801763001474801076fe6c00088e5bec002208007c30131b880080804e91005b18801e080a5e900959c80b80b616c008a080007f08000b507b8e90134080067f0119e080c6080028107aa4c81300a4c4c015008017cb00171c804a03694000660c815c05b0080042500639c800e0b16c8001e08056b100241480281f8b1c001808033b9000984802c0815f67000784801c65ab1c00328587e8000a08038e107353c803e08040db0003c8806a08004810ed1ec800c080325900074480801819fc004c080371b07f1dc816e08001d302fc88822808020110592c88020081bb5d001408800408001fd00ad408002081ca4000c0817d290012ec8030bdef5c00040800d5500669c80501ab37c0030190c3c00240c6b3c0022,
  0x9e39bf00000c80f80dc01c001c054dbc0018080a6d5000954803c77adec003c0f43d4001801bc0c000c37d0340020a7c2b4000a0801bf7000b288030080040f02fe6880a4035ef0009a08041e701a31c801e0800a6184372080e0054760022e74c354001c080360500159c803213b15800163ca35c001e02f1c000180396f0006e080178d0ff1c480c49946d400e61acde00130022080022a0802a6d001a0c8016080007f080009d42cc01002a08079cd0001ec80801911bc00300c293770000048082ae9978001e080091d04311c806008059f30057b480500e7e5c016c0800bdd59c94c81c8080010708001a502c8ed0170081f7b700028c804e0951c8000a36d6d400bc0baf5fb00000480060801231093d108022080033b13200c80480800eef243eac805408007ed13bdec80e60801807000a58804c187d100068080059301078080e40cc3e80156,
  0x96468900000c8566726b1800c00810d21000128801c0800b1b004740800209c5aa900001c800601a4100034454ae80002080835300da2c80640279b401461a2af000a0080c97900579080020800eb90015f4803a08000f1222318800c080008914b0e0804e02b5cc004a12ee70003431a388006029fec8013408007eb002aa080ac080017b080033501a0b900180801bbf003258808059250800f008bd9800462c5824005625ed40029a08083650012bc81fe102010016269e38400ae080269f0039b0803c08003fd0082588016080177b003ccc804208007bb010c9880540813a3f00102080180800f315c6a30800c657318005a0817585001a7c802a0b3f70001208005279f9e1c801202caa800de12d464001e0800419083a908026082c383000124804808151550001cc821608039910047f8800a0810c0300015c802451a28400540843ebf00006c8026032998026e,
  0x80cc910080188048080005903d98880104e31f8000c080009701bc30804408001df0083688064080359b0005a0800c08000a77f06088008049318004e0804d590004848054080ac61002bb4803ab7b4c0000e0803c6b0019548004080017500c9e4807434fccc0010080cab500803480080801bd9002f9c802a187db0000a080486b00486c808408d594003c080011b08003050782dd04bc098d163000024844a0800709027f90805c03b638000a080556f00a56c80320800503b6afe08030080052f006980803c2744680012082aa6f00008c803a08021b30302d0800e08003a90234f4802408013910c9fd480228e99080012080021d00d5fc802a080c5410019b0804e709b6c002008004b1a8ba34800c0c5fcc00041a66c40020080f0a300010480306ab08c005408011ab01673c80820836d4f000318801a0800e3503ff448018080222102180c803a080062b005190801201bec4001a080492b00438880225044740168,
  0x800f7f04aa8c8024094e34b00001c802a37e12800280c76c8005c03bfc00046080074f0046bc80209a9d3c001208009ad1f1930806c08034ff009a88801e0800bcf003034803c0807c31000cbc8096080161b00d5e8802208001bb00edcc8006019848010e01d04c011608000df07e80084a80800745006270814c0800b3f1585b8805ad2a0940052080612d002f4080564d2394001e2f93d8009406f39000c808001af043460800c0802ed301b698800a5783ac007a01d200008808008bf17463080200668f0002a01ac44000a7876c800020f46fc00460800139015138800808049690157b8802468d3e0002a0800d5500cdb480160800fb303e82080620800fd10024a480760802e5b0049b0807808000c501ddc08036080223910eeac80080809f610056cc8034089ef3f00006c804e46e9c0010438b91800b4080179f00479086e4030428007c0e4f30002c,
  0x3497800a804f198023a08017f300de7c836c0800fa1184a6c80f40973eb100000c80a20803b9f008eb0801208012b9003384802a7d28180092019d5c0036179428007c0809589000d508018080022d00c96080120800359191b4480a8073284000e080077318a730804e02fbac000a020b2000a4023c48001c08011e72a8e208078080132709fd50802a0821b39000c9c801e08003d70148e0804a76ae7c0028080078b033744802a080004f28f3988012107784008440a6640080090e54016c08032c9008bbc801e080010102c028803e0800b03a7342c82560801c5504f0808258080058f01a7f0803c8e7c8800846408f000180801b9d00192080140801e2b002768803c037e8000100800ac10016e08038080867d0039d0802a08033ad000bd480a2077438006a022d9400980581d4003a0800e1d0014a08108080152b002f7080780bd5a0024c0801147021ca88032,
  0x258100028075a2000ea08010a3002fac80c6080023b03bc40832a2818ec017c08018d703d57c804e081d3cf000098807c080085f2368e0808c9497a80184032dc0002a1ccdf400920806c2b01b4288090800878009c1189f0004008002c52dabf0800c0800aa92f9268808a09824401225ac280000c08029a7006028802e0edc9c00181305840026078310007e066c1c003c14276c006a080033b4e6438801e0800de50334ec80680801e4903694c802a08005510053988438080010f2544c8809a080094907a7e4803608003b9010398801a183ee4000a08050c90066f0801808038cf001f20806608008e903726c815631249800e4080084100ee2080480807861019a7080261d333c0030080007108004e10540dd00608c375c004e0805149006728807008019ed014bc8805408000e3020a0080fe415274002a08027a700b2f0801c082eeef0001f880660837b6b0000e480aa,
  0x903500022080428900057c8008080378d0087dc807806a78401bc08001af232ab48058080258d019734803c08002391533fc80260bd380021a08008f92f4f9c81ce08242e10000f08282668e2c002a080064721043880680803d8004209073e100002c8006090d9bf000028800c0802e9300d460802e2c06c40018080006d08003f102c6050026080b6590023788036080089b0019e4809c9a4c8c00fa0800d4f11c1f0808008017f5007c9080160349a4001202e560000e60149c004e05b478018008003b90071688346080ee6300141c827808006f7004c0c801c080d2e300417c8078077eec001202ac600008521dd0001e13da2c0054024b54002440f43c002406883c0028031c8c007208015910355c8802c26f450000c020e88000608009ad0028b4804608187390005a0804a05ebec001e09a450006a93482400180898f65000024800e,
  0x35748002a08415c0020160e64002ebc0898024e0824be700094480102fc85c000608002ab083c7080140808e79000b1880040611a0006202b51403a00802dd3046b5482c60360b0005a0800821194efc801208009c7186368802eb707d400385419c40082080011b014988805c35deb000a608007ed35469c8036c23a1800423abf8400320801c13008690803406e208004a6d6f040054d773c400d20a6cc11000008802a08006d901912c804008009550157ec801a080027700cf80801604ab74000202abf00028080282100d500806e12664c011808020c506d6a4825e08382d500025880cc5c802004280800b570bf99080343bc5680054088bc0003008005170ab2a080020800ab503c54480300804b0d001bd480106cdd3400b011b5dc007608025e1010710800807d500000c03e638001e080044f004e8c807e,
  0x5a038003a14fdb4002a6ebf50002c187aa8009c053320000a119d6c00140528a40024080015111ad6480120802e1900c778801808f67801b6030b2400fc0e28a40078140ccc002808159670000cc803e080019908001e70476c9000a0801567019ee48024d5861c004e08000b5013ef080d20fbdb405040820c630011dc80e4080002b14696480121d07d80042080402501857c80260801b9d055d68806c06cc500018421f00000a0d1e14001a0809fb3005c0880640285f0012608023e300519c806002f6ac00721a7600009208007c900f4c4803008086f500335c80160823f8d0000f0808c06d858006c0861f550000e081140800989063db8809c0800083131f008076080952700051c80aa080094d00ee4080343144a800080f9418000608146b9000aac80240994951000014806608003f108006170052e9005a082f03b0000a480584d73e4013e,
  0x329810007e080006d0a71d4804e01d5e80028080060726b9c880920888da700003480240365ec011a0e2ac800ac0801d0900081085220803275011154800e1430300046080249b026f1c80140812713000d5480660b7ef000ae38d5a40024080031308b78c8130348dec003c0800dcd002cac80680800259010b7c81a24cf4a0000e12f4dc0010080007108001a505634d002009f0040024080f74f000de4807c08038d7004e9c806208003c7004060804008000653577e08014080003b080017508657900100806b270009d880260802af10838e4806a08303c50000d8802c04d5600118067410008601dd3400583bac54006e35b8080406bae51403b419d3dc00240802bbd000d74801e10f7a0002442cd680002026ccc00464daca8009e0861e9d000064803a0817add000288801a0cd6cb700000480123b12c000340808a490006d88042080152b135aec800e,
  0x311bc00521b92700018080076100dc80805a080005908000df266f1d01b65216a0009e080f9410003d482a071efcc00b40802309002e84831e080103d02954081de080074f0033848018080058f0128c4802a068a00000e0c68fc00062bc748003c1c47e000048531280042080362300f354807e2e37b800660801273026784802a1fde6800265dc484000a080109d007ae8801e1af58c001a01ab8800520800161189da4806231a480001e0800af30a285480160802abb000ca8801e0a08fc005408020b109093c814a082a6ad000060822a1610e403f4c74bec01202294f401380802fdd0050dc80c008015c100b72480200807e2f01751c8010085d335000294802c080153d0025fc802e08001dfa2b16080080801fbb011e70801e0864cbb00005c8040080059389af84801e0809b45002e0880022357840036080909500054880243f0e200046080254b0335948032,
  0x8017ff0a46a0808008009f706736081c203fd3c04ba08003058aa218807e0205a4005a0802f41060858803c0800029077a00807201a73c000208001cd26f54880b401c9d0007c5da75800500a9400d00000880040826d2f000db080020803a6300c314807806c05c004e023680005e117a2c0050080a931007d54802a64aad00028169c80000e02627c000a4b67500006110fdc0072020a600006080924100e5a4800808019a912739480c40800dc702bf2c81f80801b7f0a32e480b60684a0003001ba0000962f8e0402a001a774032808048790011f4803e08008ad0047d8807e5483b4004e08001af012eb080400b115000060803d2d002d84800e082ac19000b78806a55683c0014080041b2c8ad4801e17a770003c2747a8002805257800320ea7dc0034043a1c008408000a30800151053d3d005608005d5016df8805a,
  0xabef8300000881f830a23800220816a1500123c802a08083410100b08044215c1800e4091fa000460a422c003210e050003c2c68e800160800b6f0120cc80780811d11003aec801201cbd8000e08c963d000074800a08028130057d880b40801c09007020801e08006bb288894801839017400560b0f0a1000008801c0802af1019dd08008080130d058ac0803c0800e871b2a88801684e724004e032a00004804aa3004bcb736d801bc08005ad05f580829608001bb08003cb01d90d003404e84c0020080ae05000214805427ba04003cb2b4f4004001e624003e08dd8a30000108054080586f001fd8804208343bb00040c804c0801bd100cc9c8018080069d13a4cc805403c324001e081dad1000b588014083c9230001d08042037994007e080052900c0d08058080015b6295e08018084d5bb000330806208ce297000014802a09e89b300000880ee0935dc900003c803e08b61cb00004080d0,
  0x80763d0018a8801808021b50906d8800c080143302f07080240833c71000258802008016070023f8800a230e2c003208028bd000890813c080158f0248b8808c0800071a37360805e02e58401ce08013690080b8805461bba000141a3ca80018353458003a8a726c00260800b6f0163a8801e0c809f100000480280800ab5001a4c800608005cf0f20708024826ba800780800551004a8881f808003350b620883d401d6600022098754002c08035ef0004e4803a22af100014c27f68003608054110014a4806a614478001432d7000040080041b04518081288c4830012c08013df00c50881560800bdd00bd7c80307848bc001c103884001e08011590e4b28806838bd18001008008cb0462d880d8c4d5c8006c0802a2f00102080023a6054005e080015d08003590177610018080033d08643080e408003970beed88012080227f09017480369dde680098080010108001cf095b890258,
  0x278e40066b6ed18000a0ff9b4008436f57c001a05c1e8000468f490001421b018004e593da40120080e5a500204481380926d4008e0800985005c40804283bf44004e36f660002a6aa1e4003e02327001ec123f88013609a560f00000c8290088e8c00c02c7884001c75600c002a080002f0800119057721003c08007b50ee9c8804e0800dd530591c800204737800120806443000c1c802808022db0517d4800c0805917013df4801e080f071000180807adbebac02f4235834000c0803b81004f1c80160802c5700246080c20805747005054800cb1f56c01723184e00030080009d080044901908100240461e80008080018d2cc728831203d40c00520bf220000e2a40dc001c08001cf24d74c805a6fff78004208000ad05630481ce08002f508003f500b659008c8ede60005204c4f400120367680030,
  0x8e3e1b00007480060630b0003a05244c001a019a08002208011470901a4802a26b4700002b6f0ec004c181b240050080002508001070c93a5000a1be2e000ce067c940010080014b0a14b48002a895600058021b100158080009718c98087920801f0f09e6bc8028394854004206fee8002c08006851d8370801003e91000480800b6f026e80800c095f4d500001880427630bc002001c8f4000a100003b045510805008b29e7000050803c0800eb129727880c608136490002a4800c0801a3f03c884803c0800443011bfc80163948300006024b4c003208011d70313c0804c0806b5f002478803639ca8c0036bd7f50000c0d1fb802220802e2d0119048062080015d00b350807c2bcd2800420a9f14010a02296003dc82f878006c0801cb700ed3080087e6b0000160646a400e608006410747e881060813f19000c248044,
  0x80279b04f9148042c601080050082b9a500060880462693f4002c080044f0041fc804c08011e7007dc4800e08008db01a500801e08038e1002674806a01b090001a0808911003bcc8180024d1c0216080173301c5108070081a1650005d0845e0802ab9016cb480e207fc50005608028f700430c80060818805000a288082035e4400149a888c000408009ad00411c80120d97a0006c109848005c0791b000465f86d400124f14600014080070901d3a8803a0804d65000354800e0e9d5800c42ec0e0001e191e4400180811eab00060c8006081c1bd0003d8803c080135d0166b08020043df00030080d523006e9080c4080007f30cd68807e08161f90000b4806608201e90000c081a001e0800066080e045002314822e080184d008ba884fc080094900f720801a162524001c080da9f00027c80500800b2d0032a480b81b102c008a1e6db0000e08095750016dc803c,
  0x45024000c080618700042c80086de32c010208001cf4508d8802e0808cab0017dc803249afc8006c0800b11112040809408016ed073758803c08dae0022e08021dd000d1480540803b1b001bcc803c0801f5100141c80a2080010d04956080607eb3a00110046400039a07bf9c015c08010913cfd2c80140c66a4002a08389c50000e880060805b2b0006a48022080004f080060d03aab900320806a91002a34803a23103000020800d8b0a9bc480240dab4c008408000590800071050d65001c02897400020801a111410a0802a05d76c009440e48c009c0805c4d0002f4802a239e9800c20874795000194805a0801d63045b20802808001a503e5b0811c1009a8007c08000e94672e080920955e0700002c80240800f4715f4f4811e080014b0bb78882e8029d7803329d555400b2080001708000616b4ea10066136b9c002613a858008a05006c002e0571f8002c08004270cc2008022,
  0x25f98001a07bb3c007c3cef64001e084b40002a08016d9002d24801204cc3800620800dd3006914801c01d8a4003c11433c002c05b534001c3d49c400f0080023b04a57480680800943231efc824408000bf10fe24804a092b8800040802f4b0014d0803e08038330025cc8064080229f0012b48026031220000a0800e3b028b6c801208049970007f881c41d9c2000520801517059ea48012037f08001a08000ef0118c4800aa78ad00018080044f0949e0801439e948006a06e40c01b21ffe8000300822e830000a0803a0801d7d008c1c802a08001fd080032900e26900bc0801c2b0100a080d807ecd0027c0803bf50156f882640801dc503c130809c080043f1840b880700801f1b0008e8804808001a5080bc880300ae2b800a226706c0006083ef8008408047c3009ab0803208005299b61bc80e83e8b3c001a08080e70151e88028485d48002a,
  0x800eb90099248012080051b0115088002080565d0017a4800c0c1ae4003a080085d0035b8802a0802f810006b4807408059b101151c803c4de78400ee399ca80192084b37100003c808c2b6024002841562c00500800a7f00dd2c80b80368c400080800841010dbc800c080202705645c804e096308000c080122917b25080820802fdb007284811608082cf005980804c080760f00643881d0080b32700477882f41353e0000c08004fd220d08807c080094f06f2d08032080dd0f000a04801c0800853a0cc2c80305238fc00aa08007510cf8008144678e3800240800e7d002530803604dc440046080273701e13880060800c7769e04c8054080735b014cdc8024080b393000d5c802a070368000608103e500480c80420800b572f194880b40848493000330803008108b3002010805c0a5c680060080762d008d68828e3b9cbc047a17324800180ae2380004100005906d3b08050036c500004,
  0x80535d02cb48811a0800125080026500dffd05320800083080010f02ee01007a080078b002d2c801208005fb034a08809608000e504a45c80b20d6008000611e35c000801ad2c002a08002f9005e28804e21c844000a08015830388f8801208d972f00003c80ea080222100d7408042080aee9000924803c08176f3001be4802a080010102fd308048335460001a0800d810492dc8076080007104f440805001dda0007e58db640018085cef100022c809c08002f50642048010080043f034134802a08018a704906880602f5ae80006080748d001bb480a80800295009174812c04382401380800101016b248026081912d001118804607e3b40032081f499001648802408001f708005ab007461002e0638c401b80804969018cdc805e0800b2d0acd58802a0810d810017ac80e0028b4c00280803871001704800e080102b12e2b8826e08028670623048170080036d005224813808572b70000dc8036080bc410046c0801209ddbc004c6c95f400cc,
  0x80a309000988803c03197000160800a7b00c7d480300800301005f6480840800fa7040194801437054400d0082bf8100056480f2080e9000420820821000124801001af340038811e4c0076080097704d79080480800ffd000f0080120801a1700554480241e600c00380800683006464805408085d50004f4803a0801ee3002da88224080052f0094c0805e0801cb50025d4801e0e3088002c0e8ab0000a080d98b000a74805c08000a3031cf480161000107037f38802a87707400d215d080005490f048003611319c04b01aacb40050080bcb900037c80589ed9b4000c08041bf01c5b4800803dd9c001e08004690384288030763d6800284a7588000e4773dc00303f6ed4002a15323800c601c0ac002808c3adf00003c804a080417b008df880760800a312fbd4c81500d2eac004a08e978007008010252b3ae88006ab14040062,
  0x20a1c001808004fd01a2e48040076254002c043564001e0800e17019c48800608000e903605c80a00f8c3401284788f4022c0800a97039864800208024d70015d0823a080500303085c80c405565c000208008cb146590800a0aac1c00683961540004037b9c00360806f830144a880020dc86400fa0800089060480801e08001df01b57c808608002d70cdaa880420822e7d00022c8010080130702d7bc804e12ba4800b4039db00054084c6b1000318806e05681c013e022330041a4cb29c00a004dbd402de08023e3004220805ab85ddc005e056850003285f594004c02886c003c0823f1b00020480425a1d88003e1bd70c003007ea0400160800d79101370804e080127d06d70480020e2c300012080009d02dcbc80520801ecb15b688801e664b9c0038080632f005c3c807c4a3ebc00ce080045d043ec88480,
  0x8004070ae6c0810e080026500627c800ead3588004608050c9001884801e03504000320804dfb0004f4800c6d2bbc005808004432358b48054080114700732c83f203aca800be7621140026a7ef40002a08000a7075bec806a0268380038255958009065b0e8023a0222c4000a01b600001e088c94d000024800e02c008019c0800685163a7080ec08021c10076e8801808003350101d88024026660003008003598d6ec080228ef25400302d75e40048080037300ed0c80061999800060080634300024080540800eb90c9df8846e0fc90c00023da6780010080bfd50018d88030080060d709c38804a01bb9c00160800fe933e59880549ed1b00074a2c4280096080ebb1002d0480181b298c000a080429703481883360800f0b4ee01c808008001cd0ae64480360803ec90004a080243745b800180826a3d000088801e02fd1c0030,
  0x8001e700f064801c0530f400b002927c000609d5f8000a0fb3c400264da7780004a66200002a4d451c00080477bc001e0468e0013823d470004c03874800c602b0bc012c154d4c00e60c96e800cc1b5cf00142080120d0a5f6c82c60800977006b0080280839ce3000150809e08018f51b1c94801e0800f170aa42880820db264004e1383780192080406700e3648012374010002c08161d7000958802408006a1006b30802a0800f4702ed548058080040f04086c800e080374500de10805a861cac001c08f9ac003e0efeb8003608006531e003483907034ec00d6080123720fbb0801a1c9e2c001c4ab1c40092097515d000020800601ee7400400805fe70005c4801e080d459000228801a02a04402bc08001cf1c7eec802608381890004a080780801307007930800a080b0fb0002dc8048080023b00a71c8126,
  0x8002a536a94883720bbf8401020803d1f0247c08052080047f01905c800808988db0000dc805a080035f080040f00b1f9003a29a9e40068048464001608018e5000f48806e0387dc00040806493012c848006080026944a8e8801208000df01104c800808d4f4100001480940801625000da481320ea5580152019844000611cd6800820ee1dc00ae046e48015c01bb7000c208d57402ca038218014e0824abb00044480208b76740010023e740020080a3fd000be4807e080084131166080700800edb3e2ec0801410a7980066335a4c0076080161307f620803008002dd223980800e05a574004c17f51400323327580010080134304f1b8806c08394ed00021082182f8cc001d80627f000181c1820005ad3d4cc0026517ea0005208028610cfbc483c6124e900144080582b001c38803852b3b8008408004bd0190108012,
  0x80020908436c803808005a7028454807008001c1008b748050080214f07cc04803a080051b1752608006040b9c005008013df005ca4801c08004490ed21c801e08006a300e7c0802402c9880056084b1370000ac804c18c144010808071c300483c807e0809f91001c9881260f708c016e08004431ce300800e15187c0460ab2184000803062c011e0800649033e58802cbf738000c0080259d002c0080126df834002e080044f010c80803e083fa150001cc803c0941e57000014804008015050f33e480620800905b8a2d8800608742730001c480600802b33007ffc80244d416c001e0800853423c68800c43bc200058080562f005cd0806e1b3c1c003c866cbc0034080062b0930fc802608a536d0000288034080aa8d006240802a650cc400a808001010242f48050224fb40094080023901f0a4811c08004c102068c81445b6c7c00701373c401940881ce900001c80a60800065086c40808c,
  0x2df93800fc080150500e8a080060825bcb00007c808808004635c6f048042080134f2bbd8080a408018a70152c8812a676f4400a80802345000b04803c0800cbb053f348014081e8650001f4808e08015b5001458800c0800cb900aa40805634c22c0022c94b3000540377880042025794006e99b4f8043c08483bf000390803e08028c100b14480d6051ca8004a080334100470c809aaff56000140807dd5001288805a081579900092c80100802b550152dc80860800dfd00486880880813ef10021a8808c080ca9f0004f0802e080006b05165481400800d8d002944803c0bf4c45000004804e08005518a35c0811e08008f901e51c8036028e480012093255300003c80300800f5b0430d4805a0800dc701062080180858fe1000030833e4ae52c00b29440d00108080d9ff001d40810a1fe51400ae076c30018ca575f8008a08004815af7b480067194f800760809e3b0004a480423b7c780072,
  0x80332f003a3480be6211c8015c8f721004f808000291ac3408288bc44b000380b3bc0000601adc4002242cab0001228a994003c080159b0662048042080a529000210804201a01c002408000b5a8fbc4805c81256c000608661e7000040803c209de800720e4cc4002a080038b00b330801e08014a105a1648036123d480042bf861c00300806be1001bdc801c0800b9b577ca4803208ea809000028800c0800623005e3080f6081f2c100142c866c080177704d7ac80d2100006d08b19880120812a4002801a9dc00122369100002080536301d98480708ce65c00061450e0002408002e702abb88024179670000c047028004208a6cc007a327940001608002cf0204fc8024080906d0002348002029ba80036132d3400fa09505800540800191020340806008000250ddd008012d7db7c005a5788380008,
  0x1b8cb80050080059f021578804e01dbfc004c0806e290015b48020080020b18b6cc801c8c8f2c000c080380b000744802a080058f00756080140803085000c988030046988005e8858940044b64c44001e0800185818ae8801c080036d00bd60804e08001c95cbe2480ba07c8900032028dcc007c0800503016dc4825e08003a9621228805a19755c02b808046810074f480500804409006e148138378c7c0058ba98340018ac11540018084ed6700009c809208329bd0008b08006080189d0f4de48018165164004225427000520800223034a4c806e0825e010002f0801c080302300d638802a080615500438c80a8077d6c008004008400662b1768001e080161b0f9bb480660233600010080042d5aea00802004dbc0000c08000fb00fae8808a080246b001a2c8046d6783800d408008330fbf208096080bd59005b34803a081d1fb0003c0800c1779780062,
  0x815a210006e880a811def80016045414001a08002570329d881800843421000278800a08e2e01000054803008013f308511c801a1e2360007cb7cfd8002418afe0002008184a900046081540e21580002080095f2605e48100084ff4300017480a208031ff05faf0805c0812ccb001088801218cd9c03f40800ae75e0d64804e080037307413082be5a537c00aa0efbc0004205e03c00047ec24c000208009d900553080280801645006f60806018eca0001208007c3001d94800e080d2610013a08016080492b005c348044080d825001dcc802a08006070530a8803605045c0054080398b0008cc806a080356f002250805c08003a1030cc880e41da2f00078080017553bc00802e588744003c08001610215c48014265bdc050a0907f0022e080b9d100259c80880805b97000e94803608034d3000fa8800c0801697023d00801e83e2cc006c08009ad162ce480140832f1b00023c8016,
  0x789b4002a38e8c00066080103d0303fc805a10dac0007808085d50004508230085effd0001f08028953a60002a0800ceb00699c8012021df80024080029501d0a0800e080048b129f8c8064080154100186c800202300801720800f0d02028c815808071ad011104800a08002f5144ed080360c816c0062041d2000282cc13000e0080120d061d30805a8642e4009c1e538401202a6af4010003a17c0044088ffbf00001c802822c2240092080f485003788801635262c001e080006d080010d0483010014258938010603de0c0008080143b002134801808046d3029e1c80040840c2d0001ec8042080236300a2008054043938005a0806d0d00333c804a2a389002560f1914013a0d535002a619d48c001208013f92b6880800408003d708007db003ee9002667e73c00a6088cf2f00006081b808aaf0005416734800101543c80038,
  0x82c89f000078810408001390136a080540824e950002d881300800d0301c66880b6099bd430000148012ca48e8009c080079d001eb0804207e194004608020ef105180800c92f088008c08004ff1623b080c40d77d8014c049bb001a80801f1b039de080681efe5002d67158340018082fcc500005c806ac1e06000600802753032820801e0800a670023648018042b6400560775d8004608006c5908bd4803c080022302097c803c080aa1500021c8008080fb7d0001fc800a4a0d180084881760000c23d618001a093dfdd00002c80102d063c0014128ad40030080469d04acb480f60d5d0002e0082a6310000c08128147cb000b41de8b800341aaba000260e8b34000a647940005020fc600034085c3ab00004880920800b3f001d84800c080468b01adec801e08005cb0141408028111ed001701e4b7000ae082bb4d00007c8010,
  0x1e532c00060a28c0004008001c1045540800208056170084648100080102b00198c83360858a8d000090804808003b31b41408006080015b08003d7047bbd0008087a6ab00016c81cc081ca71000084808608005bf003500802807791001e60802a9d000ad48098080775f00088481d408152c9000304800a17e8d8001808002f922fde8805c080018d02e2b08006080125f07bd7c801208014a130ea20805267e33c003c0a67ac00080800edb01ebec80180f75040148083b33b00030c815c4c16f400200805dad01d5c4804805488c01ea0805d0b010ff8815008000c101b76881d00800ed53d9a38807e08106d9000b74800c02600c001608020b1002118802608000e501ba9480363e8720000a5d714c0030057ce4002608001df0167608064cccb58001e02457c0032080834100e49880307ce4e8002808003cb01fc6883360804e5f0291e4800e0dd600001008291550005a080187257300024,
  0x8000ef0bd43c816204d3b001500be75001ea038d54000608009710c7290806c080101f0045788032028b7400660802669014f78801e02c3e4003a08000a708002b3028909004839ad2800082028b8004008035410072188008080013301b148858c031fb000d408006fb0447388096022b94000a7451b8005613b16c003408023b100821480480804633033ef480061bc0480018060ac80006080e0f900339c800633f8700086038a14002a080083f0091f0813008040df05967082160da16c00240800599325ecc800808011ef00ce5c8034382e24001a0f6c70003408083cb000648803e083b12b00004c804e073f900042080f2090001e480400800557185cac805604c0a000be0800c9d0218ac81f876b17400ce256d9800220f5ff4004408009590049fc804e17ad10002a080b9c004e12a90000488730700192,
  0x708540078c73cbc000213d7880004080135700f75080080812ec50000e080060800a97055b3480b4080120d40d7048016080015d050a00805c0832d800c4080e16d000840803c0822b11000798808c08071c3002ff0818a080040f011c1c80b6044ad0013c08185ef0007f88008080187714b028802a080195b01c44480280802e39035c6480080f1bec00d80801d1b0e9d74802e0250f8000e069cd40054045a6404e616c4a80114080038b0072d080188f8d800034080160f00148880120802b6d02d33c8012081614700087080182318a00074044b88000a080282100495c802a08040a90004508008085973d0001408012080006108491c80040801e130007d4803038000034d2254802a547020008008004cf12d22083040802be70028088074082df000280c2d6000660cc72c005c080fb1b001394802a625898000a080292301371c800608082090050288008080245f0683388042,
  0x800a93030c7884260a848c006e03f2c0001e0bfa4c0034040ddc001a085f36f000028801e02ba5c0058097f73b00000c80320813cb5000338817408001f78413908012080c49d0007248042168548002e08000bf03bb1480aa0800209008ea880461dbf1400140216ec009a0802287006c30801434eef800042d42c0005a08042f1008c0480546a14e400f6082b5830005e88132027d2c03d408407cb00022c801008013c3046a64800c05403c00127e7110007a08049b5001724800c081378d0020fc801808bf53d00002c802e08004550e005881680809b590006a883141cf780001204973c001e5a3b60000a08000a70337d4803208172630000c88012080683b00023c805a08021950d0f10800409ea9c7000018801a0800d010019c480407449b400124add500080037bb00046080004f1b429c827c2a7f140320080a5df002e6c803008927eb0000d48010,
  0x6174c002a0800fe910eaf8807ad9fab400121cff9000420f6254002403dcf4002e08070e501e2588036087e25d000024800e0219e0000c04a49800be6b03dc0192080122b001ae880bc080059f0625708018275680002408a1a7f000028803a081a029001a3483300800de50045fc806063126c005001c994005a080075745547080120803e870024bc8018080314b0012a4804222e15800060812b2300064c8030044ccc00960803f4100106080ba10ec8c0006084e2650001a08012021824004ed94c20003c08001df080040900cd29005e0801aad0097ec80e0063f6400d608001a300b10080320c62cc002801e0240050024cdc001608011d70ece8080060800f7f0103ec81380801639008c7c80e408021b50228e480260d0130002e080004708000e306ab3d00ce08000290593f880542daa9000b215936c02280829c23000534822e05e140006c,
  0x8052c30034b8809a0810189004dc4800e2d3878001c118f50000c08003b30079c88048091908001a1828240004061bcc00120999fb1000018802a090a3a50000248062080b1790017b080280e97c0016808010af0d62f082123d8e3c001208027af059b78804e08c3493000044806a66ba18005a0b57dc01140821dbb000b0482a883c5fc000a080037302df7880140433f0001c07cc38006e08000c50b2384800a0660480158080605f00038881f20801aa7000974801e08008150e7658801c0800a7f02c760804824b670009e0801d3f01eb3c801808045490195d480e2234660001e081836d001e2481be080155f06f098803095a418002e080299b0595a48050080e17700178c80169ea2a0003e02faec001608000df11cf58802402cd3000360800419080043f011d9d003c1a74d4001203a99800620802c5700260c83f008aef2f000034814e09ee1a900001881b6,
  0x24fc28008804af5800120213e40030048abc000808020ab016e14804201ade0002205970c000208d42800ca080964005c08404ff000184800608008830200808072b3a58c00300805a290002ec805a0cd71800300801517052dc8806c0368b0008208004eb020e5c80184a5e9c004458979c02560309d80032080041b05818482ca0815451003170808208001f308002830374ad00140fe78c0048080340f002aec800408007c9bfc8bc801a08086f50002d8802e4408a401203dd544005c08018ad141acc8148080f017004fd48036080177b1cf15880320401fc0064080025100e6c480380814c450016248022080266f001b4880380376580090933f88001209925c50000148012022550000a01f13400780835797000054806e2a221000a231216c0354019a9c011808021f500a40481d608003ad02d718803a464c04000e,
  0x800065028a1c802c0988a5b00001c802809537c00ae085f76b000138804408006d300c170818a08000f16c551480d808006bb00cb34802a27aae8006242db64007808212e90001cc864204d7a000063f9f14000ab0448000140801e49002638801008b02ff00001880140b7a9000120bbc2f1000004815008353e1000464807e0800a756a80d080420801b3100170c804608000fb080010f04bb41003c081b9f7000168801206798c000c055f14002a14896800240b247000480a9ce000120887eff000024803e3730c000726cf29c00b80811d770008dc8084032154001208008e9045cc080240804d9501b348802c08017d5020f20804208001cf3d8acc8040089e1b9000024805c39cd94000a0800b5d00a4108048201cc00060080058f03d08080de0802d7100d9bc835413664401380eb734010e75195000140435e8004e01d134002408498bb000034801e,
  0x39aac8003008017cb01c01880a00801f91000c48801a09ad240070b37fcc001e209fb803aa0802e2500090482ac33b234001e080336b009350801008001f701a010800208004c70b6b34803c05f2e40076085c38003c1000011080017511e8f1004a09f3f400a205b8f8006422bb1000180800d85009000807837905000d8087f5bb000060804eca5a2c00200805461001a9c8078ae81a400760800d3f00175880260253b400040ff06c00060800067071e08804802d408016a16a2fc00d0122694032c080090509688c81864a71a0011e01cb24006e0811f59004268801608003e5a09b2480a8080bee7000e4c809008003cb019dc4803c443274002c08014750014ec802a0802c9f0058e8807085ed38003e080585d000ecc80120800095021cb880600800a6f0068c8800a08037df0009e4803e0b11480012af0ae40016c473b80036,
  0x812ca300083880720e3264000c0802b3f001aa480120825eeb000ea8808404eca0000ccefa380060322ec8000a0801c2d014fc480061e8478006008075e50160f88096b5359c005a08001250a4358801e079c5c0014080023300b02c8048082f86f00032c800a8adb0000a80821b7b000e108008060ca000181d657000d00c6390008c2f703803be700d94010a0d133800c4080002f08000ad0d836100f82e9f7000960998fc005459b534002e020280007404910800420800827018934817e02b878003207019c00280bb08c00200805f3500055c805a0a111000060adc8c000c080006705e16c800a2694a8006650b3d4001e0805921000d50800609dbfc006852cdd4004c3cd50c02762cf9700048081008d004d408026080296500e98480300809ebd0001e4804c0a905a500000c80aa,
  0x800035080031d0497a1026a5f3eec02580803d85001bcc800e080099b005540802808001e708cfd08008115ee000040872d8b0000a880540800eed11d390801a0804c210006448078081a6e700019c804e08003fb01a390802e0803e0f028dc4801a251d200024080273701f5688040d2265800180800a995b360882f41000067022c80818c08045ad018a3880320801b41001d9c803603233800180ad224900000880a205e2a40066973d780238080075702b908800c020b5000800800a970045b0800c0800949012b4880c405043000ea080433300a22480600c1d94002a0823c83000528805c18aeb00024092618002e08001b7409224804a0282e8003c0812f4f000160822c03268804b00800f6b00d0c8800801cbc8003a081370b0015cc8018080327b0476f4804a0800dff2d4ae080ac08000f108002c5010c990014d3eaa000540831f610000b880600813e650014c88004345150000809c8e0000c,
  0x6d9bd801f8080044f009d68803287b88400220850800032080d099000b8c800c08382c10005b480ee08002d72ba6b8800602894400720800f473b06588002080db43000c948022081eb6b000270801833f0c00002080006d367d9c80d00820d2500009c803208009f5004778803c0810f610021408006082425d0001ac805e0800eb71249f8802a0801327013efc802c0809103001a848024552a1c00d23887e000ccac30d801120800af321b214816a08125f50018b083060800fad14ef54803a0315f0000803b7400028080005908003b309dad1004e3de594001e08098b1000288801a84a15400640a296c00600800de50dd1e480624c4af8001e07a5240246c01070000a086c2a100003c8002262178006634c3840010080041906642c801e0808321008070800808075eb00770080100802653013e6080607175a0000c0801b2f001638805a08007db00c4bc80c6080f5c900043880b4,
  0x1eff0004a0800dcd4ebfb4801c2c798403da0496300036080184900d9dc80580d041c0096809328011a08aec8f0000248078ad85b4029c09f460b000014800a08012d10267788012453eac001a0800e950edf20801008001f30ad7008080b2d800004815d1f0003408036cd043908802004bea800280806871004278808a080095f0856148140080420701b67c8006080274d01359880a2a736a401bc080ab050006ec82d03df6840042080035b0ce5b88028080062b07852880900254880036020b8c0032363ec8001608004e10bc91c801208146a500175880b6035354004004f92c02ee080005304386080422113bc00c202f128001213166c000c1aaf4400900c15f5b00000480c008038330019dc80520800f6707a83880260800f2504c25c803409e154003c0876a6900006c8020080062f806774807608032750669c0802672be9c01ae,
  0x800233013ba88012080010f06b1fc801807e24c001a5f24900082860754002008186b3000994800c0800259093e74800a239a00005408000e90df9388068027ea80030082c52d0001b880300c5a98000a080357701842c801a0800db7049880808a0d4bf40024052edc000c08054df000f64801808002c5011dac80be3d36e000a40d3dc800780804d650063e8819e0803c7100061c8088080015d0175bc807205a55800a8080ce930026e880506e1338002a08016f90195a4826208002e30a8ff08242080474b0010cc8004682524004208000b503ab608032d6220c014e080007108002f90a81214054085f21b000048800e0810e4900010c800c0dc57c00e2168b40000e080766900f43480d20801d5d149680800a0252b400068026e00026082452d00055c8006062be8002e5f17d400bc3c59e4008208062fb0041d0803e0839f9b00006480160805cbd000be8806c,
  0x4f0a6000d014fd0000060d626c00c608357fd000228805c07093000129d2f1c0060083dd3f0003048016080224f0fc120800230349400c40800e5d0032c4804a0800761004e8080ac080909d0085c88036245e7402660804be501d690852e019b44000c02abd4003ac908e8001e0800035514aac8018080585b00036c809c08068d7002b2c8032119600000403a4e80026082378300044c80cc080202d005e64808808000c7080013d38db65004ab6e5b0005e08029210020ac803c08005d108006bb0058ed000e080016108001df0de161401e1be1a4000c08264e50000c4801002c1b400180b07e400cccf0f2400360800805004c98801e08011c3011ba4803008006fb09f27c80800800443003f1c80280d00bc00060265800036080187103117c8056d08118010c0800b3f112770883408054fd0002e880260803e77007db48016080025734173080260800fe900a51480120cdc000004,
  0x2e6a60000c48d828003c080124700a9308028080770500b4c080aa0802c770032cc801c5503ec003c0801d230020dc80b6593590000608004fd00337c803a10a01000022f49dc00903c232400060988a0001e080a62500067c8052049440001e0802113008f1c8008083bf87000064804e0824d3100015880401766e8001e06eb4400420808c0b001d2882fc080a7d1000ce0813c24d5a8000208001f7277c8480360801acf007f1880760805c7d00089480380c87ec01e68bcd9000248b0a380316bf9514000c080008b08000fb0ce3f500741cf2d40006080236b008270801c0800755961e488020087142f000038801809a86800465bb53400cc081d9c30009e4800c0f6ffc00ba08000a3080026513a809003604dfac00420b308802425cf83400b8080560b000fcc804e080008908000b5021049001208000a308025c804808015290037148014206fd4001e,
  0x93798c000608021c104614080541bae7800320801b4704ca24802895097c000e080690d00155880a0080007f08000831215a9011c08198af0004d0801c1fd9e8002c0800a1f002b40802e179ea40026059348004208699070000bc8024082f7ef000244800a6f0108003c90ccc0000c084ecbb0001c8808408007db1d69a0808c08362830007d882b2080009708005290283e5039408004a9048774807a32ccc800520c65f4018c1bc63c002c18bb6c00180807e2b0075dc80641eb22c00020891f43000028800c08009f70028608010331140003e080028d006e8c8022080253100138080140a273cb000008805426bfd0005e0a1c1c004202655000ea01cddc00300800035049b24803e4069c0007e3d63340082399b400258080a6910037b0813a16789c018453585403b46476dc004a08000df0108e880069673ac0004081b91f00009c8032,
  0x3ccac002288b960003e0811f75000584800408001c908004630137ad002c08002bd00df4c803415636c0080080920300cfd481a4080491900419c806c0802635011d14808a0ade22100000880f602f75c06224948980018080210d026f88806e080074f26ca4480181311ac000a136d58000c0dca70001ad6d3b40004028a4c00140800745027cd480280804e950018cc801e083c4f7000060803c0802abb005bc8808a03efac00805e8bfc0016244098001e06eb1401e88cea24017e08001990224a0802003b960002424321800300839a8000c6d33a0001201bebc002e141de000508900c0001222bea400be827d60001e0800ceb0011dc800608005db005868803808002830467d880cc588830019e23644c04028b291000163b586c001e080052f5af708803e0cba423000004803c0533fc0034,
  0x805fcf01fcec802008005990137bc80ee080264b00ea0081200800463011940835401e048005008691b10000e883fc02c080002808022670008108056080002b08002e30cb84d00160817423002c8880440800d01053e708018842260001608004cf0da97c802608032a700cf38803c051670000608005150050e480a0040cec005a0ff270003e0800641225484806c080574d001dcc800a02a3a800180800a21166a58802a080006d07b3e4800e900ea8000c088937b0000508046080531500030c803205d160001e2c513c005208000c108002b305934101027f78bc00840960f2500000c81fa086c4270000408006387c04016612d78802ae2eeb9c001008010510022a480509ef464003a08149590014b882f4048270002a0800a5700dc8c8014035804000a360420005408000f108001991b2ef900ce0800107176114802a08018eb0009e8800c080024108003d100d6d1010c34b1f8000c0800e2100fc00800e,
  0x7185e400600820e1900143480320d08f8006408012b9003c30805408004cf003f788078268038004a080135700203c806c081189d00060480043d7844000e4be6680024080038f49d1e08010080085f008340800c080438d0027a8800608010e7014d9c80060807655000450808003b8f0017e0f96cc0024080010d08001c914f2bd004e1d78700024233bc8004a0800dcd00994482da084d20061a0800067149b64801c1221b4000e08085db00f4488060029b8800100802b9900181880080460d800300800dd5167e48808e0802a1d00e01c801208000fb080028100e179001e080075708019c806603348000120a602c00261783f00010080510d006570804e07602c006c0800aed2286fc8002069dd800280801c09006138800808447110002f8809606285400361a4e8000220800cbb01800c801e08006a3036f00801a6b32c4000608008f5002e40803408009a3018708801e,
  0x800fd1180c00800c0800cb3002748802c1ff8d000040818b8002608005c001803a90c000a0bb75800080803aa9038918800a0807a05016f5c80600807f87001404800c143cdc00440bf2ab30000048064116fc4001a08045c7000368800ad679f4010a080586f00e47080041a8c9802f4080030150802080860809b6f00c89c81661bf6a800662ee41403e60261500058080019908002bd0102c1008614092c002208007cd007410802c021d58000c0888e01000080804008000a308000e9096301000e07b4fc0060031d84002e08a535f0000188030080025100cb2880200809581007c28800a08018670087cc807471672c0052208c6801b808eb080558742d68002a08001c90128d48028106b9c000cbd9e4c001408111710013fc8024080067f808aa4808e0800bb902b26080660800301011b14801402785c004e0c7670002408357d90000888046,
  0x36ef0003a08052a500a014802aaa0838000860e348002a47087c000a606cf00032080038b11a62c801e080036d041030802a0c51f4003c0808ecf012364802402b82c0022082cb1b000978804e08002a50062c4801e0bbe600042897d7400380a90fc006a080047f038b08800c0800aab001740800606bc7c00385c8574006a08005b3095970805a08008e1027f24847401b59400c00801c3d00c744808c04f1bc00e411adb4005208007c3006a50805008023b100ba5080480802e850075e080540446c8002a08001673ee2ac834c052bcc000e08000c13aaff08004080e609000eb8800c01a9d000360fc72c0032080d265000b808034140988004a2e834c0042028a00000c14300800a834d3980018425e1800ee0d58c4008c0807211001f9c83f0080293f003b9c803c8c268400220800493799878806c,
  0x8006b902731c802a280d80000a225cb4003808145ed00300480ac73350c001e129af800cc08003b9034950803cdadc78002405feb000300800257013590801a09485f5000034801c08041bd002fdc8056321358004cc32400001261caf40014aa230c0148081407700369c80320ee0c001120800829063864826c0800dd5006bb48400130be4001a01eef00022080005923697c8056041f60002e080082700ad34801808018e5001104807e0b281800360800b110075b480900802b4b0041f480740802f2903718c804008001c10198cc80360815d450000d88008093c039000028801e14e27c0012080068512a508806a0800be9014c04808a2156a0006e0805747000d3c801c01e3fc000c0804fdb0211bc800208001070c9710806c0d7f1800a8083a51d0002a88264080340106754082149bbff803ec080028d255dc0803420ef68002c38038000a8,
  0x1410b4005408090170004a480361a9ef800c008016eb001458805408023030d9770801e081b26b0009fc80200800347010acc804e02e9b800180637a8003008333800160a383bb00000c80020a0ef8016c035f4002ee0800f53049164828a08037a300a1b080fa0378cc000e0da24000300800a8552fee0803a080050b305d9c80240937d4009c033c8400148e02c40082406140007a0ac16c00468bd4c00012080032b12816c80087889cc00a01c1ba400fe0800095c2daf080580800dfd2d32a080080800eb7006290803c0800bcf27abe88048069898000c021d30001e06aa3c002e0396a80050085ab390000588004080a93900039081b808001c104dcc081e00801f4905a680840201e73c009623e910007c08003133a92a8801a0800fb300fecc80d8082e7b30000d48040080014b1ea224804a0800fd9033e2080be0808dad00540c8008,
  0x80aae90004888004080db730007e0803008002571d1600809204fa14008408055a9025bac801c08044bd00785480422d0c4800c80b10feb000008809604934c02260b8cb0000808064c7002c00806008002cf0098c0800a0800d85019b6c800e08027af00e3b0804c080195b002b688078080512300a338803e08021590172dc829408007d3033eb4805408001cf0b90e4807e08000e508003e50143c1022e225eec00165ef4e800120a386c00480800ed1032d0c802c08013ed002b6c805a081ec9b000088802808005f3026b08804e080931f00bba480601eb5bc005a6b96b8000208017d50c7a248016745278000c4352d000320800d4f008b0c804208001ebb34b3880b205856c00380806b5f000bbc800402be8400ce69c43002382b3f8003624aff2c000c0802c35018fc4821608000a308000f103447900f00a9bb8000608012fd00229c800a08000ad054a388054036930001a23c60c00b8,
  0x80006707c500800808001254a92d080e20800469532c2c80240619ec00060804e3d001f68805408035c302f2508006021c3c0008021fbc002e1906380054080d3eb000630813808017f5009f60803c080cbd70026e88002085ec9d00002c80a204ce2000060809467008354822018fcfc0026080d0ab00015884849ca8c000200800c25001900802808007eb012ed0800c08006bb017d4880480dfd58001ac2c554015c5855bc008e0800017113a00800c087176d00019880740800c5f053300801020b560001acd396c007002640c00ba08001b1080037300dc39006e08a148b00004c807c08b13dd000024816ed599a8008c080022d0800377034ab100180801cf3022820802e338cac006004f02c001a08337ff00023080ac08002cf09f91880080804dc90012e880760802291018d14800608038ff02d930802c4631780112080031d00ef94836251a7300006080104004c080007f0427d48032,
  0x5cbbf000d21146fc000e04b0d000360804e530008b4800c08067bd00d2c480060808fad00adc0802808e710001e0295a40018082a3df000864806e08474e5000038804208019a90046dc809002f4c4004608006c5008fb8813208092ab00281480bc0804ecd03ae5c807e08006790051a0812c080016f035848816608039910009b48014080b21500836c806a080025f018c00800e32d1ac003a08004a30197d0805a0816abd0000b480320803b7b0004d880783318280004080008b08000c507aca100621c98c4001e6bf7e0001608301090000fc803c12c77400720851457000108802a08001750112ec82f00322f40174d5a3240046081dce100027080240802011010e78808408001df0082e08012822774000e038b60004c08008f5003a9880bc41add00156080279500fadc819e4866c80046080016f038cdc806e080142f2d4840805808001c10242d08014416a08001608044c90195e4801e,
  0x8001bb020f6c849208f8803000050802a0f20240034374db4002402ac2400bc0800acf001d148022080051b111510800cbabe0800320801e3d0016048054080e125000344808e080004304da3080e0247c7000a815ce0001c008009e317d18080680809af30005908006286e64003403576c001a0800905030758811e0816fc7001b84805a08000fb080013903433900aea9496400480801cf3072eac805008002a501cbec8354450d7c0166093af8004a08037a900271c80040800779041274803e0800059080022d0c4901000408002a50330a8805008009710104a8801827818800100800a4947a4f8807208023350020ac81b2080240b07eac08006080a3090025ac80841e8c3c00460801fb50488a0802c0800b5db4ec388040d3f9f80060029598006819ab5800460800c1102a624803608002e3014c4084ec08032cb000588811a08018c1033c24806208000c1018110802408064490143a88022d81ee4002a,
  0xb8e0c001808333350000e4801803905400b4448c44006868c47c0076080ea850025f8805002e79800460903a2100003c80320804c210008488030043bc800e8084e2ed000078814046061801e402a87000720800445303e4c80540800f950021cc8012080038f0131a08002493da40096cbf1d00058345300004e08004190e4edc800208003f10073a084d80807e9b0002d0803e0605e4003a080058f445d40806808028bb02f950804e08023f90036a480161aba88001a5649c4005411b4140012060358002a16d714001217e33000340800c2f0147788036080aa3b00147c80e6689b3000ca0344f400ae08011ef018d20801209189090000248066080089f4734308012081497b00135c837808010730b2764800808188b90000c48006968f000040089280000e095546500001c800a080024b14a7508050164290013c01d9280002,
  0x801529202338801401b0e000601a2a20002a080006137c7e4804801bfa400941131e40020080595d001ef4805e0806539014fb88014b314300018b2858000240802be7000568800613aef40010080a74d00083480180823de900108c801e089f41f00006080080813435001f70821a0800b0331842c80aa67bf8803c408002e70ad580806205d59c0070255264003201bdd8002e63c84c02c4080385300053480540800aed3b80d480380800ce50cade4802808012411adc24800c08000a30ebbcc802c080074b0273dc803608179ed00245080820800a3d03126c80062f16c0002c06aeb8003624fb5401ce1dd16000040800029080013d1118890072080305504f6ec8032026470001e082519f0000948132933ef0046208003590067fc803015767c004236a0e800100800779003b88807208078850002048006080df990012488032080050b0038cc80220813c7f000f9080ba,
  0x241b8002808006cd04dfe880140801e25001c308186080098908649480421e4c4000520f597c003c7c19640080086492b0000dc81cc08000c74a62bc813e080006708001990fa4d10024080020b080061100b899000608001372b401c80080800d2d0347bc800608026b3003a60802e080032b01c32c802c09f6740088090e85100003c805422067401dc1af374007c045234000ed921d8004c080ab0d000c90805008016d900e3908450080671f0007f0802208c1b4000c20be9c00604a2374003e08003f100b258802a023894002805883c00260819def001a98801608065b900054c8078019c74001806d44c00a2080069d010ba8807a0803e0f00bd8c802e080135700fbe8801e080a2950004d4802008071510019dc80301fe37c017412fb9c031608011e70053e88054083d8850001b082180800cbb05a6e080fa2038d4004ebc1570019e080028d080029501c38d0012080004fa382708054,
  0x803a870027988064045c00010408018e502e508806408036e9002eb08072103284001804848c0014080013901a2b48010d444d4003e08e12b10000288022b3c82c018c03d64400960852a950000f08276ccbb2c00120392400270080017b027de0811a6b5dac002c367ba4000ad7cdc0000c0801a6b0054d8804e5037cc0060d65a4400383b22d4001e080017f043120803c62d92800480a834d7000008802e03d794007466a8a4001208017ff002e30807e0a0de40024089d1ef00003480c602fba0006c0800b2300c41881ea080092b00792c80020debf000341c30c800d808171f500061881f208000671dc60480060defd800260801db3003064801e01dc20006c080f769000118801204b664004208000e308001b70c5ea1002e99800401e208168c10016008280186300001214ef7400140c93c40036,
  0x8014e70015b880160800599903e64803c109af4002008008cb0a8efc8036080c6910001588028555fa800060869727000174802606c67003dc0800f59007b4880da08085090033bc80ac0801f85001e3c80cc10191c015e08004190041a880fa0800fb3004adc814a0800a1f002910800606d2cc003208000830800191230c81007203b69c00040800a5759943c801e08314a1000378801a42927400060800425078fc8803c08000a310a360800a08084f700021c800e086080900013080040831009000048809808001af08006a30087c9004808055c90007b8804c0df530002c0901d8010e080024b1b1e34801e0800cfb44b5e085fa08000e5018e54800a0981c31000018800608017c91a94cc803e041410000a05463c00aa240ec80066c9fe4401c008d678300003c8044080380b006a1c804c080085d004974805608004cd448db080d24586d40004709b54001a080006b02b9d080040800ad9004698804e053ea40002,
  0x48948072c8b04d0006e17878c0022385a7000200fd8b00042080049d00f6f48012111418002e080199915f2f4800e5176d0004608152ff000174803e0810bb30004d88004141960002407e888002a080014b01317c80260801e95000ed8801e141004001608008cb00219080140804eb50008c88160080161900130880260818b990008cc803c0800ed10870ec803442de3c000e08012790012a0807210ff9400700823d7100014481b80805701000cc48028080e3d100015c804a08002238a1e68802e08083ed00bd0c86c808001df0800841009345003c032b0400340802b7b06894c806207b9f8003a5a45fc0078080983b000174800c7ac9340008080312101d444802421860c003c0820c45000b8480b8080873500080480480801837009894801208001cf11eae8800c1c3d100012080146b17c01c8060080103f06f9cc802470713c00f2080040f9db4a080640815ddb0013688008,
  0xb1dea800120802b3d01b0fc801ea484880002173594008a08720e3000100804c05afa800aa09f07c0018080006b08002e30376c501000807cd500c6e4800e08015cd01e03880780804c070008f8801c08001756e136081160a13a40010080280d014bbc8072080048125e870802a084bab100003c80800800b89051a6c8130363174060e0800047197c20801025d580002401aa7800080802c0f048568809c2a33d000a208420550004c4801e081451b001e50801c08079d9006228802c0802f83001420806480ecf8000c318c00000e0e7dac0066080745d000cf8803a80e8cc00380f1814007c0290ac00d49ca964005e04c368006c0800f5b004e0080021a5084008808000c11526c4803e0801c2d002590810e0832bc300020c800a0854afd000240801e56a474003e0800d21005008806c156d90002a02dd1c00460876ba9000030804208f64c00a2,
  0x8012c100198c8108202ee4004a05da6000069cb2dc00ae0801b650038c8807c054000003c08002695d8d78805c02c1d000400801f010050d0801a1ff03c0094033e1c000c0b7e6400300818415000a74800c080026535e5fc8012080016108001c9028ec100da080355100d73c83ea0800d55002e888190025488000c0800101010c80803001f62003121960bc0014045134000c080128f054844803403dc14001a2fabe000c40553c800bc08ae81d000020803a080033d12c12c802a08000a305008880021886e4007e080004f08002a11d4549005409cb50007e0800dd53b9944803a089f40002408006fd685458808622073c01a408001af04943c808e0704b80230081a99500020883e25035a40012080551b00f0c0809602b11c004e2ac58800201c4518004245080c005a080002f076400806a0801b7300d98c800608002e72747a08054,
  0x80042503dad0801a20480c005e098f40002608008ad0054748016049c98006c054c900032063a4c00164ca8e0001a19ba0c00820804e2b000b28816e0d46dc0056056ea000300ab7400010081c79f0019e080680c1cd0004c08002572c9a788038028618003a081daa3001524801a02d3e00088080ef9b0069f0802a0abc5400e63c5630004808019930069e080ee0800185011dcc85a23acf4002084ba4d00018704e80002a36db0c003e082818f000170808a263464002a60f5d8001008017e9220fc880061c176c0008080f2ef001dfc800c06914c003c08009adadcac48060379664009435f45400d408009a300fd34800a0802cad0026e8804a080e66f0009f4805807e474008a080009d08000bf047b8100200736c000f608516c03f68ef10800660803d1f010eac80220800d69200178802a,
  0x1da9cc001805cf4c001e1c9dd0002a7e87540078080510d00b43c803c0800851007a1c801260a890000608588f700006c803c040c1400a80800f4f1be5d480248af09c00fe080badd001c78808208000710b5f5c80081982b400300803c0d002674806a08000473bba70815802ec60009c081abc3000188800a0396cc00142b0ab4000a01f7b8001e08001f7009d2c80ce1800005d0b880859a08042550003748004080076d096444805a06fd50000c0d83d80054a19310001208016b5111ccc818808009e3010e7c8046081be170003f0801813f3e0005073ae40000c08055850002f8802a2ba2e401a20802f09069ff080020890eb30000348006086262f00008080041e1cf8003c080001f080020b0f5d01003208005ada6ed54809479d31c015e080013902c94880ac031da00002329b5401ea1407d801b208006a340552c82524ceb800028,
  0xa7b28003426a660000e11e8f4000a080008b080010d20f79100269cd5ac0030095aec004602afa8002608562ab0001dc811461a77c0348080af4300355483420800373106190800a0800101020ab4800e0801223163400801c08010930523c8806c0800313011130807a71d16c000a0800f29001e78807238be24005a0a10d0003c08002c51032d8801e0800287122ff4808a08000b308002770662b9004259dc3c00060271f8002636857c0030171efc009a097ed80026b50ae4000ac5512800060800059043d7c80020d7168000a080d481000b7c800c080222501c04480ba08007cd09a1e8802a08012df42ac5c802a08050fb0004e0806c029298006608052970014f4801e08014b1008580800663dee4005a02394000421427dc000e025e20011a08003050076ac822e02f59003f608010e72b00f4802808002650d69bc80080d154c0004,
  0x800f43002710808a08053ab008dac800a08124750004c88020080591b000398809a08034f100129c8144080205f02a7bc80b0081708700286c81aa3648b802940df9d00156492a6c00a81574e4005ac30a0000400866d39000180805a0ef3dc00060800eb10218408054080109d3d7508800e15c72400cc0d7404001ebb26f8001602f64c004a08004eb1c4848801e05cdf400161800007368d00c05a05e1dc00300800ad900435c805c03db4400520802b990016b0802a080034700ae84801804373400669018c00120080008b157b0080783482700092084f5a300004483ba08148f3000508800a081434500042c807e7c6ae802a8080adf3000bf8802208008dd2834c4809008034bb0047dc806c0802b130057e48030080023b0800407006895007e0800065051a8081b6081dd2300053480b40800727026c948026080038b1e4420801c047a78000208dd083000014802a0805689000dd08024,
  0x80729b01768480120802351001040800a08745610000b4803c080006b0891fc8078080003b08000fb05184d0062080f1e700428081621b1c7c0094081c4950013ec80487b123c015eabb0c800de04d7bc00101bdbcc001e901230004e0808e7f000c3c805c314bc4014e29fdc0001e0800a311b522c80320809d010003e0822e5a84040010ad553c009808001cf00a47480462f1b88004e67004400fcb5fe3c000c5fa444001e4000003d2678080307fbde000180803055083df080300800565008a90804e080092535b164822a08002b3217c60807e080008301eba480b40815869000514801c080510b0014c480d202cee00002080582b017d2c803a028ea800900793080060080152b01a4d8805408005d1008be0802602998c00120800e4b0021d08028453ae0001e02520c0006080078b00cdf8806808008712f41b881b0027718002a36233c0012,
  0x13d9a400ca08048550041888032080089b07bd64800c040c0c004e0bd950000c070c5800e20800bc306b184841c0801edd0010848096080285b0033108010088cd790000308020be8a70001c161b08002c572d4000160c377400360803023007fc880721cbe7c001202436000c808002bd00613080de080032b2ec60480843455d400060832c00012305bdc002e0800287278040801803b1900164080a41d005db8801c080045d4277d08020566630025608106d9001aac825a53477001a80800137080020b00c1e1001e06597c003801b194001008000a30800107043045003c01d1b4024208ebd5f000038800608193e1000afc802e080011502f0d080ae23b50c001a0805a1f000460801e1d9354001208005b3067100800c089b5610000c88034080201100498080a8080132d2011b08126ba513c00440801f9d0007848016080336b0012f0801a092234000c,
  0x82fc5d0002dc805a6da460009608a6840002080009d08001250bdfb1008e9fa8b4034e9e1bb8002c764a20019608006550046d4807e080d493001578808c080017f01016081fc0801c730cd968806e91d38c003028918c008a0823aad001288800a0ef19c0060a0d2ec002c0e80f40018086435d00007c8010080425b0003548014ac8b0c00400811f2d003c6c800c80075400564b66d000220801d350d95b4805a08038530441a88012080032900f864821e08331a50007b8803c08001e7080026501fe2102b8081e22300019080040800a390150a880182ff26800203257a8000c0800d0f0012a0801001ae8000ba269f7c007e080013307f7108014080375d0006b880480a1278004c234cc001400f494002640d3478004608047050017348048080028301e354805a022c08008a08000f14c8a74804e04c188009c048840006c0807e050006a88026,
  0x3207a400642eb6e4001a0813d83000130804c2ce2d8000e5ad16c0010266ea40036080261500ec70801e08000a70178bc8450080a8fd00c894829c0805a01001dec81480804ffd00240c801e08004a300309080020800b93043a6c801e080024b0a4510806c081fcff0002688018ba68080048080351702ef7880100803a4b0072d88080181a18007201e03400340807dad00270c80420801fa50018d8808408008a50049e0802609a45e300001481360800fa15ddc98807a0552f40042070190000a080061f011de4802a08002ab069258802a083f1c000202435001de0a09f6500000c802a0800347008d6084fa082af790004ac800408005db335a6c801e18fa9800aa080045d022aa480ac07628400863f8ad0001e0801c09002f24808404ebec02760855f15000140800408134ef0008b8801409761000045380980014086016f00026080048c3808002408013ff005b50801e,
  0x315c8c00d608002878ab118816408002f573d7d0829e16f58401581126c40046023f5800320803b53000904802a0e1f4000a8080101f003dd0802a58264c000a080262900ce288024080013d6804c08018080042570e0f080c2082ee1d0000ec80e20801d0908a8588074946a60014a01c6c400c00800191158a94801c0800aed14c1fc809601c098005c0802635085030801c2e6e18000c0808369000420801e080179b0027cc80022ed9600076081d86100009c80f68dd54802701ffc08008a13ac040108d5972c000808008e9004b748028085568d00006c807a0291b0008a080c8db00542c803071ab9c00b20a6b1800325a5efc00820801369259d7083240802afb0070988096033b4c001404d66c006a080f7b1000240802c0801e4d093ea8804208004cf01be84803cb525240006164b60000608002653a89dc80820800d2d2a63908002,
  0x140af8004e0824997000f148012080215b00b90880640800a8103e6a0805418c4f8003037e1c8001808196490000a8800e081357d0023fc813659532000ea080c03b00773480020800101010aa88006113dac005e0800b3f001d40801813d730000e0808e0100061c80248478dc0040030f3c00c0116dfc00e408004bd007914825e203aa8011a0807b1d002e2c81d4080015d0304a4800208002d7005668805a0800d8d0082dc80120803ffd0022d0801e080c8e300162480240807ba100059c801c70677c010a0801d4b0030e0803c0372c800220801d87003954812e070a18001208016c309a8dc8060080041b15e824802a08001c91a79d08016080dbad00117c801208000830800449038b81005a07d58c007a02658800d0bfffb8008c08003df0bf72080940830dc3000978803608018d1005784801e1096b0009c050ce800508fc5d800d219acfc000a151740006e,
  0x2f60d40016080bc230007e08038080177b0093708036470bf400120807f6d0051e08012082af2f0005d48022080857b000318801a080005908000652cd44d002a3cd390002a0806e3300e2b4801e4ffae0001629bdf4004208005e7005eb08698080026b496c00810004c200001408015c100a808807608562c00300828c07000384803683472000ec0803a2b0014c8801e024964000c085ac550000c4801e080358103dfa880ac080980b001920803808006d9018470800a1f49c4000803148c000a0803ec3004d28803e04897c00ca3e6628008473182000240f7b48002a04f1040044080a21300e7048004080864d00465c802608007450ab68880580800f31008778805a080f44b0006cc80e6035728019e0802eeb005fd486d60614100036122844000e080166f003238801605a204000608246dd00087080260875a5700004480541fb5a40042315b180018,
  0x8c423c000a029eb0002a07a1fc0026023b7000ae69df7c001c090c8e900003c805c086884001208011274eb74080b80d1730000e4f9e8c00780a5ed400700802195006234802a080c23f006330809c0813bc10015d8800c080014b01a040800e08029e302215c810e084c619000038804c080017f73c3508194100003d36a048852c08000710c9330803801b4000022080374f001d1c806008096fb0002348086080013d1dfad0809a14ce5c00060489f000fe08384fd00005c801e08002230305188006bdfadc001010eedc0026080033b006a0080160800a7f00dca48038080f043001c0c807c765d7400440800ce501379c80340801087015654800808056b1005da4801c1d4bc4000802bb14007c080d9330048b48084080cb5300249c83bc19099c012406873c017a23edd002700896de700003080560802615109334807c020d84009c08009350032dc8014,
  0x29724001e2b0770010e0eaad4022e08002c50120488008080033b010d18805a0822fe10000f4804608046f9000e28800208002cf01a5f48102080079f0031c0800c0803167000b6880300401f8002417f6800024080999500a9d8801c080022d016b0080420469bc004a0c03e80018086068008e08013690092c480441837b401fe1a9a6800460801c810839348014080003d0ba7e4804c080105110803c816408004bd008e64801804e2bc0186609b98004c360e100054080281f001ff8803c3c765001100800233009790801c24f318008408002e70f9150801408004e10d0a9880360800b2900d10c805808007c300699c800c082a4c03502507fc00460316f80060044da800f23483d4023208077ad0021608002088193500002c80549fd8ac0034080fc650001a480260800aab26be4081c25256bc008e08002591946a080960835a730004748008,
  0x80bd9b008fd080744fce580090160178002a0820dc00ae111ba8002208014590067bc812803013c011e035b3800fc142d70013e44136c001808007eb002bbc80682d4c9400520800251020c10800208242e90004cc804208003777178088048053cc8001202aee400180801e130227e4803c4bb2cc011e08000b308af30801a028904009008abfc500001c8034080a0c00300800a210050f4800e05eb6800128c0104006c02bde4020e254700028e08002a108003cb020c65001404c4ec001e084261f000380800c080021d109168808e,
]

theorem S0 : RSFrame.seg 52065482000000 52065482998156 0x410400000110500114000114100004514410015515105144001141110004154104144101545145101145555141545445155155144145145055514545145440111555141155455155515145545514155555541550545105144545145551145505545551154155145144555545155115145555514155145445554455145151544545145155515545554555555155515555155155555145154515555115555154555155505554554055555505445515545155555555545551555555555554515155155555555545555555145155555155555555555555555515555555555145555555555555555554555545555555555555554555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555545555155554555555555555555555545555555545555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065481991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065482000000 52065483000000 52065482998156 0x410400000110500114000114100004514410015515105144001141110004154104144101545145101145555141545445155155144145145055514545145440111555141155455155515145545514155555541550545105144545145551145505545551154155145144555545155115145555514155145445554455145151544545145155515545554555555155515555155155555145154515555115555154555155505554554055555505445515545155555555545551555555555554515155155555555545555555145155555155555555555555555515555555555145555555555555555554555545555555555555554555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555545555155554555555555555555555545555555545555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065482 * 1000000 ≤ n → n < 52065483 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065482000000 52065481991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065482 <= b) (hhi : b < 52065483) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065482 52065483 RSData.cov b hb hlo hhi
