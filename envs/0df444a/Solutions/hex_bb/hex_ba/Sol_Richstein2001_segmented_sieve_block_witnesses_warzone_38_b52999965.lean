-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999965
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:44.438033+00:00
-- url     : https://prove2.me/submissions/a23cb64c-1138-46dc-b31f-e9644320a772

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999965. Every even n in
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
  0x6ced4007c0800e9b003edc800208000ad081b0080223a00740006be2b70000208098150020fc806605dee0001c08039eb05e548802aad40240030084b59f000114800cc3ddc400140832e7300004c8004cafe3c000608009f500bbe0802405d408001e09b94c001208005a7003c18809c08872d70000c0802c333e18005ad6f6cc0024051ed400300802afb04ae9480480dc0e4002ed7442001f808003d1ca9b90815802578003a20b587c01da0801d9f115e388016b62cec000e080243d0007c0800a081a0e700009c800c0a6fa4005c08005a701a23c801208002ef049e088090289478001c0806d39007aa080420801f910025748024080716300a0a4801e09097db00001880f6100001797217480320818a8000a080863f0017ac8020080142f002fcc801008099bf0001d4800c02394c003c3a749c002c789d9c002e0800329031650962c,
  0x9a77000060122dc0003c0800dc906f2e8802a080010f0b33f480aa0800cc7003da0801608c3e8900006c80b4084392d00033c800608010a301428080480461d0001e03093c00240813bc10002f4802a080001308001331e70f900682eadc800300831c5d000098804c4241100048138e400054026c88018207a65c03d208013af00cd7080040b974800480800e75044058800608712030000b480300800c830035f4801808000bf01e81c8020041efc00120876f9100005880461d3d6c002a01c87800181a2d2800b008021950013a880400802353002118801a3579d400d216f130004008001150140d080202720900066655984001c08002e7004efc80180c1884008a03a1b800142655a0021c08001910122d884740930b6700004083c608044f902524480068c9168001008001c126f2c88030d8b2f800061f9e6c004208011e7000d98800e,
  0xc792b800220801675000a4480420f38a0000c08003d7060888800e088a6e5000044803608017630012408034027d080002179e94001c080028102b944806287fe4800849981d000540800eed5a3c98806c47ad90002a08bec2700005c800a0801f750079c8801252fb3c00620800b230237808004080051b0f7818802606dbc400120800b2900f4888004243f0000d2081b03100017481ac080a90700061c81140807669000284802a08167ad000118864e08edfc000a1e5178001e08000710d404c80741c09e4008411762c004e084269d00041080160834c3700024c807404e94c00220800985772d58800808002950098f8800a08004cf56412c806c033ec400180f0eac006002bb840036047460001a0800277008b04805208007c305ee4880020808509001b74803a080018500a230801202208c003204cd98002e080009d08000df01c7350060080094315408c8036,
  0x8037f100076880380853a910000c8805a0800f5b003c6480700801a11001b9c809608009c70372d880a2027edc000e0804be300065880040801247056cd08002dc87cc002e0802921000a508032ba42bc005a0804cfd01c31880ee0800d0100522c81c8086c1ff000024802c166c8406243bd74c001208890bf000038800c0800bcb29eaf0804e32291c000c231e3c004e0806377000ec080361aec4c001c02556c001e0804bbb0097e0802a94344c001e080013d1f8bd0800608001391342ec800e080058f00d198804e03eecc0004046944004208006850df20080201c8c400006080486b000bd48034194fc40020080565d00428c807e08001fd0b5e10806408040df0040988024099300004408022b701d46880a611bc2c00ea08016f904f848812c08016d900db00801e080003b08002cf06f6250632080d5c1000a6081420ef1b4002c035d14007605bc68002602bb740012,
  0x1db518000601be4c00563fe6c00028080022d4f0a10802a08471400380802b4b00130c809c553274002e0a9a88002a080689f0079748030081dd6b0018248078054aec00120800cb5009990807e0800eb95df72c80fe6de518005e024e04018c080105100546c8114080394d003dec80aa03c4e8002e6564cc002a0620880192080283f034a4c8306082825f000f48802408006530059a0802c0dbf0800480802975018f88803605494c00880802a9702871c8062076e880048025198000c080346d0007f0803041e970002a0eb6dc000c020884003606d28800480c7d08001e0827bdb0000dc80280800af10049d4804a08058f9000448822003af68002c0800e2f00ce508096080169300112c80600746cc0006081e8ff001178804c05a0000050392920000a6e9a240054080160f01dba480080800f07001b8c8016,
  0x2c57f002041a8e9801440802dc507e94080120783a400b408009ef00851c81f60f9438019e087441700008480f6081023d0007e08026085acc000a86c640005005372000602d6da000340ebde8002a047424003c0964d4008a08021f100e718802c080022d3b96c08004099383500001880380845733000248813c080008b08000fb03f751005a1bb03400840bcdfc00320800b5730e750816e08104290014bc813805eb8c000401b414002c3f85e40042080031d061600810801e0b002f408024df020c1880640801e2f000840803603caa40024080fe5700282c80600452f4006602a9000006080872b00e064801e081fbaf000c788048081df80050080005306ab0882ee080020b0178f48030083b37700004c8022083e9d700004880843d5600006c5ba7a800140fe9000010900960005608006cd1b869c801208225910001d0804c,
  0x804e19000f6880160802e1f012aec800608000c508000e50a5f01004a059a1c00820801c2b0013088080081bea70014088088080013301cf38800e0800f6700160c8010080007f080016117061d005a033ac800060800a75003c9c805a08645bb0000d8800808000590800397089fc90030059b2800188922f8001042e0280008080014b62862880be07110c000c03cdd400c220b940002808002dd12a29081b808000bf08000d30f620100dc9a9c680044090844f000040802e26526c000c1262f405f4102aec002c6b83e4007008002e302673c80020814b790008388028328f38006c03cf000020080021d06e240801208039bf03ef6c80307f5f4c0066080001f0acf30801208003130237f480220b0958006c4aaab0000c2a9d680002377dc400760804e950006a880de0479f4002c0805aef0016c4803c0800e8700327480c40801fe71655c4807e03a6380020080246b003f888084,
  0x800a1309d23c80360b36b800060c5f7c0014dada8400042a0bf400060804859007980801e06159c050a0804ce70005708222080017f01dfc480c2080658d000268803608002f9005074806603cb9000343e29f800080819df30003e880701800a800260296e4003608000b50149e0805408067850006c8800a08003b3042c5480200800e7100385480043f8c7c00b0080132d129b84801608071fb00cc3080960aaba9b00000c80440d30f40034bd04a4007e08002699fadb8805c405ec0001857a1b00012087314000608007c9002a208034166f98005a0819d590003fc800869b1ac002408007d31834dc8006bcd0e0000c0beb2800643c6c0000c803ca90005808011ef1ea8c0812602558400fe080f5990001a884b6ab846401aa080031d2a1b38801c080364d00228080209ec3c0004608c94c00183730ec0026,
  0x8003f5004a8080a0209ac000a408024f50020c88514080098fd66590807a082fb0d0002448016550d10000c08018e500aa58805a0a317c00140bf937f00000480101abddc000203d1980088245fe8001808015111349288084153d5000320897dad0000348040080050985e6e4800e080080f0116b0808e080094f003f9c800808081c70006ec80820298200098080025700bff0801c080018d114eb8806204bfdc00e8080047f00cbf480741943a404e43fff0c0140c9f0a4009608011c32d057880460800737018aec804a0b4dd8002e0877a3100003c8048080123143ed5c8006052fb0009008021b30085b0800808002810345808046ce70fc006c18a404001402dd9c001608008ad0029b8804443e440013214c7440058081432900033c80140803c65010d1480060800bb9002f188006080061114a5cc800a082eff30006d880500804285002398806a7a6d540018,
  0xa7007700000883cc5eb3700304080099b4778e880f0080007fdc5df88008415078002a04bb6c0012080004f4b8980806c0c7f78003c7c05d0002808000ad26fb2080200823f1b0000a0800a0800e270c5d3c80200f77fc00c0022cb4001c08010f32476a4804e0807a93000ca880300804b3b017a78800e08002930a1884802803f8c40006080019100f66080240809ba7003258804208001e705b6bc800c038184001abb6478002e0800a97001c2c805a0802027009c48803c080069d04518080e4591a68024c08000df034620845e08308a100083c8046084c4cf000048801a1743f400b208004a302874080a80800047111ed0802018c730000a2817cc000c0bea1c0038080002f0547cc801cd15e6c000e02b9400012026ee4000a080044f187518803e0b044c003c08005cb01a8cc80be08009d90054a8809c08002a100a8608050083b359000040801612b31c004a,
  0x801f49008af0803c0f9be800840812c250004b0806e0a3da400dc05849400480806fbb00555c810a080038f0e621880d20808e1f000a24809a0804efb0018c0800201b89c001e08039eb0559008046080083f8d13d480080b5bf4002a0800f67026870800a0fa20c0012080002508000df0be5a900300814507000ac880081b46b800ca08e4ae100003c801808064f1020a5480f00b64240122080c04700038084600807a270039c081b208005ad26e5648052080090524b328801408025bd0207b08016024c24002a080011508e950803c0800e8f04a0e880121bcd7400980801a2f000a6c8040083a2d300006c805c2dcb840028080335b00d32c80a20331c8002a926dcc00066711780014083d68d000190800408001990f4938807202e6740038080122b008d7480420a2a300084d768b80030039c880040076a28000e98c29c0006869f000046c11b2c0176,
  0x1e9e4000c26c8d4003608002f9080042700912100800800a39011060801008002ef52ef00804aa1e84c00640824b9b000a5c800c035bbc00860803901000b80804008003fd27a200804259f694000c082701d0001a4809608091ed00f0788084080892d002070800c080041939121880a81eb3e8001a1eee240016080139307d6b880660805d9500a3a4800801b4cc02e208006f727554880340ebe60002c080480b02496880040801615254a0080480805d410004b0803e133e44012a1f1ee000660813bbf00159c8014080101f00335c80160889800026088001500001c802a0237e0005827f3f000240f31f800b40c7f800126019e3c00c801d864004c06c47400780800fad04074c807a590a880160090258034a02bd6c0144080cc41001e94800c0800cb90019b4802808003010058d4803ea21af800340800fa7016500801451bf480004,
  0x803661003c8c8018080033b01383480b20800bcf0b64f0806208032f301f144800a3a4b9804800865c800aa1ae10c00060812ddf000128809a026814002a080adf30010b080500800e7d08071080580432c0002a08045610019bc8120821db4006e6250d0010c1973280014080045d00a91080040805c3900073880263f5b0c00240800655026344c02a080014b00e420807086b5c000e60d410402860a3c0800020ccb3c00580800e2f002e7480145a9794005408000b3663094806a082ddeb00039082be08001d3227d9c81940802263030a0480180803c35002a8c807008008dd016a9480300802a6d00234c80060943455000030801e0fd4ac001e08d92af0000188042080011501979481940a9fcc005a08f468006c51904000166f3e1c00140b8ab7d000004808a0804d2f0054e880a8080015108001af00d049033608117df0004fc807008003e501a8d48032081bda3000f88809a,
  0x2aef1c000809e71400ca02f08800b055385800c402fc400284b71e3801bc31ad40025e03c9440016623298000e086866500004c80b802991c000c08043f100e9ac808608017f30035d8801c080acd90071d0803c8008c800840802eeb0005108008080089b1ac4e080a81318700016083fb6900045c803eb89898004c080058f00645080aa18d1fc0142082629f000318803e0800c6d02b484804c09f02400c6080b91d00919880c008038b701d538801e0817e5b000bf480081b9224002e080010f080026b033ed10260082e3270006b08030083746900005080640800bcb03f5e8809636405c035a08002ab02740881a4a1d12000025a305c0012062978003c082e06f000200805ac7600c0004080aabf00018c803002f01c005a14faf000300800b5100189080140881665000088800c0800503013d30800c0e69980076084c36100003c8014,
  0x4ecf60012c9e0ce8007e08020e700180c802608004b106244080c001c3c0014e16bdec006e08003c707f77881a85f677801dc08002335425c0810608001f700d944801208a690006e08006b91e9db48022080040704071080440803fe90317188028080317f000ca880fe085607d000304803002707c00760def30024808111790028c0804c82bb5800189af1b8001208004d502c034800c0800c2511a27c80261cfe7000060e8604005411852c000c088d84009c020e0400161008c0004408381890000c88082080e0b70001a4800c06e9dc007e1b76e0000ccaa8c8002c080071f005ad08004081f97b0006d882b2080741b01956c82ae080071350d8c880460800c4105121c808c02da1c00540800a3d1cfec4802e08002a10222c0804e5b6efc0060081034f000bdc802c1d64dc0052046698002c08008e96c4eb08018046ee0000a,
  0x8005f30ad2bc812811eedc005208000e3030be880de0b9694001808004c1003144800e262700006a21567c0042080b4170001f883de6e0afc00080804a45001e2c804e0815c23000140819c08039af01288880b409732000560840be90003f4805a407e40001e0d5cc40060061cac006c2c5bc400b20800005344bf880a408004090050c0802208012b500a82480240800aa901b27c8006949698005008008f500336880a0080031301aa1880200dc4f8003a095484001e080155f00520880140800a9735d4f08018080046301c90080600802e9d0580c080fa086cbb300003c816a0d43d8007e080069d0053b480a208e95cd0000288304080f2a7001470805c080003b080038b0912e9004246585c004e01e0080064080006b02211080320481cc005e0d221000020d225c00583cdd6400080804273051d248058080dcb7000d748036b754f000780800ceb0280208060,
  0x80dbad0007bc80141146440036080e3fb003b80807611a414000c0b586c0044c3a72400127a1610001c038628005401c9b000120eb794001e080a27900087080080800ce5001a808046bbd28c005c8fcce4001208176890003c8802a0812805003d7c804e08153b9001a488358898c68000608013570082148036100002bb1540080440800a3d0f16d8808808d5b21000018800608004e1015024809c08001cd032604802a0801afb03b49080d206a8b40006080cb030004e080140800511003c088016082357b00021c80540800fef00186c80784af6940026081d55d000128806c04547000e408016e1001498800c080003d31d35080d20800d6900204481ae08008050f5cd0801e08021b3001464800e08001a5010dc8812008016f710089880a20804c0700032c814e0800f0d0136f880c80804ab1000ec8807c504b1000020800a13ae8c8480240800617008a34808e01bfd80032031b740034,
  0x2c23c007e080030128cf48801e080010f00d1fc808808536b70000e4802c080614b008404800a076aa0002c080098501223880300f7dc8001c080569b00f2108002c25de40018080d91b0001948010080144d00371480683290cc001808557400222eda1800e608030ef00322c821a087a0ab000078801411f3500016080206300e0f4800208086cf000ac08024030728007603c72c0068080009d08002dd0afd25021c080050905f1ec8330080156700b3e480a20843a0003c080006103f188801e093deed000014803a08a6f2d00001880420800a63002d9c8006080085915d7b8801408000250800935074e01003608016090047b480dc0800c0700f6848030080690d002ab48030b29ecc00140832f1100080c804008fba4003608003f5428c28804208002e70b3a6c80320800e1d004d6080b2109d9401280801a8900198480fa08004fd7079b88054be0ef006981118e00018080015d6edeb08028080055d0076e08006,
  0x801f51027460807071598000501ead20000c5b83b8000c08173ff0004f081b608025cd0007548046080078b03c558801208013d90293c480020802351030490800c0e6048002202370c0018080031d065de480b60802b31002ca8803008130910008a882be035edc031208003c702b3b8800c0248800084082ea33000068805e05b95c003c357bc4002008005ad0050b4801608003130089b88006082ee4001804cddc00b6080232f03ae70801c0801ce10b1b28808c2717e0000c1841180064080004f0800083034e010006080e969000dd480300800e1d00c744805401b03c0026022ba0001c08ae2a50000a8803603ed840002080243d004478806408009c71a0eb0811c081485b0002c8811e0982bc000807279400ca27103801f20801b5500cd2c820a191460028808002690091b0808a080096b0041dc802c08011592df1dc80120801297001780803a0c30b4005c,
  0x3bda4c001e080483d009a008030080035f0102e080c006c0e0000406d698011c080f4090061a0801c0801e2f001518803c08000350a6ef0802a080049d008d6c806024720c00a20800a63084fa880300296b8009c08014d50efdc080e408b3dd1000048800203430c00185d84ac007c4ff0d4005008784db000094805a02a718019805c91804ae080063d002a0c80560800223028240801801efd0004006abf00060081fc7b000ab0818808076630058c0805201d63400061318500014222d2800600a9fa8002e5db394002c080335f0004f48010272f7c0096080006508000a302c809011c0801051003b90801e087c1cb00013c80240801645000c948082243d080104084ef730000a083dc374ce8006e0800a630030dc8016080005905ad20804808512b900015080600800971191070803c0800e9b0016988018c9c2e8005c080031300a0308088173d600080,
  0x800af115fbd8803a0808cad000654808a080046303e7c084942626180036080020b02565480d85b3bdc0028080003d08f91c8044080009d01ae9c809a085ebd9000150805603bbcc00100c8ae40014080174100be4c802e0801d71000d20805a34e39c003e08e2c33000010811e020c1c002c200d94001608029c30011108060024bd0002c08000a7070a4880280800599005ce88164080037304f10082da08000ef08004c10107ad010e0806f9d00e3d0809e01da9400de373d68002205e08c000808b79c004c080a321003654802404b9fc00900803e8100519c80360800dcd04141880c835efe8000a080074b0036cc80260800d3f00d6d880a808007e10026c8800451ef10000270a1f400906fa37c00160826263000d20802608001bb05ec94802a086613d00014083ba080744100ff4c827405be0c0024660bf4000e30fb80001e06086c006aa6aeb0001a,
  0x304a580032a3fe440012080201b125330803c2244b8000a0804bbb03bebc802c080045d2dd024803acdf578007a01b2840066565468002e033144009e08003fd006c8080280801acf0079b0802002b070006c09f81800060827c5500064c80100795cc00a4069acc061e0807187000c088004081a123001f2080300800067080038f085b010012080017b080020b015055009608003c72db8b080722d40d4008011b69400480803ad5007034813608004190090f080240800017080023330f6d9000845507800280803daf001fc88002080a9bb001b1c803c02c86c006629c1e0003408016db2078e88122087cbdf00004c8012080011501d9b080100d1a3000060888aa1000084801a0906793000050800408299ad0003a8802410000839d58a080980800e9b3e405080120800c0b015d2483227fb16800240d2a80000e9189d400760801279001c98804a08006b902c0e4802e080007f1d56c88020,
  0x800b7b00aa4c80440226ac008e0d6050002c0805441011858803608b827900001c801208041ef004178803608c66bb000034809c08022db005a64802a081219f000250808a079d74001c08020ed038b5c80f608005110086288288268d5800560963ec002e0801543066ea080421e62ac00086a55ec001608098b90001e0806e5ca2ec0270da241400d8081000300015480285c9ff4007a078c500288083f74300046080760801021007d4c8014080041b0225048040081090d00075c802008768d300005c801e080042d003670801257b5cc002a083b1fb00009880cc08027350a5e8080101bdf200006080011501d22c80360802c6900079880084ffb98001603a17c001ed68ff0009e080139101e7f480e2075e70005c08024fb0051b8804604f34401b0080931f0054b48312080006b0d43e8814602cee40040043d7c0078080553d012bdc813208d387100001881c8,
  0x73cb400040801fe106bdcc801a05642000180800d79034c7080122985c4006408000bf08000c1013e0d00a8184344000208ea77f0000508036bda18400d217e5e002f4080160f0069c880180802e790066288018022a98001608001cf00b0f480440800fad000f4c802e02fcb800242e248000200428c0000a08003a900767480124006c800a8098446f00001880420320f401a01d76bc00181f121c008a080741b0010108042080136701d474800a0800dab174c48800e0801b3717089c801c8cd624001e08692e30000788066867e4c000c08001a508002a500f51d00ea08b5705000090801e0801f4b00267c85b834b75c004208009350060608042202a7c003008034910171b4808a3a5c780018a702c8008008000c55a639880060826d67000f2c803622250000300866a7f0000a08022080026915d0a4804208001d301b0a880320805b0100858480120801105365410802e,
  0x29adbc004e08230bf0000f08026080fb4700307c803608006a3420f58800608000c7080023b03e0a50054080c989008bdc800c033ee4003601a2600060081f4630000e08148080d2bf0050708624080cbd7008e38800808017b30039c8800a08000b52aae3c824c08009fd0470f48026081f8590000808024082b4470000b8801c6d1d000032867254001e080555b003fe0801204121c002808001fd415a648026931c60004c0801ea100e95880240800b9b2736c0805a080e80f0017ac802a084fea300004880260ee4440036080065b6b1d00803c0c0ef8001c0c7710005c09c3ef700000880640803edb05ab708008080059f003f4080880808eff0003908566080011501ee24804808017c91d5ad480101405d400241017b4002c52a3d400480800f31014f3c8028080dc7b00065480081e8984000408089b301209c804e080009d05fa00802c0879dd50000b88024080f2810015e0803a0800fd101d5a484324942c80056,
  0x8023dd00d700805e40323c0006080aa6b0001688048044c8800385cb38801da15b85400101c2d2c00c00800d0f083e1480a4067b040022455e6800ae0806023000d44807a08011d101908880180815f530003c8802e03132c00120803c7102cf58801e0803121000a448012080004708002cf128a19000e080030105f0e480cc0800a9302590c81e41aaa5c007e0c4080003813705000d027aa7001d6080036d00b94480d808007ed00864480700c6ad4014c104b1c01ba0dfd2800300800f31121c9880b67fb6ac008a0b58f8002860244800b608026c90034c4804003d8e4002a08009eb03301880180801b59002a7880120383dc006c8cbe3c000808001f3324d0c80420800409003d8881d208001cd2533d480ea08001af068e8080e6082d34100025480a608015f707a6e88036080092335ed4c800e03bb60001e081468d000e5480180809e170030648064,
  0x80fe8005a08005a711d0b480b608062090039e8803c08021e510a5d0803a08127c900021c8072089c7090000a8804a080139f11e97c80f6582e98011208218ab0000e4800c08002770fc06c808a08009fd005aa8816a08001bb01093c800c128e9400840805a1100037c807611c4d800aa0807f5b012a5480781a72d4004e09dfa8003411cb80017408001cf070158801e08007c30213b4800e0212c0004208004bd03f8fc8472082ea800b407ec300008080026b1c28208030080042ddc450080640819c5b000108800e08052a5003a048046c00690000c027a6800060488dc00081c4474011804fb9c001808059b1009dd4804808019fd03b304800e08002d705e4b080180803bb700116080e43c9cb8003c0800af10ab4a0808a080223100f3048006719a400030080018508001d30369a100340804d1b009dc8806201ab3c025008001370800209016df5004a080028311a200801804bd100468,
  0x8059e301d150801c14e248005a408d44000e081ab090000b8804e080044f0db2a4802a01c8580088080004956adc8809c0800a3dd873b0832608040eb000b2c80480811f4003c01f55c00100800a6702fb44800e3b014000640800a8b005ad8805cafb440003c3109a800406f99a80032080479900653c801603ce8800120801ef706b6dc8048080048100b4b48026080043f028088807808031ed00461880780212d80492080955f0055fc803609c8349000008800a04baa4004e08000950800527029a19001808038d7024e88801408f5400082080dd5f00455480b0035e6c0030763574022c0800599038514801a4cdc90005808000fb2846408098080020933fb308028125ac0001e08008590215ac802008210b300109c80461cca88000c08e9653000060800e0204c4000a1f0350005614147c018a10cbf001e60803079018ffc8026080045d00c9288058,
  0x80094300186c800c0809257000bf48026086d88000c01c660003a08061cd017eec803809c119700001c806c0b7904003c08253d50000c4803ab58768012004d178002008010c1007dc8809608326210000648048081013b0002248070080303700423c808c04e724006408005931c9e0c833816660c02623cf01800c0dbb7a800d2080057700c7ec809eaf4d880022087fa2300006c8020030bb4003c080429d000eb480040803a03001c148002080015d08002e702c561000c021338001295879c00341147ec004802766c0090020cf4004a080d9a5006c28808401d990004e0e5654004e080042d0221c88118080083f7aa648817c08043eb02e4f0862ec1e414003c080085101025480060803e7700819080140801e2b0bf998802a271d0c0018088b2c000a08011c3003f308012080087105c82c8060080281f001fec803608005e7004b60800208fb91d00005c8006,
  0x7222800d40800d55481ed081127397dc000608003a1011580818006048003240518e800066243cc00560327800022080017b25e12c800e01eb60005a0801e170296d4800c0b8204000a0817e4f0012c0801202b89c00501be084006a01d988000e080368f03a694802a080635f00ad9880308dad18016c0800f4717c70083208476c001b60ae9d4001858cb1c00581ab37400120805045028050806230ef2c0024080727701138481080811cff001afc8016c0b1d8000e080c317000494804208002a10c924880940806bff0009c08084080264b002058811c01ba00000a0805f270023ac80188a2fac002c0803c010045ac80340800f59002a0c80a471bc9400ca080c99d000960820008027b90007a083280800cf1078e10803608030d1000594809008343c100042c8006080a111004338806c080011908002a10166e101e8080233306b8f0803008013c302ed50800a,
  0x894978002c0800305123c5080600805171000f5080300249100024912f28001808b93470000688016a9f9d400020b933800840414e0001e1119140028579d2c00720800e4b075630801a4c70bc004c08157e500030c80144ee92c00180800e75006bd48018019e7c003621fd70003c0803853000bc8802a02f8e4001017567401085ac09c001a0800fa7041b4080340800dd517758880aa8c7a9c01a403025405b201d4e801ec1f738000060801f67000a7c802e0803a5b000dc8806c47d5400026080029500959c800a1ff4a000200800f2505eb20804c080276d001818807e0801c09000abc802408081890003fc80080803ec900f944801e19a2e8001617cb2c000e08001fd008a10806abe2f6c005a081790500025880080801733003068802208031c300600c800608002410dd4d8803c258b10000c09b5c80030,
  0x80102b1c5700800408000ad2666588012780d8c001208024b5003cf0802c0801faf006488805414fb100186043cb4005a0800049080009505d2b100c008000c711d73080660811a130005848058089e57300003c80325688d00070080020b017b50801494e84800340584a0002408e2f0d000078803036b838003626afcc0026b64040006608009551fc424801e080021d022ac8802808001c1432a6880120805777001284808a08001df08002a501e09100f62ec77c014438e77c007e082a4cf0006c084460776740010080096b17fcc48060080078b06534c800c08addf700008480204371a4001e0803bad002240801e0f5774002408000ad2faecc800a0800599897ee880200806dcf0086f8801cd3c4d0000e7f229c001804e34c002a080590300a55080dc0806fbf00bbf882520803aeb00a74c801246209000265f31c400721a3f2001de080299b00302482224e79e0000c,
  0x13d19c00da01dce0007c08002a5a36728801a08064ab00134c80161cd89800020803c6b000a7c80120809df100022080060c1da7900000480160800503018768801e0800bfb0038f48020082aaaf0000748046064b6000f00800b5d050700803287045400f6080035b01439080a60801bef07776c802c0801c3d14da9c80b40816a510000ac807854c7b400060a7b28004c0806d25015270813e080143b00e3f4816804e95400b0080264b018634823808011a1016d9483320801a030052d0801808028ed00cca0800a0823095000f848008c5005c000608003df4dfbd0811808007c900240080020802605001f7c801c080166f1c5bf48060081531d00045c8012080026505646080240800ed53c5cb8802001baa80072080092319be6c8006106328004008002f53434b8804408d22f500002080061f44f4001e09c523b000008800c08005cf3818008082af422c0014084b80300017c814e2ef4b8059608012290019348006,
  0x801f7b000d9080044863a8001408eb70500002080340a77a800d20917abd000024806008003fb05c09480d26b8b90002a0800d85016a4c803008000ef08997c800802d9bc001e20a5f00016080108500120c808c64bf2c005208025cd001e488066080048b3b9e8c822408010a500c4348024080098514d51480220933d80014080215b00298080820805d410002f4803c080060d00c21c806e125ac8004e0d384c02b208001a500ca5882bc18000070800067a1c611400c0660d8001a080398b001dfc8004058344001a9b8e98000c1658f0001c0b026800180bac78003c0747f000020309d400043c3e7c002a08008f934e450813e9048fc01b2147cd0007e13680400641cab2c006008019db00a7c48104260ef4022608510a1000048803808030d1009128803c0efab000120804021009104801e0806be10139d0808207ee0401bc,
  0x966b6b000018807e08007d304b99c8012021ac8001a080b6470002b48004080010d074f3480728da8780048080085d0089b880da03116c004c0358d4000c08006fb00317480a208005c900fd80816a08031f700a28c8292448f98004204dcac0018039fcc00f8255d3c00a80800fa70d0bbc8010080229f00915c800e08001f70775788028a26be8002a0805c390245f4800c0482dc00da086f325000028801808001eb08005d50099c94046080055108a92480600801c4f14f15480de01f5f000da080ba5f001f548028080181300549c802651d12000220be314000c0535740126021d38005008017b9001558801e0800dc902d9a4800c14dc8c002202118000421348a400fe0801e0b00ca00843855a3b001500e9e30000a080eae5001f2c802a01dd1800f808006f1002fa88046ac1f340018027684001a0801a21030db88034080025115f6c08038,
  0x8011ef016210801c0800e21057858802008081af00066881ea06eb2c006608a67800060800af100570c801a080d15d000128801e082faef0000ac80400976a4000e5138c00012080161903a3f480d24f9c28001608038d50012e480240802e33002de4809c0800edb013bfc800e0803b81002fb081060800269008f34801e2620c80216080004f08007db02f3ad03aa08001bb0eade882108e07d801980b35b80082080025919a70c800c08105d90001a4803035ced40014a3624c00040800f0b00168c804e080002b080003d5f43310014089008001c0d64d000200803fd3015e50802a0a7edc0070080097710797c802408000610404ac8036080022d80c7488012082186900014480380800dff002b1c826408022e50bba44801604a94000c0083907f00024080960801039001434801a0383600034080cf070002e8803803d1d8017408173d700046080c00801bef07eaa081e0080022d161aa0801c080011942b0588018,
  0x2c30c005e08001070800329012bd101dc03a538001812bb88000c08000ad08000fb41767100542ae0a80004305460006008023f9003ae0805005810000a60801645005f64813a0803e230137c0828008000ad092c40802c53f07800343847800014055f780036059f4400580800985021024806e08000d3012760802848e3d0000602b734001819baec00603c735c008c08004ffb452b481b00cb1c4019c1a2194005008009d90b0c8c801c080009d0a599c806e08013d531fd3080be14a654002008a7beb0000a480120800b5d06e0f080d6080c941003dbc802c23a89c004008000b50208bc804808126ef00060c80602b8f54004a038618004e0801d9f103fac81c87dd33401d2080289f0218e8803009d05b7000018808a8ce524011c0b84ec02f2c2cf88002c28a9f0001c08002ab1c7028805a080c9d9000a8c80620727000048,
  0x8041b70067c8831201d9f4041a0800b89508320800e0802c39005a2c8078080357d0005248022072cf00012080010d08003ad043a95000208003df078058803c022070000c08026c30028e88042080224b0b8b6480ae5e7bb8002e0809de7000294801242ac0800ce08429f700004480180800f4300622c802a062db8005244c394003e086506f00017880400a6f98006e08058970049b48084080055d00670c8468080016f00be24801e0802f410011488034080047fc7a2e0800216ca6c008e0801cf3005940803cd84608006005abb8004477e000000628262c00b2079b9000c80801ac9002900831c5f8a28001e01c1f400420800251018738801808001e7018d388006080074f356b2c801408001f3008dd4804c079f2c0032080f881000ed880644e42600036080160700117c8042080206902eef080320805261000c9482d008002570beb7c8018080127d1e3ea4806a082b67b000168800e,
  0xc4836c001808017410c836480860f39e8008227705c010a01da80038820655001c82b2a2000620800265009c1c801206dad8009a08005c9284a0c8006080649f003c78801e08015b502045480320827635000208801e0b190400640800061050eec808a031e00000c5ebac800020800e4b00200c80667063e800066910cc00129a3ad800d612eafc001a08002b3010708802408000a30800641019f4100be0ec0c403f60801f91011a78848c080008b28b840803c09604800560803925001a9c805a48dee80066080089f17195c80463fce10001208090b9000ef4800e08127b7001070801c082aa910001688014437510005a080486b0009c4808e080091d009ea0806c08a6d8000203167c00242554c4002a0802db50a02f880040557a0007e135f9c0014090874b000014807c080148d007584800e080da9f007b688072cefe6c00a6,
  0x866f41000060804208002b300c0cc80ba080026501b0a880140800e176c7f0080300802a250340a08144196048018c08091330095008010174de0006078ee20007208002d700c4d480fe08011390190c081a829ce5000563d56ec000a08610e7000030800c1302180002080035b021d3c804616d8c8003c080560b0075f08038080055100cc2081264f096c013e0800e6b16d7f8811808000c7030a98806e08000c5b3eda48004866664000e080005930c508807008006416917e880620804d0f031e4c8022080013700e3408006903ccc009608002c5056f28812caed1d0027208009f7470e7c81320801a1102f2888234083a51f00008080040dc9c800141bf650001608004bd198ffc800e08010030099888028080a4f30003a8809c080074b897d808020045340007808001a300c190806409ab26b000018804e022c2c002604b5e000f008004490e44c080163af2b4019208001cd2eaaf0804e,
  0x803b5300077480061fe0f0004e044c04003220863000d806f1a0010208016db00c62c81960805dfd01857080840800151080598806874af2801a2080003d1168ec80e6a413c801a403fec00006086914000408151e500054c805608000c1025c00804008014b101de80800202570c002209ee6800200805b1f0020f880400817f5f001bd880cc08004a90cd4a0806e0805a3b00248c80400818fd7001224808008000df15b594808208001b7270d8080801ac680003c08006a1008dc880f601ed9402440800ce300372c801a0abfe0000a03762c005c08d234900004480dc08395cf0002f480660b6970000608001b10265d4804e0805fb300ad5880240800097080015d01c4a1001401fb3800540802ecd002650815a080009d080017f04fb6d02e20b356800c80800e21038ff8806c05df700120080006b0ce8d0819c0800b1b001608801420bf70004608112b7000a14800208027c10007408010,
  0x169f9800ba080006507220480d2081ad11000690801401bc88005a08006f108b894803c08396cb000064800c0801b05003af480060803b1101acc8801802219801ba180000d68c46c806c0802ac500bb7480260800293039350801c08002d7aea518802c131f6000a6093900300000c805c132e140046080c22f000c3080a4047788003603c8e40160081e90d000384821208029f3035f9880180800067448fd8810808026dd00555880660eceb4000a1858f8000e08017270066dc805472772c0072c0c130000c08b228002207d9f402c6c05fd801f0048e58003c13a2b00018081e5570000c0802a0b8704006c0260c400380801efd121b04803a080f58d00057080064032e40006080392900e3888056499d14003a2d4338005c0bedc00054036f98001c08053db00e9a080200807b3700f020804c0824439000078820002ff480016,
  0x80041b0170ac80860800a9301a480802208082fd003d4480200803f590055dc802a08085ff001a78803408874000120800e87194f7c806208053ef002648803408004e11de5f0803008001c9ae1d7080960800a850026ac802c0800a9701594c83d80828af30000a480240800c6d0228a4807e0a895800040f7470001807a82000061463dc002418bfdc000c080009708000bf091e0d005c102eb4015c4ba87c00ac2b53b40062081f8a9000928822203c0d400ba0800ddb4519f080422c02f400120800b1100b258806a0800409063294801867c20c000c081ea01000c6c805a080a34900a938800e081a62f00022c8028080016f1dd54c808a080195100fdf8807a08007550095b4806a08001af11ab7082a02882d0041a464b2c00080800c9d006ff480120800115033058800a0956eed00000c8002080ed0008a0807d630006d4806a08223c30004c880320800805001c1c80640838bab000174808a0803a0304fdb880c0,
  0xeed4c00201cd3ec000415d554003240aa58008808002e3009b288068080095f002758820211b86c002008010e703a82c813805d9dc005802e464006c0ee70402b20208f800060979a1d00000c800e086c7310000b0802a0802011002d14801e080210d04a74080840800503070ee882da0431940020080d03d0002d4801c08073e5001434803c03bc1c006e22e398009c080022302ba8080044746a8003008306610007f8803208ad54001c080089faf73c480868ecc70040e45c20c000a080629500474080e46f0e88008c0802531044fe0803c5b080800962ed624000408250e70005c480120800445312450801e08024df073d348066080022d0742688008080e7c500011880460b564400801b5dac02bc0473dc00180222e400060800b8900166880240807063006990807e619d4c001e08001c10293888068081f435000308802e,
  0x8060ad01230080362475cc0014d5c05c00ae08058030015d080341f3188001a019fb4007206ba1000d808854650000a08324ab23f803f00744f8002406fe300024481ec8001e08000bf0570ac801001cc8c0072080221b07ba6880540c39c0005a080047f2296bc8020042af400043741540036080029306c70880900990d8000808004ff047d8880fa01e12c005a080067992b800808c08020b1009e488040029718001eaf3f8c00540665040050080ef9b0001ac80061af0d8002e05d96c00320804a890021e881680800cb313c7988250049b48008485c920001a09779730000148298022284001208006fd19a088807a04b254008805330400360802e1901abc8806c63fdb0001408021b5010c58804c080d7570010b0801408071cb00ea9880f0080d6d9000da880f40813e6d001b60806e08119a7004ebc8010,
  0x5b2c34004e0802881002978801c108e70004408022ed0108c88024486500004e080457d035dbc806446ad240060225a4400480800623028e9c801208003f1080094f004609008c773a700036085f06f0000a4835408006410becc485820936b8005a45ff2c00120892797000020807610d6dc00620a45741000010802402b1c800280824b8001408001912571d0802e08012971872fc804801a73c006208001cf0122008028080007f08001df03ec110036183d5c003008027950018b480426a9c20005008a440003408005510ca2d8800818f42800044b1d40001e08047a503669c80060800e9506f8e8801e051654004a084da800460228cc0168d7ce14031217512802a00800665157368802c1d677000ae05417c00160879429000078801808002a508d3788062080049d011cb4804c0802a830094bc804a080085d01bd88801e01b20c0016,
  0x72fa98001aafb8ec005ed98fd8004e068bbc0066087533b000060815c08cccfd000018815003b3e8001a080078d00406c80960831e1f0009c886be69af8c000c095a82f00000c8062a6eaf0003c083425f0004d8801819a7c80036080775d016154800a062dd8007ab2ae9400280815a0f0001a4803608002e34de5a880445280b0003008002bd1af45080d00813913000150801a080007f0b8384803aa2c0a800380429f80072080bcf3000464808a06716000340800bcb005418802a2bc4ac00560814ac100188880580801feb029898803c06c150084c892098002a04eedc004a0801367003d70805249fb9c0068080062b1e3904804e08002570e2240800a0802bf30100ec8066080097701c860803613e144000c08000f12d7ecc80020859b80010080432700058880380801d3f01fb88800608007c9007e2c803c089ca6700008c801808041f90049b48078,
  0xa416e000ca0805e1b019fd480de081c1390007b08018080010d0800277068ee1007405f428010c0815c190020a0854e03be0c000c080033b040a6c801c08005cf00db24806c08096d300c0248018080052701686c802008010730e53348024080004f04381480180fab9400040803ae5001b3c8006080166f1b94e0800808006b9054850801202326c001c08034c9021e0482de080e3570017a8803c08127210001c08012080017f484aa4800a08002592ac588813a0684040046082afbf0005b880380643e8005808000e30800481010189005620668c003c03f434003a080f2b300075080784a27a00014382ad800640355b0005c347fc80088025b480288a77978002c08013c30164c08480a471c0003008005f301cf60805814e830000804d960001e16fc1c000c080049d004de4807008004c100b3048024046ac40050099e5ed00001c80362a234800460800c7700171c802a,
  0x68772800244867d0000a2ed6940038081af8d0017d4801c11f7cc00e0080570500064c801608001194d08f8808aa9d22c02c40802db30015cc80c813405c00040dc1c400260807735001dc880700800d691e3018806808001e7023518800c59128000122effc4002a01b7d8001c080002f808890800ec05ffc004608001330490688050080a05b00018880d037e948000c0801693190a7080201939f0003c0802d650016d8804e01f46c008e08001c1014d6081162b6d540076080025700dae8833608004d5009d2c81ce51c3c000c208071f5009c94804090816c00c808dcc0100002c8034059a54007e01ff68002603d2a4000cc63914001c070d04001eb12c7000020860c55000064807204d248011208031db0141e4801a208b10003c080132d0f0cb880420809fe500aec48022c057f000260410440102,
  0x6d4d800180aeed8000a0474fc004808094e100bab4800e080059327faa88004d078800002056e3400a6080136d0951f080261587140070080004708000d3035d5500c6080021d01714880d4080e2c1001310807c0812f4f000108800e080031300ec748028080e593001ddc802a0800071041d488276080043f1b4824846224b5c8008a08012af3f3234800eaf5f9800180871d8005a0278fc002a080055128640080180806779005db08004080038b0056e880240805e0700048080a414762800cc0805b0f00196081ea023d3c0030080012502475c8026081c6750002608004080007f08001af01fc69000808079c90019288082080185504365c801404c8ec002a0835e310002988024130cc0000c22f9e800460801ad501584c801e080013d032fa08050080399b0008c08076151e0c0066121e4800da0804a8100073c82c808c376d00003c801e08001850800283014d4901ca0801d99004264800c8e16240012,
  0x29cd8c0064080c2030064a4800604f11000920a28ec0004081c171000324801a0aff7000100802ccb0022b08018085e00f00012080380804e05001130846224b074012c4541a4030c0b0fbc002e080cca70061e080186da7f0001a08078a10051ac800a187d2800600800407003ca8809c042db000124c5da40006080078b06f000800e02a31c00220800907002fa08012080009d10566c802a0802ce10051a8807e038454003238ec78007008000977899488084080007116a2e080200800b29011b608010080013316788080081886f0003c038a98002a08046cf00530c801c0f6fe4003c0844687000054804a080260f0657e0807049fc8006800800ae5051e80802a0844f29000064803a020658002a08722c900012c80320801d21003200808208022db0130ec8020050ef4005808077c500c86481042b7294000c188dec0046080052f04ed208074,
  0x80a4f30074a48022425940001a02dbcc009049d47c0060080011504e41c859a263d0800060800e570a4524804e08010730029f0801e08040bd002984802e656088000e0804e9b00df9480040801b4f037ac4800c0800cc70078cc80540599dc0024080075112515480e0080569b00fdb482940856bf90000c480ae288e78002e08008c30028ec802a08353ff00007880a20806fa300a0a4800c1ecd44004e080953900072080120804d0f001be4800c080510b003aa48080080238f00422c800a08207df0000f080140800647124af8800a080673f003da4803019cb9c001e080083f0046f8803c0801723034e0080140800287009f28809608001a5803ce4851a08ec08005408003e5003bd080200800dab00c350801c0684a8000630ec0400068b5240000c08009a30d7c28801208008156afc5c80a8080d98b00264c803c197b2c003e08057a9026fc0811214adbc00260971f000668c7acc0030,
  0x80309109c65480500812a2d0008ec8370057054009e0801c9904c0e8801c0af230005a1fdf4c000c080481302c064838c080003519765c817a4bf41800c43a58d0001808028d9067bc080241558c80042081bbd700012c802001a4bc001226b6f00004180000764d268804208004a906de84801e08000e308be4880c802b9a8004602abac0008c8a98c002408006b916cf3c806a16f08000444128f8004643287c001405b3ac001e119318035808085b700082881b60382ec029a39058800b008001ebb7726880760d0d34002608001510924a0804808013ff003490806408016f700b7d8803e047d64001e047c500004262ea800cc0800821032df080120800053030e94802602a500006a0809aeb000a4480680815b1d002b24800a080067f0072a8805c3ad09000540802969033028808808006c5032f28800208010f100c3a480a8,
  0x4c958c000c0802cad02358480060801381013b1080520800c2f001554800c45560400080ec1bc00eacd2b5000904850b0004027e490005a2e9d7c0092080483d00f8d880041093b000483a57e00024bd78d8006608340330003548050080d5c100010c806004eadc01c25d3398000c0905475000050801c080006503aab88002022dbc001608001370140b88044082bd7500032080b204d4b4052a1084e800460805cbf0051cc803cb2dacc005a15c93000a8082afa90000608038080062b031eb08198080187f0091c0804c080050b239f28801e40d61c00020825c8002808008510c83e8803c0800ae7128d60802a262d4c00480800d0101530c803622ebd000969b72f4010a080606b001c30801e0c145c00126a6d900024b8be98000c11b390001624564c005008000655b001c80300800f950149ec8130,
  0x80092b006b38805e039f84001a080008b080013d028629002e0826add00078c8014047774004e0caee80010022818003818b09803ee080012508003ad02673d01860801fd3022830800c080064915dde88030080034701042880320ebb7c001206ca30011a08025bd0017d480040805a4d00081c80428b1cd00012080070902e32c8068044024002a020338001e03ded4003a080794b000fd8827867959800fa0786e4002c08102fd000b84800a08001c14bf2b88108080015120b75880b008140db0000f8807c02ade0000208054eb005ddc80409d0a34002a21b26800680803dc10303e8839408006d98e5d50818e47bf84000c0800469015004800a08008f900ca088048080110b0ec3588002080013902269c803a56898000085de990002808031b1000960800208287c001c080002b07d85c804a080065b003b90803a082f77f000084806e0823773000b0081de65d20402a8,
  0xca8def000004803c080287502cb5483d0329d6c0098041a1c008e08006fb1538e8800808003f1229a18801608007c91fa91c8054038094000c3a884c007a04019800280856f8002601dd440046080002508000358cd2a10032bb4a2c0124080326f00ec1c82ee0804bb50139388020438dd80030b6ee680010142308005a0bc0640002080007f08000b302bca10016080d5b50056ac80200e4db400300386d40066080061f004dd880ee08024410018cc83ea080134f358728803621021c005608e4c0005408006d9006f58800a08014cb00171c800209088000360800a6707004c8024082b94500049c800c0801837141a648058094ee4000829d6c4006404d5ec004acfabc80006081077d0009648010083c763000444802c1a846c00e8080031312654c81100537a400e4054844000cd4147c0010080075100b97c80500808641000d9c8276,
  0x40cd400022000005080004f8c97b90040bd77b8006c0802a130007b0801e08040250011c480260800241012638805408007db19d000802e0801bd7056c34807208051e30177c080060800d2b012e94809095409c04227d6dd0001605c91c00063784080066196efc00380bb5dc001e0809e2d002b60805411477800600802b3d04c858808e39a74c00807e01fc014a121d9802fa0800d2d0045ec8036094bf8002808000e5226e18801424fcb0002e067494000e5b2118001c080013d0156008026081e20500017c801c66852c007421ac54000a080037700a9808102080277f00813c80fc08000f1418fbc82a24bc3400006080016100f4f4800a08024cb011fa0805437a088001808070ab01a148800808000d301bb98800c080066503c6a080a00827a87000060807a0801df9001124800a1d974800a4080337f001b50802e044a9c00242afd8c0068,
  0x3ed7fc005a082534900011080c402ad0800cc0803c97002250803008298f30000f0800822ce80000c08005db058228800a1ed8540026dc01a8001ebb28d4007208495af000188805a0545bc00300800f6700274c80640800dd30801248186080006708001a5031b0104040800d3f5d8b18807e080058f0160248010d77f6c000cd1d9b4001408a9a05000034802a088636b0000588012065eac002e08000b503d1e8804808002e3012e5880200805e0d000358825608053fb006b9480320800b4705b888803a0d146c00240800115080013700f7ed0026080476f0021a08012a053ac00d60800bcfaa8ef0838c0463280006080629b022964804608003352e152080382e339000300dd65000580800071040ce08012080015b013674801e081025900048080ae1192a4004e0800b3f1bf738808437068002247759e800de0389ec004e080118d003b608052080b75500018c80a8029d240030,
  0x1cb94024c081b65f000ed4801cda06c400081a8f3c005a08057af00a46880040800071024de0801e33a4c4005615f2780024106cd00018080187d010ac0802a080085d00634c8064080089b6a24bc80360801d09137aa880120800985181c5c801e0b05c800ec0800067080014b03f381004837c7b000640809c010043f880180800af1002d48800e06c464007c08039bb03d854810a01aab000f642b36c013008034a5003b7c809c08244bd0003248006080009d18204080bc93ad48003c0806a8d01b6b08162020fa400767f3e600192080da5f00015c8246080364d005250801408020fb0007b880366a603c001e0806e290043a080240801a211fcdc88024080810d001c70801c01ab38003c08019ed01b06080d8031ef001bc16bbe802d610caf4015c0818757000e948008d6496c004e081b5ef000088802207e5ac0002080737f0009e0803c08fc17b0000588012,
  0xb09344000617edf000ae08400090001e4803c081857d00167c8024053aac005808fc7c00200800d8d001f54801608000df011e08803002c2680030134c580020081ac290001188004080040f096990802c0826243000068800c618aa00022526e8400cc08003fb015e348098096349f0000148568080953500b814801e0607f8000e080097139866c8016080023b2010c0802c2460880004083a11b000060805408008295aac68801211d12c005a080008b035ca081ac0806c31004528819e080006706d0dc8010192b1c0060080018d00c3e480504e92bc0010080083300387c803e0211f0001008060f500c51080201c66f00018080092b0570a0805a05cccc003047c90c004c3a8d44002487c4d4001408002930072a4802404f5ec001c0805b3d0003e481561c4d7801ce08afd7d00006c812209f3e80016183dd40290c4668401f8,
  0x8004d50059108050058d90001808001f71362a0811224711c0024080007f08001b1053b1501aa08001cd080026900bd61005423e278003808eb3e7000028802a0801b7f00111480780801b55013454817a07a170055c17a34800600805bd5016c08802a01ece4000203e90000520234cc004a08018a7013a08801e1f2974007e08002519b28b080f008006b90551308004634ba8003e08002950126ec803408002f5029ebc800c1b8f4c00140854013000034802e04daa80018080d09f005da880600810da7005208803033d87800380219880054080163900554080a208072110002bc802a730c48009cb8057000521a9a3c001e080004908000610e67310066080027703e51482dc0bced40260080035900f01c80102f730c002416c8fc006808004091e5b94809c0800779002ccc802e08001a3b4870080e608016af003d7c80e40ada64016c08004c701853480440ff0dc0018,
  0x244c400a00800ffb000e94803c0800f4705dbf48042080161b0016b0800e4874e40042081186d0001308010473d300068095778d000020802e0805b2b01377c80140806f8300e77c8082080063d009fd88050080389901da88861608006bb06f63c818c0a872a500000c80e00800a7f001ba4800a08023b100072080061183bc00380800053c24e4480400802773011124804e080191500b0888038095108000608025ab005fe4800420a1ec006614b9c8002608099af006e6c801814617400b20800a3d00a39880a40800e950150d0803c080dc990019888054080028308003f10070f1001808011a5003f408052531fb40032080011b2ddb68800608013c3001e8c80540518cc0042080060d01040080f408071fb000d0882e8080005308003d70f0799001a08ab4e7000034803c56676400c40801ebb015dec80d23db5d0006c080085f001c6880560d5694000648f26000281e519000440800b89290fd880540828e710001a08058,
  0x2eca8002473b8600018082df830005b0801e6ed9ec001067175400f8080353b00be6c802208000c108001e704032100060829971000234802a08046a9000780803c80806803fc08005fb30525080c60da094008c0801a6900245c80240816105000584804608aa911000018804202333400b608010a30015f880dc0801a9300efd0817c0345b8000a22a82c007e0f9e8800140617c00004080069d01f4888002025bbc007e0e3ff800cc027be0002e07551c00b618bc78003a1d2f2c002c02cdd4007e08006df0043d080700800c9500501084520803a5b02291c8060033bd400040343d4002434c3a4001808a2c0d0000e4805a0e7378007408008e1001d3080947b0018003e0824c79000644801808006b9019fe48010080234505eaf48054080022d00878480380800c250025f4800a777390008669839c00f4088133d00009c8038,
  0x15098c0064080ba2b001d4c80260c2ef0000a08000970c3ccc803e02170000280375f000d4030a28001c18c4500044083d8ef0001888064080044f3c6480829405b54801fa080775f0011b481c036b994008c10af8c01a20219a8010206d35c0084022ac4000c087204003e01caa800180803c29002668800404f4d000081ceee0002a08001f30d5e74806c0800b2d00c7c48016080246b0d312880261ca50c001e080004903124080940a8e28005610c01c00120803b81007ee880b2080044363b49c8030080010f541284805008061ff013e6484082cdb5c021408007c902fd54804e0806c350011d0806c0800aa925af8880360800a616fb76c80da080006708003f505db39000c045b8002040801c4f03cc6880460351cc000c28d46c0002080078d4b2c3080340805149019ba8804a01a6ec00a66ecfb8001a08015d70f7a448036,
  0x364a54007002919c005080ad9401fe0805d5b0004e885b208005d190b2dc802e08009d900e6e880180a60c8004208d9b77000024800c297bc4001204f0f8000608000654df754802408002235dd4dc82120801241018d3080362ddb1c00120800b930ab5c0801008005bf00d0e080426a36d4003821445400040811c3b000624800e080142100da68802e4bafec00a80483cc0006081650100219080026f90dc008e08002ab216ff0805c094fe37000038803a8c7aec00120800b29001fe0812e0800d5500fddc8052b159a0015808000952950d0829e0800287a3b3b480420804fff0003f0803620ef740024080110500e9048150086936500003c800c0802d1d000bc4830e2260e800180800d030d5028806a08005a785a87480140819bbf00034c8012b74d68003c08077ad018b608046080269b0183cc8006080cca300013880560cd5bc006c083e66300005c801009f884b00000c8020,
  0x75d704009208009fd0030b0802808004494e7b0080a208061090034448030135624002c0803191004f1c80100c47c400566640880028b10408004407d8a0004604362c006201f810003a080047f0c34bc801a08012af007778814408000ef02ab60807e7fd4ac00880801499000b0480620826749000970804065ba70000818da800028081e9a90000f0804e08002a500669c800e4d15c8010c1834e00086080636d0005cc8292080ec6f003090823a059ebc000608000f1200a90801e11ae4c001402eb74002e753270006c080276b03acf881ec334d4000082ab3f000240701f8001083da6800ce34420c004615efa0006855121000240801a2300ffc8800c0800407031fd08034080137b0064f8804e32d7bc001a0823597000f68809c08000250800053c1b4010004045c78000608006490040448068080e9ef0002548054,
  0x1c7f780184080035502142081fa057dc400180818c7f0012ec8064080146b131f04808608002ab0276f8c1ba44883c0050100002925022cc046a4fe380006026afc00440800955003cac80240c7e94004c0c96e4005c26f09c002a77a66800d8032cf80262080021d01334480fc50da2c00203f1a54002e0804c0f0003c0802a049be4014a08025f700781881340801df50dbb5080a80802ddf007460800a08d2ead000024802c0817c950005ec805204afd0003008006650e26b0803808a05650000408040080010f080074f00f241014a08024790010448140bf360c005808001cf28c134803c01c1c400080807f43003a24804c890a540054aa98ec002c09413a300002c802804584c0012065ec8009008d8c71000018803603ad9400a40800a850ce06c80520806dcd000b10804a02088400101cfd1c0018080010f13f97480480800ac100d05c8084,
  0x6c540000e0800ec3004054801608000efb2bee8808a14d42c000c19b48c0012080aec50043c88014079e8000480807c93001a90800408084cd00058880f60800e1701863c804e085bd77000060801405b6e8001e080f0d9001d5c802208023330042a880320806241003d34802a08011d100340080045efde8001a1e1684003aabfa50008a542a54017acd8588015e9a8a24016002eaf402c408002cf01044c82d20800c8901a720800c02e268000c2d00b0002e08001751e1af4801808011a7009d2c80260fed98002a080de3b006674803c0801a89003004805a08000ef6162f8800613e2b4000408079cd0002dc80504e92b4009a08001eb0c3090805c0801ddb0053988022080f50300015c80080360a4000c071d4c00b408006a30192dc802e8f7bb8008a080089b0036fc809c08000bf014bec805a516f78003c0805a29001cb0804a08025b10fa664802a,
  0x800ceb001234807202a9e8001e080091d0044cc801008000ef08005bf02dce500440800067080025708372d003406956400180c3bc400c808039fb00333480180807ced00592c800c0800dd30022c480282037e400080804e3d00290c809a032fd00134177b680382080187d00117c84c808019ab003a7480080801d7b0029a4803608006d9006508803c0fbc80002202d54c00546b838c003c02c58c007472a16c009a83be00001403ab58000a0802abb01b0fc8020080184d0258a4802e080028d008778800801a7580010050808006208001f3009094800a080065b016860800204a7440028094d235000024800808043370037c4816e0801d2301cea0804008000ef080013d011221004208e3e39000024805008007cd017bcc8052080e83d00070880120801e0714859c80a429d64c017408002f5005f5c830013b934008208070910075c080f890ddf00276080006108000ad08a32d0040080258100423c80d2,
  0x820c1b0000f0806c08003adbcb2788002a89ea400280801b7f0092f4801e01e1680002080260b0732d48078081799b000214800c028d44002244df48009c0807f61000ba08018080006703c5d080546a8b8800aa1acb1c00d208046df011ef08064063c48006c08008410103b0802a43071c004801f2e40026080044f31fdc0803c2a7918019c0800ce511631083b40800c110865f880a820c448006e080664d001b1c8078080064903910c800c08037a9014e84802ecfa2480074031bb000240800119681a788054082da25000a408010080083304c4a08002080adc3000e6c800c18052c00040800059032afc80245699ac006208005ab129590816036ecd003300ab270000c0c4548003208253f70005a4802a080f2bd00308080060828d51000244808e10c69800080802c3900101880221c973400ae27622800740802a5f051ec0803c0487580006,
  0x92eb4006606b5a00006080c83f00106c80a2080017f16913082b0080062315a35082f0036830008e8cc3ac013408000830afb7c80541070a400280800301006bc480120a17f0006e0802b4f00151c804c0800f95001e54807e080026b0162c08116080079d00770c811808007131cf56c80140e632c001608004d503e5508036332acc00380de52c002408006a16070848004080518f005ae4804208099ad00db6080180800c5f00bf1080144e6238006a0da21400120801d870636908092080f00100304480ba080314300d598806c0441a0002a080122b037ec4805208000fb0f5268817c0e58b002220800af102b6b485e8081b80300026c804e0803daf00148080405931000006023bbc005a080025702acc08036083783b000054801208001070a1a90800808126050027a080220809fdf00390c800c08078a10076bc80320c4e20000a6b160c0032070e38002e02565c001e,
  0x907b8011808009eb040128815808023030cbeb88082080433303936c8126b84328010a025b4c002e121c6800481c8fa801ce08002330ea5ac82ea08009770031d8809401afd000149b9488005a1a8dcc00460f71580086080410900514c800608030fd01d2f080040800821659ce8801a080048b00430c80047d7c84001e0816207001470802601bd3c0012080010d08001e70e1401007008021c101f4a0808639b024001e0fd588005803631800267d05b400360384d00028636ba0008c69482800a808002bd0057e881fc0a1f4000de62223c0222080025908003a10098410480080049d008ac0800e0801d210082948028351804000e0e1818000a6e7f9c0020081ed73000d0c804808049e1029434802a08001df01d30080220810d8100252c80ae1a262000080800059080015b374dd10046c9bc4c001e8aa3680002080266f000d04806c,
  0x266760009c080b6ed0005288014080349d000640809603f73c003602a9380450a8f008002e4b7adc001208451930000488042080003d08001f305bd7d00b405d48c00b608004b101211080300279b0001602475c000c188934006e080efe10060b08096b687fc006c08000a72c8f6c801608000e307e000802a2025b400060b1120003c29b008001208029230278f4800611ffe800240941100020031630003a08017e1023b2c820a597738024002b2a8001e08001a547f88c800208028030348c8801e08025cd01426c80460804bf7019e608014080489b0066f88046080136701f914831407ebec0244070e24000e0246e000460f5e14001a0807907002d208072157774003c03a8340010080561700ea3c800cc1992c002a080f9410012188020080027726f348801e02de14001806d9940022080148d0013f88008,
  0x8018d70069fc8378080004908000e50499bd0036087ac89000048802408005d10032a0803e39499c001e08096a1000458802a1f7e9c003c085cdd9000194801e080276d0065208036079cdc002e05545800f81e6968004e0809a61000244801c490a94002c1d722c01d4080803f000d34818a0579c000926fbd8c00220adb98004e080032900c894805c33076c0028080708701eb6481e0cad7cc01a4080b08d0061ec80c69ca1a000020336c4002808001fd08003d700c7450036080055105be60805650cd7c001c07a664001a93f028001e01bb44004603630000020224d400b2463fc8004a2b9f040042029780000a088cc2900009c8014081ba150003ec807e0806d930018f8801e8307f403d20803367001e88803408066cd00e7008036080484004a08cc00001c22cab8001808c123b00001880389338980004,
  0x22b3f0001a1b03bc001008039cd02781c801808ea1fd00005480c6080026918a8c0801e080025106c45c844a0803dab00bc70810e6b432400140801a6b04e85480120aeba570000088010081b6eb0008b8804e4c0cbc033001c82401920800d69003c7880142e5c20003008037070007c08018080275302951080120800aab011e54802a0870e29000068801e7840b4005a080e3ff000338802a11d73c000608001f3080027705d4a900462751b40048080303701cbcc801a0800713432aa8800c0804ffd002c608034035208000c080023300c5a08168150ab00068080055da12cc08156d1e624000a080001d1be4008014196a18003cb2dea0002208000bf01358480444b7ffc00100331a400320803b45016330803c025fe8043c080011b08001371b252101200562200084112b48000c08001e70fe640802c08618b50000b8800a021324008609d1a9d000008801608001a504944c806c,
  0x853eeb000218804c0801df50444c08018080511700063080600808cb1004cb08180084de5500003084ac0800e570021688118ae4068003696bdcc00de080006b08000a788f0210062080821f0043fc804c7ee91c01ce084170b000078801e064c44001405300c0048089a15d0000c4802803057c0008080f0a30005148066080035b00f968803008250810000c8803608083a7000214805a08015410a1d98801c08007eb062970808c6766e8000c05716000280c9870005605cd8c0702080010f08001eb018761002e080022300bc34800e0828c370001d8800a23da8c004208025e1006090805c0431f800649dad90010e08028310120b4805008172e7002414800c46a7dc008808024f7002a6c80140801297110044802a081f00d0001308064042e58000210639400100f2a6c001808003290994148092655810001801b4c0002808002ab096090801807f8c0005a080751f0005c4801e,
  0x86f2e9000090805402e8a80038118aa80048080014b0129588076080673100066c807a08077b30010188004080033d007680801408014b1000cb88054080746b0173b0800c1b26c800b2083f2cb0000e4803e08000e31d8648801695127c005601d320000408044a50014e8803838997800de080074b004e34801ed7ed30014a0805bc9008df480be080586f0014a0800808006f100493080820803f91020e5c862c08087170025848034080014b00ae9c805403a7f4001e1507f8000e07fa1400280ef55c0018080059348750c809e080161b152c50801808039a701106080120a8d24001008ce06b000084801e080009701f02080669b670c0018cfde5400600801aff00137481340812dd3001fac8078087c64000408024f506b2bc803236ee6000420843edd0001dc802808148d500014480842e460400028318c0002a0fa70c001c10578c0060807174000e,
  0x862d250000cc801808000d301641c800e0800f473bf1e0801c0622c8009ed802a401b0077d44005e08001f30432f081fa08011ab0028b480b4080001f083d4c81b0171244006a080ddbf00024080148574e8002e0801fd30602c4802611e070004c030ac8003808007c90365a8804c08277930000f0801208006fb03894c805689510000a608050d5015a2c8068897b54005e11a3180054080019908002ab019081005608005ad02ab7480700800f4d2f5bfc80de74cfb8015c065b80009e18f11c000c0806c7d00314c813019abd401340807a2300025c8006080029301b2188046080a7ab009234804808000c5080059502c0c50086080004f0399d0803c0803c1f02a3f88054063370008e0943e6300003c804e08001510b14f8818c08001391056c0808c0804205001558800608198eb000154858005c3c4001a244fd800240800191565d60806408003ad014f288044a71b900022445c5c007e,
  0x8049e7003384805a023e80006003aec000ea0801edd006d4482ae18000131effd0c19c080101f00124880363895a402ee3cb7300008080e4a9001100800a0415ec003c0803db5002c948096080009509a698808c0803e6305c1508066097094003c1f83ac00180b8f39f0000048034093e2ad00003c80023a9e70000a0875d090000fc801e08001c903e40080240805dd701a9b8807808376ed0002b8805436426000020803bcb004d9c805a51a70800129715ac001005b41c005001c594003c0c227e5000004811807fd4c016a08011631ccf7882800802681000f7884a0328118001c0800cf10083d0801207892400300800e0901eedc802a08083d700052880442d4cd0002a08016f900f6a48028080249b02d3fc800c01ed4400380b72d4006a0800e57006210801808001330ae900803e080f91d0002e4801808026f50cd2dc80ea080067f013480801e0807beb0028cc804c,
  0x800059080033b0292f902a80d3fe8002e297a44003e2d8480000c080178d0130b8808208506d700015c802609ea980018080091d220e68809a041b1401f4080f35f0004048006be9dc000102bbba00014080b03f00255880d008003d77c78f8801402a410002408168d10005a880100804e67001ba88108080018504ba38806e087c1bd00007c81963b9d90007208014e703a59c807208018e5070f38800c02fa3000188bd5200074080069d00345880a008006bb036498828408004250d097080c604b04403a8081dc4008416dc4400160801597002e208026175c6400400b49cc0030b4afbc00120800283b082908020080159b2db6b0800c2421c8009c108b000004065da8005408116b900021080cc083aa800560802a6d000f34807c080033d1195bc80140807e7100061c804c082b44700017480240803dc10022d480240800c3100d14c801e080128f012a98802a,
  0x800d6904f7a080740801763030688801e01ad7400160827f310006f08044615e68005455e0a000c6025d5c001e0804f9100e738805806eb68004809aaa3f000018800808dfb800300b5c687000008804211eabc00040875bb70001bc805c08037f7017d2c800c3ef2f40030064d0c00363d0780001e037b34002408001010d0dcc800c08009890a360c80580f281400e408000bf08003470242f5058805e40400263cec30003c0272c8002808013450aadd88006080143b0dc0a480020804e4f0182688022287eec0032275090005a485d7c0060035d2c001e08080f50006e0803408008ef666498800c080074f028b60801ad75294008404a2dc0058080900d0005dc807a083f1eb00008080b409851800700e1378032a080201b030abc801a0806839009470802a0808d41001c7c803408373870005f4803609d6c80104d3cb80016c,
  0x801e7100288c802608006fd002e58801608001370352148018d9aeec00a44f129c000a080132d02cf70801eb8af3401e046ee94002c0801a35002d1c80300850ac001208080bd00150880a20a641400129f3eb00010084a6a7000270802c0b71ac100000880f608064db001f4c810c080044f01038c809208005cf07ab908204451688006a0802d07077664818e58f53801680844d800040800a57048780804808030bf068a3080305cd0900014080110b016cb8806c080575f00acd08004ac114800b01654b8000405f2e000088c75f0001c0800259146ce880480807169015cd880060801bbf000cb48060358224009c02b3a40554080623b0067b4800608002cf08003c700f231000408005270800779004c390014aea5a0002413215800340833fa7000750800c08005e7008e6880720809f910004a480181a3c34001e0800dd301d29880300800af37cdf5880cc08003e500a9508258,
  0xb9899b000004806474e52402c40800c7737e72c80c8afefc400a0084755700012c800e082ad2b0000b0803001dd10002abd51f400640818e59000114804e253e180014080011500d990800c080392f0259488018068cc80006080c8ef0076c48006cc155000ae788134003c01dcb4004005796c00600821c470009e4825424f8ec032808001370282fc801a080024b08004fd00b831002e0907d4900003c808c08011c5000d8480540809ded00151480b80d218c0006080061100b3e8801218141c00080800c9113ec1480ca059490001e08046c900d08c801408234f50007cc80660800125104ce082a40802c2302bbd8802a8c8bcc00c608002570605b8802607bbfc002413ad640018b5c36c003617c0d8004c08113810008d0803807b04000044c3ed8001e080416b025d4c8182122728030a08007c9011f0480d8841be400b6147e68000a,
  0x71a54c0098037244000c15068c001c08009eb00bb44809e052220006a5c421c007e080760f00627080300804ded0019b0806e058e64000a0803a510078c0801a08005b307243c80300326d4000692eca0004608003771914fc802408093b30003b480a4116b5405c20dc680001401a2a8001c08000430b1c60808627b84c000608718af0000288004080446f002a0080800836bd1000100806008002931c9f40808e221ba4000c180aa4003e0802185002270806a08001a50bcc6480020a4a231000008802a0f4f3400820801ebb09aaa08132d6b0b400aa1f7278002a080181d03c6ec802a080002f0c9800802279481400360245d00042080a033004a648270080016708002e3028d4d0210080006d080067902a0e500f0080556300873c8044080044f00695c8004080083305646c800c2eff74001a138df000180819b7300016080063ba84400041934ac0080,
  0x8beff900003c802616ab00000408000df08001b10ff01900780820761000be880120800191048f6c8020080af4f00660480a69b0478008c080008b02f1408016081345100030c800c08012cd02d93c805c08000c701d2fc809c01e67c005e08022850082b0803c080b443000768811c080d2c700016080dc147df800fc0800043040bf082060800cf7006f3482bc399eac01aa700638001208009593121a4801ab7f2c0000a0804c61001224800ec451f0002a08016db0392cc8004080097702a4ec800e0803e810532a8808a8f5124004606c6d801100800c73004528800c4b61c0001808024d706a150807e08017e90d1e4c801cd45a4c0102080035fdc28288228028ea8020603da2c0084080021d08002e70099f5002a2e2d60001008002695faf00802c08e6725000068807802cb18009c2f288001621e7bf40262379818000e08048a10006ac805e0800d8106e2e0801e0f71040024,
  0x76a638001c40ce600056080be2100172c80180804807017b1c8024379a8400240802beb011ecc8030088ecc1000034802a080009d1ac20083e80805fb301c6b080a408008e900b458805a082b5b50008b4804008009a90fe1fc8348043a64003e0805b870090388022080232706dcec8012080013702eec0801a080564b000ac4810011eb0c0080082c77100061480a0d4b53c00200801d410322b4807e1a1ad00018029aa0001c08031a90916988008097dd8000a0800449021f0c80544abbfc008c30844c004c0f2db4004408005d5d27afc81363290e8004a7d0edc029a092b4a3000010816e0800665006b2c824c081273f000c4c80e8a23a74017c080114703817c802879497c0018514ee400020800355084490800c08038b7078ab880160802db50005c480500edc2c003a0208f8002408019a3016b30802408056b101933880541d14e0001405f0480016,
  0x87fdf3000118805408000430a0510801e0804b3b01236480640801e01015bf480540aba60900000c82fc0802e33000964800610d62000400801da501b7208012080004908000ad5277cd00362af2d000560811fff00053c809608003050a72d8801c1aac000014080072723e018804008018b900aab882d63e778c02b20810ccd001848800608012b511fd9c8044080033b00e584806c08012fd0048bc800c08909d10000ac8006430b08006a08000590b745c80081b4b4c000608028c1000838802e0802ce90984e48008c4bcbc0046080007105fd308102080013d05634c8048310764005c0800d2b00737c80064fbcf80022098f91d000024809e0800409053ee880ee08001e70b3f4c81bc082b3c300087c80069b3598003608002c5124aac80565b1a80004e080021d010684806a080008b68ed108032cf0464003c080671300098c8024a3249c004e026450001008005ad0038108068adaa60008208040450006b48002,
  0x5b448400ce061b68002a0f82dc01b60824551000dd880f601c07c057c081108100272c8052080017f28f6e0806c0800283080033d02eff90048080cd31005d48804e08003f54dce8c803c140c4c000206b8a0008a080283f009dac8018589acc002803c594001e0801a21015870801408142430003688078019fb8000c4968e000544754480016078ec400080803f0d022b7c810068ce5c000608025cd00717080480800eb701e120804212f54c003e080201d045a60801c0e20f8001855b2280174080151f00657081260801d7b05d18c80ea977cd0032608010c90db58480b4082f63500010c80905aee24001057429c008c080fc9500073480161dbb1800660ad85c008c0804f6700b354801608000c508001d302b15900740808e7f00c9408072080359b06c13480360906700018080614b019cc08064089e61b000018804808021b510f3c8800608001eb008d548032,
  0x7bc4880016080103900dd948098027274010c9398ac00c608006f13e19a880444a6660000449cbd80032083a49b00022c8006215968002a0800b15008e1c803c0800593518984802a0831c87000088800c0a0ca7d0000108030084d6170000d0802a08018b9000fac801e4eaa00004e1c6774024a3c26100032859f640054080004f080013d1366ad002a08617000040801459011cb8800e02ae0c00f64d92600136080018d04bb3481fa08004bd004d008210ad5760008e084046500036c815c04b6e400260800035080006b1bc4c1001cc5f568009608019b106eb4480020827d37000938801608141410001d4800c0ce94c005a0800397003ea0808c0a6b847000008801219135c002e26f838001e08001a5080038f00ed5500aa080997d00fae880060806b9500557c804c0c77f400fe087e22d000038800a086f1c000608068870142f8802c0847c35000260802805535000c6,
  0x800859001ea0807c10d4d800240800955001860800c08045a30346c8803808003f102e4d8800c08024b50a94c0802826c910001e08008153e18f4802a08026350f80a080800451a00040acbea000080803821012a90814a08021951413a480a826d02c005a12ecd806d008012cd0054a8801808013eb000c4880541c464000960800d8700dbb480600803a790145ec800c0cf24c001e080021d35b380801870dc1000623fdfe40006080004f080010f16478100283ca530003201bbe400280800a13007104804a08002a1006bd88052080022d00caa4800e0800223018fe8801627081c0050086970900017c800a080387d00d9f8809817588800780802a6d00195880c41252200176080d82b00013480de0748a800d603cbdc01ec080273700d76481c20801fbb0069f081fe082c77d0008ac802a744ae0004428dae8000408000ef37a9d0800e04598c005a0800b8900be40800c,
  0x8007cf1403ac800e514cc000d806a090044a0806949000c6480f008001a5080042d01e27500040824cf10002dc804ead5728000208081bb00b3b4801e0811ccb002608800a080050b9f41048024100011b02a7a4807e01c9e000240800617515388808a0800265048e9480a20800ffd0012c0818808001fda283f08150082c18f000170803408008ad015e28808a0f0b34003e072128002808073e70025088032083ef2d0002e4803004cc0400a00806697011c048014cfe1f4006002864c00040800805001bcc800e0b1e2b7000008801645bd24001e08000e3080015114df31000611b9bc000c080063d2ba634809c0803ff100534c805a1122c0006e15aed401120d8240039608002c502349c845e0801ad500224880060806ffd004274802e08004250197d0803e0815ae1000a7c803c0801d5d002dbc8082117558007a0841b7900034c800a124110007808010b123aa80802417b998006e08b70d3000064801e,
  0x5349a4000a080ac63002508802a0cd1340024080d513000774809c082d54d000174801e02c568017a080055d017d9c801a081a2310003e0800c080321d00246880840d5b000034080051729bcc88080080038f02c1e8822c082dbcb0000c0803c08024a1002568800c7f8e10006e080346d02581483b426f2ac00400800a2142204c800c08039ef00345c80380800fa30102348004080038f13bb1c8080080013d0214848198080335b046f3c8172084870f000078801e34bcb4005a080076d00b5688014048c10001cb598d8002a0800511254e8c801e01dbc800141f414000521211c400d8d747bc00720803ca700eef880440816bd3000c8080d2080188f00346c802a08014bd0c7d98801e08003ad0139dc804608208cf0006c0803c080b10700040880027f4b3c046ed1cbe8002a08013eb01205c800a0800043bcac00801408008cb6d59988040080169f078768803c02e3e0000806f9d0003a,
  0x80034700c044802a08043eb000760802ab1c05c0030aae514000c0571e4001008006df1a32a480500801ab1000a64800c0801a890030c4801201f9280004051510006e02eccc00180f7124005e0800c9500b4a880d20803bad000bc4801404493c00480800b470021ec80b83a0eb4001403948400360800b939db8d8817a0804627004a748018082452f0002b4875c8c9eb40034399c840018042c54001208006ad080073700225100120806d310049d4801208002c50051488068084a280034080125f002f708006082162f0000b4801e01c81800200826bc700051880462da7f4000208e048007c08001cd035a00802a084a3c500003c800208519610000588046087e5d500015c807808013ff08619c8044a3990400401d115c000608164fb00043880ae038dcc000646bdb0003e0809af70026bc806c096d5df000014802a5f0978001c0801ec10071708032,
  0x8e664d000010803a3b220c00360800a7546437081b25966440006091aa7f00002080280800053080007f4cd611009e6a2e14004e2295e8004611529c005a08003d1008b3880500810c7900228880040801073001c5080601d367000de062d84041c095a2c02f206ba48000e080037102dd64806608000a7080030104a7110004083111b0009788006a26384001a0a95380082ba4bcc0018081b3a100063c80e6081798300063880220a575c007e05ff8800920af6cc000a080004908000a30f9c9100680668c000220c7c74000e0f5860003a7dcf1c008408018d9001d1c801201a040003e57076c007e0805d670262d8801829a0e80006b070140006080683b004900804e07ab1c008408008cb038654812a02bd88026a1280f406665aed180024451ce000260801d1b00180480060804325000d2880220346a40008,
  0x70c4c0004537abc004a612070000a0c5eec001e0870ea3000120803655d004002a031c20002446b4c80086080135d04b2748510019fb400e41304b40004080557902bd34805a0805e07011268801a26d85c001007f41c001208004270e7a5080420803daf00adc480542c56ec00b4080038b080043f00669d0008041a64001c080675100c4d48024083fcb50002048068095861b00002c823e283140003c21eda8007a0801a350624dc802eba1c380072168264001a080047f08006ad0056e1001c087bba70000d880aa01bcbc005408070270003a4800a04dce8009215f5ec002a0424a000340839be7000318812809c508b000008819060eda8037aa9420c008809882c001a080030593229080047b45d80086148cc4002a07c628004808021a110d9f8801c630060003c1c5c7800360801c730132b48026,
  0x16d2500002080094d008a9480880800151209a54803e611ea0001c086813d00007880b450b2c0000c08997f1000048801408020c3006800803a08001b7104154800c0802f4b06647481a095574400b408113590008cc80ba0a86e8003a0b41bc01be07724800708ad7e800720800665386e44800808055b100082c803a0800af11de3e0803e0800bc3003814800aad067000600800107080021d020bb100360803995000b1c808c09e81c002808f0c1f00002483680803703044a04826808233210001a4802a0804337002958808459370000903f08a00032080fef50035bc800a08001990800515010729003e3aba4c003634c4800010080de830005a0803c080002f08000e33eb909004a04ce94005a0beba0001208050e300a1e4809c080050300356c805402d3c40024081e5890000a4825203c0b000780ecec000280800dbd01d070800608004c1003dbc80326c6a000040020b8000da,
  0x806c8300877c80be01c308001e1815240266080074f04cb5080ac66e0b8004808104890008588024083ac0000651d1ac0056089d73b0000c880300832a0b000458805208011c5037c4480cc080d43300243c828a109f4801e60800713004f24815c1e643400360a9ed41000008801665c01c006c08005150363848026080094f0408f880340da5b0001401c74800241600400270090860001608013c3003a1480187ec894001e08b7fb5000048800c5cf2b000200801d2301187080060800c9d5e59c4800a0b05b0000c080002b08000b598b189006638150400f62e1e8000720800133025ac4802a8bc9f800805dd04800244c96000016081bd6f0014dc815c227b140192080003505f028800802e4f8006008012c1000e48811ea289c401341364e4007e0b56eb5000008801208018c100151c800684de6800780821b09000968807c,
  0x80086900271484e0080712100dbdc804c08010731a103c8042100027706d9b0806008214510002d0800e01f24c018608032f3002848802e08007270457a4803c08319db00012c802a080341301ab2080060806bdb00e004801808a542700009c800608003b900a5d8800c08013810029408008081a7050000d080160a47cc000208000e96cee0080420f79b400e8037e9c00020a966ab000008805809e688005045f8f800b4214df000d6a83d5c020613fbe800123788a4005e0805d3100b718806008001bb041e38827001ba68012008009436eb038828a08004cd003454804e0c951800360804b25001444802e080000571e80080320e1dac006c0800223010ab48022080554f00a980800c080ae6700139880500801fe1006d58800406f840002c0831e8b000088800c0213d0001008017d5011c108030080127d0097b0803e08079f700134c8148080317f0403a4804a113ad0007e08015cd0025ac8060,
  0x800305146220804a0872e5d0000ac8154080065502aec480600c2574004ec53ad8000c08012d1001b3080080800959002f608022026424002a0dabf80018080fe69000498802c0800ed1216d40800a0802e7f0adf94801206a7e8008a4b63fc000c080025f024b1c800c35b9140092080529300502080525cf88c0050080b6590015a48082080246b046c08802008005cb0b9d6880b20800d2d00506488a09eb1c400320824cfb0001d0801805606000120801a7b021a3480220820345000138801808011a500cbb8803e046384004652d64000080826b6300025080180800029080017f49a00100160489fc00cc01a19c005a210498000e0825fbb0003ec80820802875018e58805a162abc001424ab7c012c08036b90045dc80280a45e6100000c80b417412c000608020a101df708014783838001601ad9c00a440cd5c0028042abc0068149c440114,
  0x6d674005a05841000300801bd90051908020d213d0005808081df0126608066080033761b15c801a237d6000067d713c00640802d8906d374831e080510d008670841a08009f725abbc806008183a10000cc80380800ae742c9a4801808017770296ec80482b7f3c00400807a110039fc803c10000434fd69481080800f4f53b2b4807404152400240800685005e248012b19c1000060b8e7ed00000480e40840d150001b4802a2bead8003a92088c002408024850a2b948020080890b0004c4808403572c001e08010c94e6f588052080003d080004906d5850026b3cc08004c3b0520000c0805071005e388032080079f032a64805ac080f0007204cdfc01aa080118d01902884c2460c3c0084080bd9b00777480400805cd102a23480120cf018003cc1b2d0002605754400282a53dc006209dc47100001080540800a3110d4c8803a7d58fc000c080015b044a6c804e,
  0x80082104bdec81e80851e4500035c845a179a7800060800989007a1c80120801fd30032b88032043114002a131d7000d00802291001890801a080496900b294801217f438002e0818b650004bc80182a246c00b40564e400ba080222b00225080481b06c0005c041278009c72235000360802b69000d64801008007f72207648042080305500114080508910a0014808001f3080022d0285310048046e00002c0aa818007258d714003a0800287005cd083840801ff3019c0882a80807d59004cb88034050a30001a3dcfc4000c0990d4003c0890c4700008c80b408021f101025c80d20802a6505d5c08016324bc40020060364001c083724f00011480088bcdec0034080328d000e1c80020800f7f3af1e0801c6c4ed8004e0809b1d001644800808042cb01747c80280934d4006e080006b02df70800c08037010115a880120801169001c4c8018080268100802c80a0,
  0x81e99b000188825222ca5c005a01fba002462297ec002e01d3580002085173700023c802a081f0bb00052080280e4b70003008000ad08a7b0801e01b93c0084198fb40042600798000e0822e7900089c802e080008308d270810202ab1c00182db5bc009c10000497160f4805ac2a81000200255d0010e41ca1c03d808001f703533c802802cebc00240805cf9001194803e031190001c0800e9546e0d8803608131a10008dc800e083490d00077080ac51bd780026082a0c0034080023911079c81029adfa000e0599d20017467c1c80004080001f1ffa10808c0800fef0252c8803c0266e0001608008ad1e5f64801e43a328008a0976bc900000c803208001eb1b6a00801801aad00060069070003c073198008808007db03e628801e081df810004bc803806d54c006402b41c004407a5cc00b8,
  0x8001510263e08018080671f00ec50807c24aa580038082662300096880280826080008080055d01b338802a08932c500007c800623b38800900a4ff8000406b0a0000c100008b2d52f8805408005650e7960802607d4f40006080183b0044a88006080025994c6fc809a080911300031880b008060d90003c880060409ac00f008096c1004f4c800a08020b900205880660809da5000d74801408025cf00497c8042464db00018080e0050004c080de034c3c005a098cc8b00001082401c86d003cc33684800be0800e570383ac8038080033521d9c4806a080c145000138801205987400128e6c50000808032cb024260813008004550de54080920587fc0078080a9bb00aa2480401dd99c001a0800ddb447548802e14586c010408009d9001a2480b8086594d00002480240808bd5004794803874203400040801273043a7c803044de0400060803199009888804802c17802d8,
  0x856a1f0002bc8048543de4007e39c0d00060b3c89000820801867000c9c801e295ad000300801837001350801a088064008e08003d70583e0804e0296ac00920809ebf000f20829808043f90070508338080991f00f980826440c53800068265a4007c08093e5000d8c80187af37c006e7b9818001078c16800628ba494004e082a61f000a28800cc4d210000a0800493d4cafc8006081e8a500183080240800251025488809c080783d005370804e4305cc0072342990002a0805213005d9c802403a05c004a063f40001c08003050113b880380503780072080794b0009d480764d8cf80018027e8800560800d8b00d124801804d9b400580800095190fa480e41d946c07140800fd3053d24812c0800833001f44803e036b18004e6e5e04002a0a19a800400804555002598801405e0d0002a080df99001004801e,
  0x80149f04587480ba052310011401e028022808007b50074488034087da4f0000308032ba8314007808010c102798c803a080a41d000678803e2316d400102fddd40048638cac002609bc30002a08000ad099ca4808a0972980012080f5f9000134807008002ef0800443009205000e024bc80046080d04f000a2c80301613dc0030080059912e814830e81ce800048080346d0051b08004085bbf7000198801a0ac964004608001fda153c8815c0227d000307b3db00096ac353c04260567780024080930b01209080ce10cbbc00180811e5d0001b4800608019c7042008801e08003d7007414802208011c3049698806808004c7013738807e08afa2100007c803408699110001a4804a0ca730000608479510001f480660d85480096087e7f100007480b208009e31244b8801243ceb400f658123800561e58fc001208006a10044c88042088f9cf0001248024,
  0x835550002e0b2f8c002602e678001c028050002c01e8a800280814261000108803c080099b062850803604712400203c706c000a224f70005c17e1a8000c0803a270087808006babd64001c0803bd7016bb48066031a10005a1dcbbc02820805e13005da8869632934c005633eae000040800241416e98804a08029e306d724801208003fd08008050046a1004e0c2fae7000004801854d6b40006a3263800249ca7000042099f8bf00001480220ced18004208018fd030bc48036994f9800380866e7d00002880341e12f000b0080a51100103080100800287055710804203cec4004a431eb80060613a78007c08001af080028105aae1000606507c002611bec800184f886800d20eac74003a36768000f0080010f00f96080540809c4900a9f880ae06489c02b808008dd002d84807e6ee6500116,
  0x8018b92660c0801c095f880084080b40b000300816ac9164c0006730be000820803e0f04a4848030081198d000f54800624f2d000961ad0b400300778d400144be66c001608006550803d080140407c80012080032914d5bc80340bd684003208001b7142a38806c080031dd723608042080ea6d00014c801e0800eb72fdca0855e0818cfb00029c8210088cac004609da580012080015b080020b00b4e5002a34bfc0006e08003f108003f5004aed0018080082900218c8046082466b0000d880721c080c005408f336500002480202b3abc003aca30f800240800301029fa080381f30f0004604038c004e08008bf98a0d88084080136d02e080802410c458000809f668003408001c108004eb017341005a0803983002f1c800808009a3043bf48004080701f001fd4808c080044f013534810604779000180801bef04a820803608028bb039bf4800c08001b10099248042080043f08f6888044,
  0x8079af0031d4801444e8ec001e09a786b000010807808d3055000020802e5459dc002637bd18003c3a3f00006a75ecf4001ac2e6580010080004704cf6880180899c710000a880560803091000a3c8052080046905aee880b4080011903bdf080d429d32803ee08024dd00e934803c080013d55bd7483567b15280120083377b000148802e4664f400480800ed10068c4802a08041150031688026758014010e08003cb00faa08012b664ec002a263a6800460802c8700326480140801e2b00265c802a08003f5897160801608d8dc0018858bf4002a08030ef048f3080860810217001484801c081c7450002ac802a0804d0f001a58801824dfc8000603a35c001a0758c80022080f9e9006084801a084f495000230801e081cfb500044c8066081a69300015880460800c770f32f484d40800d8100a68c827808c875900001480364a52980058066948001208012c10868bc8002,
  0x109b18008c0800737025b2080ca08032150004a480fc0406ec001201b87000140874fab0000b8800605e214000c0523b400360635a8009608038a700ac4c800a127f6800320800df30ccc1c80720808d370017f0800a141aec000e0bde800024047db800340809fdf009150809e598fcc004c2fc3dc00081daadc00160800175080024b07524100d208001c9013764802c084a6401da038cb00076081b6770000b483cc06ddac003e08092bf0002b080a0080004f09b970804a0800aed0035b480287e3924000208002ab095c68803608000c11e4954802498af44004e080031d0337288046080075100266480983a9184001c0432cc003821790c00228834d0002a0f821400ae5b41c00014080089b08d23880466ae6e400560826a8f0000a082e2081858100108480f02cb8f400160487b000020494a4004c,
  0x30c2e8001408045af0010108064080065509fd68808008000e9130f888016080eab3006bc4803008002874fc6448002343b5800be080271900108c80122224c8000c0802813018480802a22764c001208ddc800429bab1c00c0080844700102c80080467840034080081507a88c802008012d100fecc805a081907b000ec881ea1f425c0002bbd54001020802597000c2c83960800515a5c8f082700b0c50008808000df2b2d20806607080c0006080008b05d2e880f20800c251303948004080229100c0b48014088f15900004c801008604c00140800bfb01e064800a0801a7b0192a8803c08005cb0aabe0805401c2a800120389040008070f1c001c0f528c00480806ac100eb14809e1330000018080780701b1d0801604131c023082293404a209ba00000ec617e4006a0800b5d0031b0805c172538002e080063d02c6948072080025902e6988030,
  0x3f4488004228f88400200805c2f00191c80340804bb500140480189aa8d40014083abc00284757c400200d316c000cca8b3c001c01b7ec002c583e940078080782b00050c8010080025f792b4c8044803d5c001608001c17e7f988032080011b093d3c804608086390009d880300804e0b0002e8801808007c90052688050080013700f548800c08029d5003b0080be0800bf5009a2c8734058574001808003cb2515b482400320ec007c0ade1400302f943c00020800c91335f30800a08047bf0019ec803008001fd00d1c48026760c90003613a6ec002e08042c5005f5880020868f5d0000dc802ac288d0001608014bd00174c80180800e6b00e67c800e9532e800345cd2100042080044528125c80aa0801a93006428800a080006b079eb480265596180022d3d694002a64e78000440800397017798803c05a980004c0807ded0004c88018,
  0x6519800be01d78400d412ee0c0060212294016c0824b8100024c80541df73c00062bc0080032080819d00509c802e0545880032080045d66623c8022031b900036800ed40042040200000e0800101080011b1b05750298060654054203da5000060800f3100245c801e0800295443af8802e07de74002c3de55c00060516580040080092ba40b38803c08002f9171d508026454964001c0b304c005044d28400180803325001754805a684848007c029bb00078080fe4d0009c0801808004ff013b9080600803491006c3080b6080098500916480760800d2b005fe8802c0801ca30468e0801c050c58008cae14b000e888d2800006087888f00002480200e8364005e02ce0800360801607014a54819208009f50c5b988180080e6c5000a98847008013372e4ac8803657490c0076100470000808005817c38a080f4,
  0xd0400009c07ce2800100800c7317ea58805c13eb50001c0800955047ec8803260e8340058080183b00690c807e0803d1f0030a8808604e4cc0258080089f00c8cc840208c4c801b60802fb300160c805808bf74005a08003b9004218800c0807d1d000300800c081a251001ff8801208003350a3f2c8020819f7400220795c0000c08397db000348803608007f700497480360800755124fb0801e080e4b500306c804a08000432c3180801e0800ce50025cc801008432401560800107187608800e085ef400540801003017bfc807008006d901271481d0223b740198252944029401bd840028081de87000e348008026674001c0803c17020a248024080142101196480620803605062c48800a08005d108afb48014036f8c017e02790000180800c8900f630803c0e11f8002c080222b05e400805208016e516788c80b00803ab70125fc801e27e840005408cd3800a8,
  0x8a3aef000054805008218b700023c80060800eb7004cd8806008002832b9328800c080e84f004a9082bc01f6380186080a529001bfc843a08020e3074e88802e080010703366c802a06760800300801ca5009768802608031190029448004080004703a4c4802a08003591dfdc08012080142f00ce64801a041ee80036081005d003724804e873020002a0825435000b74806a08000a708001390470590140443cf8001008a7dc70000d8803608008cb01a8d4803c03e5d400140817e450001e480060800acf03c0808010080794b009060803023df00002a08006a1917db4808608368150000e08042080b1f10098bc801604f59000da08474c023208137f500049880380893c31000038803c0804511006b50801604482c0002046fc0003a0837d1d00012c8044080c5a100016c81bc0800233006c04821a08077f3000258820a0da5ec0042034c800002048ea4005a043198004001b948001803a878008c,
  0x30d51c002803306c0042082ab5f000090803808002f5127040804c080206910f6f880628e06cc00cc86f1f4006a080001308000ad161839000c036ba0003e080098f00649c8006282a48002208012711e78fc800208003a100a030808a21df0c003c0f110c00280c636c0098080351d0485248004080085301293c80a208004a9013e48804a4f776400a6021f480134082c5cf0002b080882ba820019808034f10107d082a6080204d0021fc808408a984010e080159b344dc0819a01f11400b259b758001e08000f104518c8134080062f01210c800609f548005a100394000408054df0099b4803e0800d79002e4080042bc7e8000808004c1aa8aa880060802e7f009d3c80280800e2f0523748042080250700cdf8805608001c1019834801c0800a13089a24800e04b3080048080189d08fa6880c408000e5075b70811c02b34800180f0178002e087fa8300002481bc,
  0x1544400002083a901000424800c0802b7b007a2c803408036f70124ec80380800d8532cd6480040800bb7a86174801e087a68002608001a3443d34803c25d804001608001390864a880180804b8500100880900832b3f000048802a0cd11c005008002a11e4b44803c03838400100803029056004808a0800f5b015df880021779c4003c059074008e6dec30001e082050f0001ec80d80e57ac028408013df0780ac849c0800c0b02f46c803c08006d300cf9c8026084760001e08000c508002e708a73d00180cb24c0006020eb8001c7caa3000600801cc9000b10802412f9a800321479a400361cb7480010080021d010248813a082e445000394803a08097c300999080120efb8c0140080149f001f7c803a08169ff00067880384ae2f8000a3b15940012090e5d1000030800608001d330093c800215004000a82ca6100100080682d0055b086aa0801ea10d1024800c,
  0x45570004203969c015c08018b900090c8030080033d11879480aa080045d109f00805eda4024000608016450173b8807a0518d4012a0801b3721291080f83d5b00002447090806ac0846d8d00006080020800a317abc948006149fb000a20302ec001e99e8d00006081413d0004cc8004083b9bf00006c805a0799f8005041b08800100800d0f3538688084684fc00012080146b009ef4809c0810a8f0005f4801208065e3003b40801a0e8a5c000a0801d5d008bf8800e0801e17006a4c802aa962b80030b10688003c08058ab024af08028080438d051ba0802a08091ed00f75c808a0d5fd800b0080028348a2b88024080082900719080882bfd40003c165be800089402980040080052720d7c880140800aed001c908070080009d1977908446080594b00866c847a080458f0008908046080ae8b00141c801a0707b0002225175400240805093001af48012,
  0x80003d08000df28210d00e4080298300088c80220e0fa000420bf034007410622c00d8062cb4016205cd4000360836b400160800c890029b8809e02c8c4000a1d212800900641880080081b2950002a880b20a661401fa08029470009e082700801c4b00bc00809a05121c00620366c800f40f6de000780e1b10000e094bbc0040080f93b004824806c0801ee300bff48110080062b00478c8082082a1c9000108802408001610efaf0800c080060708006c50028c9004408009070337d0801eaee6cc0010080a4d10001bc804204b0f00002082c3d100038c8052080357100202880063e5b0c007a0800eed02798880dc0807507008e5080e408004fd0215e880fe73fe04020456840c028802264c005e08017ff000eb8800808097b10011f88154080113911616080140801ae3000f2880700819fc90003d8806e0800ed100301c8034c90774002615a7a8004c,
  0xa62f4900000880e408009f50217f080c00822df90002f0802e08a463b000054800619f81800247f8f000048507570004205a054000c7651ec001208001336dcdd0802a08001cf00c33c800c08b1ae5000024804e789678003608282a10004d480061338f0004e0802185001adc80aa0ad6c000d6080022307c8fc80f808000e30504c480940804faf028f448068c06164006cb3b49c001e0825e19000208807292ab9c002e0800bb74ea728800e071b5400042610fc002a08001bb216060801e01a1e4000c08021970036cc80302cf9ac01d4413cc401f808040310051fc804801aa3c004408970df0000ec838208146870037c880f808026150008d881300804ce70004f880240802a7303e2e08042524ed400bc07cb74006c8ba81c00220803275016908801a560c0c003c0bd77c002a0fc4e8002e08001af00ce4c801e08001b708003d100bcd10002,
  0x8015490161d0802a6bb32c00840e3d84000208022b7012e9080a0c4c05000080801343040fc0804e16d8840252080141b0040008040445c80002415d7880078080555b01ecd8805a0800eb713470c80420801afb007170800e080170900608c8046080019107ff38804e0ccc3c007808006a1002b2c805004322c00760800e7508ab108014080004f0844b880f008006410321b8842c035510004601e0e4009223a740001822cd900052641874007808069d300209480de0800dcd092dc080560e52ac004002e26c00441d5dbc000a08002516c9378803ca8e5800032268acc003a08002c51744c88036080dd3500075c800c080188f005c7c80900800241137e74802c0cd45401e6093e60004008008e9327720800c182d780030029118001e0800a57002acc802a080410b009c7880ec081251d000280809008030fd00682081a20800e090519fc8212,
  0x81ab0100015c8036080d3210061c8803042e118006c08001fd0137a080ba405534005a0800427acc4b882b20a803c004a0809299005440802a08000c505a49c80369a9a80007c0801e4900388885ae08010af0c3db4804208a1b800180c7508006608003c70ece6c806a08210b9000078802a080215906cdbc8008080036d01219c80a00805abb000d5c80300800347060c54803208016af000a9080160803bf50071ac803c0838d050000b4803208016b5002918801e02022400300dd384000a0897aa70000a880200803aeb048d28808a080017508001df02c78d00160f83b8006c0800bcb03c0608038038110004e09351bb00001c80763e14f800205c4118009402940001d0049ae0006c08161830003c881660800175082e9c808c08092210010cc83f60a73179000008801c0803f7d001080801e2f889c007e666cd8001e08007f7900b1c80b608033d3000820803005024000227bd0440006,
  0x20db800700cbdd80464051d70038e087507d000054803808022ed000d3c801e0810a11000e68800a08028d9053c94800e085c60b000278800c0803001000dc0800403d12800260222ac0076080016773cf80801208003d710749c801a080122301a3a8806a080269f01089c801e080042d0800683003e5900e00804b1300ba2880b21a799c002a4415a00030080015d29f1c08012080078b15e7e4805c09b936d00001c801253f0c0001e1c9fe400280529a400d437f9e400600800e9500859c85a0080017f016f0c823402b6fc001c0801d4b001af4804ed5a7d000062ea2440006080685d001608806e083624d00076c800a29fb08002008065b90004588012080d98b000604800a34aa30001403e4b800705fa3a8011608007c9021304801c03a62c001e08136bd000408800c0800b470020d080120805527000abc8018086148300005480262a0670004808116a1004ee0802e,
  0x5db16c00061868e800200a97a8007602c484002008002c581a03482d6177bb0002e4f196400d2331110012252685c016c100001308000352e5f3d00980801c8d15287c8064a2257400140807e41009c2c8096877f58002a0e56fc002e08001a300e5988024080556f01eed080c20817ff900154480ca0803d910181c880d208c6f4000c6078b4000808143cb000c44801e080064900b770808e65fc94009208032f30216d080c002f99003e20892bc00080cf5b400167072500050264410016c08004a3823b788074080016f0c8710804008034a5000570803222334c006a080031d5333e88006d85964004401f9f4000a037350001808664430001208026080025905e20480dcc3a62c00320862bc700002881ae080064100fdd4800c10b354004808023b1055a4c8006080b1b9008b3880328f3f2c005a037910000c,
  0x119b8c04806459e4002608064670002b0807e079a740040280d640002088c40d00013080120d5a6c004802025400460804a03001050800e08054410040fc8100049734001a777e00000a0801b3102009480323f9c880084088a9b9000080801e0edf340006080039701a4f88024090ee6b0000108004081a8c300013880c201d9b4000c1f352c001208053ef004fa8800a087213d00009c80b00865e5b00025c800a0801a0300c42080320807fb5007c7c80900800233080033d01762d001e0e89a0001e03a5940016091ca610000488086080085d003a0480066885a0019e08030a302cfd484800800133467fe4823407969c0004080877f0001bc805008005f30521ec8004080d925003114806008281570000cc804208046e50032e8803c08025d9001ad0806e04024400f00439e400880800c9173dfac800ca64dcc00629f5fd800040828ac90002a0807e0428c40018,
  0x626eac002a08013eb00257080fc31c4f800368702140124080007f21375c808c20f6d4006c080ac5b0005fc8048080549100044c801c339d1400363f3a20003c3e3538002a0800dab0d503c8036035928006e08c69c0040088e019000024802a0371e80026081748900040c803c05f77c0160080074f5064cc822a080181305a4a0849c08008dd006b8880188a24a800660804fdb00a23c80260fbf20003a08005b3035a84801e19221000020800a9f0e3e94801608000df2d96c0805408019ab0122b880200d35b8004808023f304e9c880520802e5b001ecc80b0223b3400300801d951af86c80f01077040018029894008a0803d430008c080460809acf0001a481e008011f50d8edc802c73627c0024080026903eecc80180fe234001202d100000c466c8800640804f49003c6080140839b2d000298802e08acd6f0000b4805a08016af00bdd88246,
  0x80129728fe0c805a08003a9197b68804a3a8a6c005a086b849000040801008000ad0af0e0800e080022d040da4804c081cc8100011480500670f4001e0803f3b004a30805208004cd02781c81f8169c4400600ea81c002a046d58008c0800e271b24d0802e9c170400b60800971076138801eb6c9fc000c0801697000afc800a03c8a0001403d778003c0fdb8000d293a054001e553ee0000c08b918018a08000a3080026907446d0200080affd00661c82a601ba780022402084005008011a50ff2a480523464a0000e07c21400104cdea40030105f3c014002d74c00c008002f501a92481961afb080002071ca400281a22cc001206702000320a411400220952cab000018805a0833ffb0000848042080035f019c8080ea066ccc004a080067f027f08833606ea8c0202027468007208015912ab9648020,
  0xec814001408099290002cc810ecaf3c000040832ef70002b880067c3f2c0096080033d0100808090080ed6b0022e081ca084e113000064801c01d6f4030e0399b8004eae62a400060800c73005cf0805a0800407039304800a0800115012d08808a0653ac000c9ffe04003808002570349cc807203887800241d45c000668b6cb400340800047080015b05c85d002453cd0c000c1cde2c00240800a6305ba348084083a29500021c80540860eab00023480420c9630005404ca88006e0805297006b3c80be0808d71003510800881bc60008408009e30029a880e416a650017a08004bd04b76c80160800059080022311b35100263b06b4005e0824f7f00010880b0381b98022019fa5802760802aeb08e2cc810e08012b3003d8080180800c913fd4108048080003b0800185092f4100503b6320003aa5bf94000e08014b7007a5080125d695c004601a2200012,
  0x1aef1c00600801421006d6c80240610e4003c0800943010874800a33e73000120872e5100008481e20d9e68012616109c000403987c00920802335003b5080d60a403d700000c80900815c8f0000e480a27ce720001a082b021000514801e8ad8b00030080065b25ee308004086b9800020759ac000408032c9002934800cc9e7e400680519ec046808000bf0800655014645028208072fd017cc080229ece14000606bd30000e60c7c400100acae6300000c80300801aa70009cc80080800e8f00206c80360a2d365000008818c08027ef002bc0813e080b7c1000574806a08e830003008009710ec25080120335f40048049d1c00200803c3500377c801c06078c00f608311cb0001f8801e08023ef005f04802c0802263018e6c80163171d800364459740074352cb40012904dc0010c082c08018830ef6801fc0800529004ce0804e,
  0x3018800b80800a63001788806008002a500f25880267e259c00240fd03c001c1e18cc003016c70400c20a21779000008803c522be0002e083f04100003c81440a41c4f00000c80d201d65800300801c550b12288140433748003a08001eb61344c804a080045502eab0801e08d8c73000044804ca8519c002a08009ef11332882b408180e50002e08150081573d00028080480ac810006a0800043485de4803c080296907968c805c0800425003fd4801c201e4c0020083406300008c805a0824a4b00014081120800329530454802c08008f900979c80420848e11000040802e080003d068cf4802a3ef3d000203cf2b000a008007b50049b0825808028d5000660801408007270479a880580800dbd26f35880326513d40058081e07f00021c802639d68800100802327000798806e04f9e40046080017f73632080c211ec54021404194c01b00818d3d0002c481c810f1ac0050,
  0x80316107259c801c08010bb0117b4803c0803571041004801e23731800c2083bdb50001c4807ebc079804f0448b780006080529d01185c806e3e7350000685ea4c000601b0f801080817beb002488801208246770001e480844919ec00240806a6700eb3c80223d2150002414fa780078080013908001f7028939000c080065b0afbc0805a347e2c00449f941c00580800527061be480ce08029030052e8803a0800107080045d00f8050224369d7c000a0804a8702e8d880b608001f338bc3c80421371c8000a150354006008ad5210000cc807208cac0002014e88000346c4db80006028fd4001a0a3dd0300000880040807dad001e30800e026c0c001e080185500285880286f5598009808002390db2d8802e081b65f00038480fc08981c100006c860e05ff98001e05325400c603df400004080001f0800419143a19003c565d4000a81bbc1000bc,
  0x803af3010998806841bad800d28b384c0010080201100126c802c08ae71500001c8012085a23b00002880720d453c001808005cb00500c81540908dc0096080007f3262e08048080835700da70805002b57000369320e400a00801069003024802c08005cf0c8b4c80be080006d3e0d3080680ffd6000660804a7d00a54c812002f84c02be080065301a54882520808c99007bf4809049d71c001608247ab0002b880ba080a2310001a4803e024c68002808023e3011ef8800c0a74f0000808899570000408094080868000c081e05b00018080261772e400d20801a7b029bd0803a15473400541c4ff4007e0987480018080002b10ea3880062f90c4002a0341e800183543a80338084538001016e61800786d9d8800120800a9300741c800808cbd85000014803a08027d1052110800c080203300f348805a02ecd4003e7471180012,
  0x8006236e3200800c083476b000788802a03a8ec001e0c584800180802b69004e388018c3c5c8009603250c005223b0f8004408044a50063e0801645f39c01462885980304260fa0010a0807ef1000a9480040817cdd002a9c80ec080245f00fc8c80dc0802c930033b4803808359c30000ec80180f6934007824cb0c005a2b96d00078080003b186b008034080148d023988801208000fb9efcf4803c7f8c3c0078049ecc0054086ed01000114804805e1c4001acd4060005a080a45700404c80160800e5d002040800c40aa180032364d6c0028045a2c008006664c0034027edc0834080249b00b4cc80b40800c777a766c803002805c004e08004d58109c08014c001e8001657a1c4005c08058f100f05c804c9e0cdc000808002572f5694804663bb80001a0801e0701ed248060080353305c8b4800408003ad01e4148036,
  0x4098c003e0d84c000244a9b88003a08044fb000864801a0800ab5341f908096080044f456d9c80a008001f7008fdc819e13b3a8027ccc86d000ccc1ad780096023c7c0020080c59f008ffc800c65546c00600d70e4006a08001b7181b00809608005bf1cc2b480080a35f40096080052900b9f8800608043f103fb3c801e5311d0001808000710800373044f6100060f8e84006adaacc0024808006fd10acf080a20800035886a44800ca02c8c001208ac4f300005080761839fc001408043cf00c2b48040086212b0000e4800c080026909b28c80900802d6500993c8020119a7c000c080079f005eac800c08001fd00923c80100803e0500666c800e172fa8002e080039703f084828801ce2402be4fad30005a080023b09e7b4822e4c32c001500800043080b2080cc08007b502aee8802a080276b0a10f480a20cbcd000c6081bfe30007bc800808b21b700001c802a,
  0x800a6100c6e0801e022994000c08076730005bc8010080598901f6bc80540800923083f648060080a6c900021c800e081e2f5000d28804208004090286f4803408002092ae4548024080027716541480cc081bfef0007d48060080b10700ab6c803c081f32500059482480839ce500005c8088083c6a700015c81bc08018d701b89481a616bec0003008a508b000020803a1efa14012c08004c706fd748336080210d002e98803870d7e800340803a150395d08008080014b04784080360802c59026b54800c0df954000608b132f0000508012480934005e080105127a3508008080004f1aa04080223d1a5400626107f8002e0804b650378cc80d22f7468017c0bffc0028629382c014408002f5db2a0c80021e4ee80036080014b00e764801e2a0b80006c02c09800de20699c0010080371b000834812c080005925d58c80660800c2f008f58802a0311f401bc038a6c0032080c401000658805e,
  0x800905d979d0801808002bd008d608078081d56700015081a65ca9ac003c080036d01001c80dc031b6c000e0392480070b44b7800f008b09ef00007880da26065402fa0532f0003408025f90074288056080110b036f5c805408ae4bd00002c80240817c65000cec820a080112713e368800a080119b003d2c8072227fa0000e08010fd00172480280a749f700000c80322e2670005e01ca6400c61f09c80002abeb9c00be080027700c7f8808aa7a0e40048084e340066daff2800563a7564000a027948006e08007d30021ac8046080019900f870803e080d6c700029c8070a2cda40260235d2c02be0816315001c2880101000067149268804409b7ecb000010814a7860ec00164bcd50000215733401ec0802795084ed480243c215c004e0805e730002f0802e966444009e081fae9000ff8802e1f6a7c00063495f00008,
  0xd800c000e080e25b0006b08022080038f018b7c826c081235b0005fc81661caa4800f208005b308165c807e0800049080010732898901780807af90008b881d008006a18eb3e8801001e318001e0e4e640126086285d000030802c526328000a262b6c00380c3e3c011a1b1de00018080266f00af70801802e9c0002260b25c00240814e7b00018c801e0800f5916b3d880900808bd50002e88038083afb50000e88246080136d0f1c8481920ad8e80192080e1ad00022480041a42dc00600801c33006bc4800608f34000e009ad00000ac2bd94003c0808cab00072c80860a6d1800b465080000780800167080042500dc31006a0800ceb3f7e6c805408003f5581f1c8042080116f3511b08006080033b08e7c4801223d5a000721ba14c003c8a651c001a1b87b000d6080474b01f95c802a0800257006ff080e0159830005a0809539009964802402503c0022,
  0x8016390466d48006028500004e0858849000084803208009f7002600802808016070036f081d635ba2c037610b22800261d4d4c004e08001c12a48b080180803e3303e200805a08010b100bcec80960800301080051700cce1003a0cc62400020a760430000088088530a48004a0690740024080025f01142c809a08704410000a88018080445100b68880540cc3f0003001a6d0002c9e0798010c0803cf702bda0801a0805d19022b94809a4da408001406b9b0001e080246b02db3c811e0a22e802e41b77b0028e0800d7907fbc48154b4351c0008081c48d00026c80044a2cec000e08004bd1beeb880720803761001d2c801c0804ce701f98c803c08131530005dc806c0800f4f259ca48018056b2c003210cb980028080085335e1288044080529d0105408034080949700d3088134021e30004096aa10003026f4f000560b20e400361f9cd80016,
  0x44c90009a037524002a080059919a2f880502ffe180036080224f14b53480940800a614e7a048038978d7c000606ad9801e408002dd7b9c90800c08000d308005ad021319001408000c501c39080642984e800fe08114350016dc8046d328a002d8080326b01b89081b40801d53001e188048083e8a30004388008080026500bf3880a008000c71dbba8815001aaa80108023058000e08009ad00578c80480801c4b0080548006080047fc83480800a35855400680584d40010103efc001e929dc0000808008cba9e850805e0806ff1007fec81d4085134f00012c8134b1bb1c009a081a9570001b0800208018e5000bec804c08001df068c7c81ca0ea70000700801dc50010e08080080d2fd000220827013504002620803b7b000bdc8044080215b11498c801c0801f970cb79c800212612800160801d5d014c64802603b240001c08008410088f88048080066502fb988032658cf40004,
  0x800d2b0025d4824803e024000c080a001000e2480120800d3d009710800c082626d00011880ca08005fb00663c806c02e5cc006c2cfb5c00840213cc002c0ba124000602a058004e080057700454480660801ddb0492a080c008002656442a0819c0800dcd002b68808a07a9640006080119b0019f880a208003050069b4826c0800a1f04f2048030361c4c000c184e1c009608000e5272a6883600a0b98006a551e14004e1dc23800200800fd1250d78803a258b4c001a08008a5074a108036139844000466ecdc0014080184d000a34804e01d5d8001c55980000360241ec003c024ec40012198f4800c608006a10184448032080566b0006f8800a08030e5006b34801e35aa38000e060c7c008e08012bf0040808302063854002809df14003213d8b800720801b730af3648096083c08b000128800406e2b00020,
  0x15957c014408015d70131f481383db1bc00ea1a9520000e08005f3013ef4805206bd60004e77c67c00740800dcd159a94800c025e7c00220593400012081b2db00020480f808005952a7f9c804015de24001401f9c4003c081c7330000d480060824d55000500808a08156d700197c800a5950c801260800e95058e9c80262cccc0003608039cd00090480720429d0000608015250108048012080001d1be440801c0837dbf0000788008080f281001168802a25a954041402fb0401f20246c8014808002f50061f8815272d0fc0016563268006c05a420001e0bc8d4007271cc40000c93ad5800360802b8d0055ec8078020c94003e100001f0800043091ff1007208024bb0039748046080970d0008a0801a03181c0016080046919f200805a53da8c00080804b130004248034080179501bf3c806e080232700159880b408003c70372b081ba,
  0xce7654002008069e50047ec806c0b9c56b00000480161b457800329ac75400220803341002af08068408a60001c035b38004a0a6e4c002408002f9008fd4801808025130501ac801204c238000608457cf0003bc80e871639400722bd358001a0800aa9253ec48046088c980068080e34d0004a881bcd4d6d0002a08760090000dc8526839c700054080667d0024d880ce08027530244048054080352d002e0c801c0800805001f2c80360800c3107ec00808a01d0dc00020801ec7002fc8808a080068300e06c8070080038b01e5ac802cafd4a4002401c06c007e08035bd000848800a081a30f0010a4803c65223c004e080146b004ad080380c8ec00150084469f00046080d60801ad70008c4801a0805a17005b4080120800841a21274807009070ad00003c801408002a501e8fc80360801f4b00113881a80800a3d02701880660800101da13e4805008006fb53717c802a08bdcad0000388376,
  0x4db518001aa62df40070de0234012c1ece4c000c0216cc001a08003b30901f0803409be561000018802411f22000e0bed9e0030a080022301ac34831a080010108001a50589e9001c03d560007a0f3e5c007e0800d4f3fb6f0828008172e50002d0804e086c1d50000e48006080db31000c48801a08017f520086480187e5abc000a0807ef1007fb0801a08301c30007948048126244001208076c3005528801204771400040c74c4006008006f7005dcc8020a4f3bc001857a52c002e080062301d3d0803608006a1003f3c804201a40000e408db2803660c21cc048e120dd0002408004a30823488016089748900009c8006493650002c0abff8001c046140003605b83c00421333500002080f1a5000814801e093a90000c080043f004378806c08018850297a08028080004f080006d048ab100260807edf01192c80220802a5506d8c08012,
  0x8000654f4714808217ade0004e241e840092080250700076080404e41a0000e08069b500133480e2080018501f800800c04387801ee082373d0011a4807201c838025c08069c500cb1081860800f0b04eec4832a08017d5012d50805c4ecf080030080020905e4f880580800287048fa8801208009711e98dc807e080149f178d5880080801a7b007cb880a80800da30657e8801ec4106c0030082f0650004f48022080a0f3000cd88044a4aa6000400802a6b01956080a823013000320800985a50ecc800c080574d00bbf4805408276b300034c805208044a5005208801e080e183001914807222f578013208000e90cb19c80f20306e000c4d732f8006e0801df9010d0c85ce080041b003ae0805a1016040054080019100dbb4801e080006743edf880aa0807b3b0005e480180808d37001b4c80d8080264b01d30c800a895c800002093aec7000014803608034630019d0803008020470013708024084f1bf0002d88010,
  0x809841000af8803828b548003408003df01518080aa08000837ad71c80762859c0006608005950156e4811649ca68027a261774010e0eabe80404a550500048080036d010060803a087410b00003c8008040d2c002e080006b069fc0801e025644000ec12278000a15d3ec006809263e300002c804c0802c0900a56c802c0edd4c004e0c5558009639466c000a0801d89008ef8800e08001cf010c24801e0804e950247a0805a08026dd000d64820e08055070013b0801e07ffbc002c0634cc000a035328002c35ec90007028ff5000180dff80009008946000484937700048080090503b04081be15685c00b408000df16618484d408019ed05d934805a081c74500100080600800f431a2fc08030cd376000040901ab5000018800c082fc4b000240802408015bb138468803e080ae8b000314800a080008b2ffef8803c0802cad0058b08026,
  0x3de66c0024049af4002c74c2cc0120080033b39191c8094080acf7001674802a08019ed0e0da880544c22400008070a5000b4080052f002ba880a2080472900f21481ea052a7001fa5a051400b20801609007db881283f362801b4080002b3827a080e002806000180809b6f0001d0806603794c003001e59c006a332b500036057c54001808014990045e4806e10aae8008208006532f429480660e3958001a259c0c007203481000120806b87007a3c8010081c6a300009c81741f4d0c006608044650008b8809630b3340246d3236001c208299cf0000cc831a0a4ae13000008805402c6c00006245e6c002404d6b400c6082da4f0009a0802e0a7951d00000c803e080050300453880480812cf70000f88084080201b0bb190801c9ec358004e080063d18900c802008001010b1574800c7d588c00720800b990099a08004,
  0x418e8000a04f4ac0008080199900176c808481004c001c08084a9000324809c5602bc001ecfc7b0001801e540001e082920900006c804a0810a750003d0805808d54000a4126c2800b408dcc6100007080a6080544900a2e48044602bac00ae04d1e0014a2f3f0c012c0b35cc001608000a708001671d0a49002471fe8000800801a21077080805e0803ea10026948074081861f000764804c08002c5057a2c80140803f4100335c8064080eae50018b4807e0800d2d019cf88044080b27b000290815a110c6401e8080258100074c80120804831005d98804e0bf17c0004080178d1e46a48066080c953000558801e41b62c02a80805f570005cc8208a50b6400860808d910003b0805ed85364001a4e806000640822b97000c1880b40800061026490801a0800ab52e630c801c0803a79021fcc8042080098f00600080600516c0003203a42400ea0757b80022,
  0x8008f9001a90801c080035b47e9f8801494ec700072260e3c00247cd924000c1bc8bc00480367ac00880666b4015e080229f0cc2508016395544012e37370800c47fc1400072b0982c003008012fd1c25dc804475511400040c953400123ee248000c0804133000ab080ec4d535800063be634061e080fe570009108034653fe800200e8178001e0b393c00040805dad00b15480180d352400500416b4003c0801a230f0c8c804ca9137c001e27bc880066080cb9900012c800c024a74002607b18800160ec76c005017efdc0046080392f0004808024085a175000288801e085d8b10002c4802009c529f000014800a0800095080017b05a439000c0800685041c1080480804c33009f00805a0800557011f34806e4003f001860800683009904833a08001a3a151d081b208001eb1cfe1481fc0800dc70057cc8026,
  0x8d0600086080421f0020b4805e08009a902611880380801feb000808803408013c306f540803e08013eb0037cc800c082eebb00005c801e0858f810000b080240954511000028803403f6c0002608fe7c50000148040074ed4003801a644005e165bb8031408006df003ce0847208008154cf37480e608082f1002d508012704744005204bbb8002c17a6d0005e036a44001e02d85800320802149001214804c34a21400540bb164002a080116304c8608030080071f77b800801e0801bbf00801c80380de73400540802b270065ec800608005a702ff208018088899700007080960802a9d00656c8046bf5ed8002009f128001ecc617c008e08002f9b0f46080d2080136d2ac17480c00803eef0175bc81264b86700002080035f012c14800c08000d3021454801e08109570003f880284ee02804b66c58ec00560f9fd0004608001c100b4fc80ce2c25b8003c,
  0x8ad46d0000508250080025f01b4508032078c6400a2139468009a03eff4000208001151d86708054080835d001fe88022097deb100000c801a0800925001970801801af000054c904d8003025bcc8002a03fe24019cc88c2c000808002a508002c50062bd001004242c001a080a2830017088012b1dcac00600800eed0ba5e480180912dc0046164ad8006c05e0b00078080035b236d60806602760c008a0a6a4000de08002231bfaa480020808ad1002b008018080a0b7000bb080ca081a20d0000b4806e0816c7b002c60805e08001a554b21480aa081b26b00031080060820ee7000104802208010511bd800802c0bda48008222772404bc082ccb70007bc8120b02adc005008047510004e480360802ff500142080060e4a24003c080aee5005e1c80463105f00020080060d0036b080c6d8bd1c008e08001df080049d00c55900d20872d9d00012c805c08065f30040cc8016,
  0xfce9400120807321008d4880440802f0b000b9080340667f8001408002e703e5a0801608003cb005c34809c0857b030000b4808c43d884009a0800a9f016d708114080c18d00061881ac08029d500c73080ae59d854008e0801549002568803608ea5cb000024800e08002ab033f50800c024d48000604aca400480cdcd9700000480700dca1c000801f09400581951a403c8221eb401aa038d2800427a1b24001c389e5c000c080016708002d701287d0014081b8cb0006f48016d49af00014080c3a70025e8800a273474005c0800d3f33d9dc803a03925800080980f8002a04c0ac002a0800dcd4f38108030082ecdb000110800a115e8400440e90d400580803979073b9c80360803d0d003888815c08136430001e0819808020b9000f3080d44909a80172279e1c004e080201b007ea88054080052f0118e0803008003771728c08030032ca00188,
  0x83f30b00006480160804ccd00bdf0800208014b10174a4801e0706f0000a082f02d000234809008001b104260c801a0806d2b0075e8809a08006d9012b94802c0802b55002a74805208659c90000a88006080059300837c802608018fd01c1e08010080019900c18080800e2a80004e08088910127dc8028081e751000564806e08130450020f8800401b5100012aa9f6400b408009f5102ef4824e18b4c800305a32780054042f80003c08000bfbe2a2880d04f39380044082418d0000a0857c33c028002e08badcd00003c8036084f3cd0000608024983d48002a118aac00120805e450196e0806808006d901589080547eb038002a0800101082b2c80520f819000ce0867019000214801889cf5c005808005d103c30c80720800cb51181708008057e80003a0241bc008a2c761800740802d6106a2d080880c120000f2086f92b0000c4811e0800c2f0151e0803e08002230af4248004,
  0x84aa610000c080060a9ecc00180800fd10cce648024080b435006564802a240e28005a080467f0003fc80541edb54001a0709b8006408005d5c4dd3081b00803847025dd0823c41cee804f00824db70007988006080da2300117c80140bf4dcf000004802801b63c00240811cf500030c80140800e8700382c803c02c59c0022080025705a3a880140800e1d05e78080060808c7b007e2c801c2d857400200840f2b00008c801e080007107814080180238d0000401ae9800c2080128f03cd1c803489db4c00500800ae70193f48042325028003645bfcc0006080001319ff0080461307f400ae5000b800383f06880030080009d1338f880701804980014080008b2f0bc0801e98105c0016080014b0157c88098080094d0027c88006080629f000a3c801603b670030008005ad0bc6108044084e08022608001330800151293fdd047008003ad33713c802408de14003c,
  0x8049690235a080a2411b2c00520801db3032b9880f8080050b0724a883cc0815a0d0003b0822004833000480938a0003c0877243000078802c08d430000a0807e05003eac802c07e124003408065a501c854801208003c7005ec8809807b86800220333cc001a578870001608164e70015848048080048b74e5fc801a1fa90000b4080861700557880c60802795001ad480be08007cf00acb0800ccfaf08000c26f6a0006639618c00740803d03021854801e0801de1013ab08282163c6401b6080029308002ab008c01043207679c000a080009d027a688042080074b01890c80080828e6100034c803432409c008a0800305009438801a029aac00120801d3900b020800a08193e70005c4804e080281f04047080660815e510006e4803c302db4003e0804409011e70805e05ced400360810edd0003a88014080401b0015a0805a08012b5019144801603858000800800049080044f06458100a0,
  0x8005db02121080c608118b500120c80a808c617b000054800e080612d0284a8803008001b1ab06f880460813c79001b6c803608000e3061e0083f60810c3d00296480d401e104001e406ff0009008020b101f7b08108080006b04f900803c080132700a0b8809008025cd07128880160800a9900f5f4801e0818589000300803208f34f700001c804c49c8fc002a2ac1b00096a1c934006eb7cce8000a100001f699b9480087f367c007608003e50bdaf8803c1a6220007219b06c00fc01c254004405129c004209d3a8007e092cb350000348352358398024215a4540030080166f03e5e4800a0801a3f0484e0804ab41304001c03189c003c793b9c00301a28cc00140d1ca4010608000970ff91881a007ad38001808000fb06c578800c080009503c7408042080035901237c801c08de96b00005480180d2bac000608005110081188090080298f000a688044,
  0x80c93d000bb480a6077d48000c08023450015908008080022d0a2ac08078080018503bef080161a3fc400180800dcd01155c8074cf775401d897212c03e60806e9500131080280ed6c000140802e0300a618803a4ddb34000c0a710c0008518bf4008e0801b5502bf2080260bb05400340801e710023dc8002080a4690077a880840801e4d011920800608051a7015194804802e4cc000c08005ab004c4c807e03bc900028c336600104034dc8004e08033cb00622c801e08003050127c0805a31753c002807f7940072198618008401d370008c0802b6f003ba882941cff10032a336ed400e250a2580044028df00010520950001a0eb58c0078038d4c000a62725800a805af480018375fd8005a07b12c00260800cbb634778806c7ed1c0000a0df974005419902c005a,
  0x8015cd01d8bc80780801a5101c1c480261fe2e000ae8514f400120bb3a0003008010af018200800c0339c800e408007c9007e2080ca6f7494047612d2e001c227c4c4000a08007f710b3188032107c0c003c077e1c000a6a97b800060805197002d84807e33d890010a080013d0201ac80fc2cdfdc002e09d326100001880180804dc9001128809808003ad112378800408018c70162c0801804995000448a117800160806845006c24802a0801583001db8803249139c001001e1a400082345a4001664cd2800720c80c401d60696c80102321f44004e8a72f80028026ef8002a08089f5000ef4803c0300e40060080006d02ef14805a1a458800ba5f3d840024c4467c00860800139013dc080c4080021d06b0588002,
]

theorem S0 : RSFrame.seg 52999965000000 52999965997714 0x410400000110500114000114100000414410014514504114044154155004455454114515504105104045555104511545155154545145045155555545545545155155145115155155551545545555155545105455155155555545545555145545545555145155145445515555145555545555554155145545555555155555545555555155554505055555145155544555145155555145455545155155545155545155555505155555115114545155555155555545555555155545545455455155515545555155155555545555555155151545555545141555105155455155555545555555151555545555555155555145555554155555545555555154555545555555155555105555555155555545555555155545545555555155555545545155155545505555555155555545555115155555555555555555155545555545155555555555555555555555545555555555555555555555555145555555555554555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999964991808 0x0 D0 7640 = true := by decide +kernel

theorem F : RSFrame.finOK 52999965000000 52999966000000 52999965997714 0x410400000110500114000114100000414410014514504114044154155004455454114515504105104045555104511545155154545145045155555545545545155155145115155155551545545555155545105455155155555545545555145545545555145155145445515555145555545555554155145545555555155555545555555155554505055555145155544555145155555145455545155155545155545155555505155555115114545155555155555545555555155545545455455155515545555155155555545555555155151545555545141555105155455155555545555555151555545555555155555145555554155555545555555154555545555555155555105555555155555545555555155545545555555155555545545155155545505555555155555545555115155555555555555555155545555545155555555555555555555555545555555555555555555555555145555555555554555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999965 * 1000000 ≤ n → n < 52999966 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999965000000 52999964991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999965 <= b) (hhi : b < 52999966) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999965 52999966 RSData.cov b hb hlo hhi
