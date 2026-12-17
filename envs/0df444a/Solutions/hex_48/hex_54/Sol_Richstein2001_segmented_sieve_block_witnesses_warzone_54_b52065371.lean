-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065371
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:59.966551+00:00
-- url     : https://prove2.me/submissions/711f2eaf-a4e3-4f73-a54d-bfa5f9209b9a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065371. Every even n in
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
  0x80c3e9001ab880da08002f936ac6480ea0801387158da08034048a68025e0802ccf000dd48008080fb930011ec80420800a7b00597880220801e49004e24801802553c00f202849001c601fc8c016e0819180330082c75f000258802c860ef0004e08031f7025fcc803a02bb600026036ab40084cdb61c00300818a5d00154480880e5944003608000890800101885691003e0800f430083a4803c080150b0061e48076081808b000db08038080035f6555a0805a121814000457ca5c004802547c000803a22c00100f5a9c00620800727015b60803005474000d21940ec002808065b900efc4800e0595d0005404839800540498a0011e02778c005008001c10ccc34803c080928d003ff48018554f5c002408024d900112c80821f9c50000e02410c0006100011b00f418807e0819a0b000184806c080110b00155c80769765a81618,
  0x37f600001c0520f8000e0804a0f03670c802817db6400380800905311d34800a08175330017e88014cfc83000fa080015d080051701d39500540802f0900bf4c815e98331800900801d6901ce988034080689f021390805a080378d0025448032924b18005e08ed0400300801127007bcc804408c703700008c805a5221a00012080457d0011fc80460800f17013530800e080069d4a7ac48042308ed0002a0802d3b02bcdc801c0800dc703a4ac8036144078009802202800c44c6620079421a6d8005a08008215babe4804ed1636800480800b23017f4880120801b5500232c8024028804005ecba81000180814f45000300801208028c00080811861001bac800402ac0c0032084623b00026080943e15e8006604e09c0056058e40001680c604000c08144ad002a2480d208007e1005628800c08002d70dca4080a408026b30bc3a88040080c4b700022880a8,
  0x7ab63c008a08040450006c8802e080019116bce48006083b7a700045080380800293216c408078050050002808000a30447008018ba5f1000620800fd125046c80125bd49800661534cc00ac08b974002c0809a550028ac82140d221c005a0800685099b10803208000678faa34810e19195004f6133e54001eb10be8000e0800527004ff4801c080059f006804807408029c3003f148046a4bce000cc0fb9e800240924c0000c082b6e500016880320755e4004e0802e970007b8800c0806ac1000370803464e1680014a90780004608006d301590c80fc3df2cc029c085655b00007c80120800e271c0660802a080245f00091c804202b97800280801723006858801e0a7125900000c8036080718700873080506f5750001e3169ac0006626e58000a2ed94c0006080004f056268804a0800fef0011b4856e081d9e10000a8802a08007eb0025bc8002,
  0x80175d003aa880100327a8005a08008cb00a2e480080804efb01874c80b48725ac007c08022bd00fbdc8066071988005a61f4c40006080249b004a88807a080001f080028d1baacd00520804fff004ef0801408002ab009e08805e08002cf0079bc80060800481009c6080f60800851001be481ca08f13bd00002082bc028cc8011c080094d57043080dc1ac418014608004eb04d1dc80600808eeb0002fc803c09425c000a064620001a08052e500b75c808e06cd500110080159b016010802811c220004a01a314000c168ab4002808003e5037f14800e288f5800040800a1305afc080c820aeb000880800b8d0217e080128e57d4013ece0b80007a1878dc024a080e80f00049883841d2a70002a0800185817a04802a303408001404502000ba080292300f04c805e08058a3003450807a1a00fc005a08136b10000b8801e08028ed0005cc807c080366d029a848074,
  0x80038b00b1888012081474f0027bc806008e29fd00004c801608031b10026e8800e1925140022080112d008388803895ef78000a28749c00560af8e800700828b2500082880b6088cd7900007c80100800aed2b2834808a08023f307d1d880de080095f6ae0b4831e10e60004706c0aa0000a05b26c002c0803a2b001c54803c08025810041a4802a48924800cc34eaf0000608003cb03b77c802a08276fb0001d08030774110001209b425900001c80101b1bcc00362db8e000960242f400020884865000050801c1a1ca800021230a4000408021b303f02480860800a3d005c20807008025b1048a80808a2972ac006608003df01b120805a02900400e41000043039204801402fcb4002e080122b0053a08236080144504c07c85982397e40026080062b020fa880300af828009cb3c8a0004c080010d00fbb8802c081cfa3000a10802e0805179003084800e,
  0x8131530019e0804e87f08400f608006df004188801e04d0c4000607d8b000360813b0b00033c8072275e80003216e8cc003a0803dc1009588803208040bd000d84800408000430aa46c803607dfd0000c177618001208002ef069c24801e08047b1014268805c08001a3495ca080160af824005aacb6c00048bdf5d0001a295e64002206ded80018080098f001ff8803656a9e40012080959b00034880660800c610045fc804808011830084fc804e0800029080006d2ba401001e083ef4d000114807a546b5000d8b3cea000ae05d7fc0024154b04000a0b3718002a08002dd655fbc8066041ad8010a080c301006694828c2bf82400480800029076e2482245a61ac0154083c73300009c802a080293f00c88880ba08002cf00b5a4800e080a6b50008a880a008030bf05401881940807e71003e90801e06981400169682c8002608029bf0020848042,
  0x8003b9144808801c0805f090015008020080059500cbc0801e0880cc00b2028920003c02824800060800c2f0029948038077204001608000710800347079801010a08004cd042b5480348c3ebc0012838e60004208229eb00048c801a0800d873ec678802203d47c010208001b700dfe0856c0837b0100011880580809535001098817c08ff74f00002080406161a00012080cf790022ec800c080373f0008c480020800f6b188560801e08009771302148042080114736dee0800c0801aff00b948802a08029e30005cc8054080041b0564a4800c080082701f39c80f412387c005008011c500bce480ae0800a7f006e3080062bd4a400100804adb0004ec8018080ac4f0009cc8006082f6270002588044080016108001cf0bba21007c080076d0bfe08805a080010f027da48032834d1006ba08087bb000c0480a860c374002e080356f019950804a080038b2a845c80240802807000b4480ac01abbc0050082f15500008c801e0297200040,
  0x5c2ec004891683c00241fa99400486d7ff400200a141c002a9c9260005408020c5001168800aa0590c00660df368019a08396eb0001048324050fcc022e573340003008002a5021f2080400800c731945e080c80802c23023cb0804c08a7c800840849f0300003080a8083f4c70005a0800c8db898005a3beb6c006602bfc8001801a77800560811bc3000934800a065c280014518770007c080315d00364880a2080552b000384803208000430b58b0803008000bf01c5d08048080071f4359e080d6080655f00086482a8082e0400cc01bcbc0006080a9d9001d00806a0802c59007a1c800e834e900108080047f086000804205822c007e6e6680003039e7e0002a02330c000a0822111000bb880180800d21001c08808a0802669003924801e08000830e98f8801e03a9740014080303704d0ec801c1fa8740032,
  0x80046300a9e082ae0c652400163a7e38007acc2164001208048ef00050080121f7bf4000aaf47a8001482966000360800185544ea4813880191c007c88e3e4016802990400600812dd3000ef4802608093c7000290805201995c003208017ff001af8810e0800c893d1efc809c0800bb90017fc805208004a90088b08024c86a780090080002908000a74fc5d900e608008bf001ffc838e302a60006e1ff36c003008003d705ad34801c0804a6b04542c80f2080b1410012988004080232f062640801e08004070198cc801a05a7300040909990004e16446c004e08008410024188054080860900d3508126080236b0b79b48156080116301aec88008080a7230073b8802a080687102236c80c6082dc8002a1e265c000a098b2000440801669002128806a740a0c001408147d10001ac802208009070f85c88024080014b0128708054077aa8001408001b7026e408052,
  0x22830001208014bd001cec8086080017b00c520809405953800480802bbd001458802a01bb4c0044363c1c004e6bff3000520805e2700333c802a080007106fa9880504f827800120806c65000ac4806a08000d3080012503f5a1000e1b22fc017ea96bd8005008058d3001078849268750c0238080eb9d006b4c80bc1ae94c000c02f54c003a080011501a6d0800e23705c000a0800a7b00f060803c107208001a2e5284001608064c1016c0880060bd84c006e0879a0008e0801675002544802c01b4ac009a0814cd1000e58812e61dce4001203cce8000a0802db5000a2c802a0eca900018080006b080017f0257a1001429d1b8001e01f13c00600817ed90023b4800a5c4978005402bec00054455568004801cea800f00803dcf057be88366086d59500003c806e0810d350002808012090e43700002c80361401500028,
  0x8001150800371010cf9000c08019ed002760802a3488dc003802474c002e08009f7004c80815808005b3003370801008002870536d080300805f990003308096041b7400aa01eef000d2035fa4015a08002591090088006b438340026080d489000ca0800c083eb8008203f0cc0006080061f7267f8807ac549ac0088080079f040cbc81ce0832a0b000438805c07a7a0011e2ab5bc000c080023b0c7704802c07b01c006a080002f1ea6e08104080ae9b0001b8801808052a5000d5880d637fbe400e609b7c9100001080e808001c101ad6080180803d730018f0804401a258002a3e6224003006193c001c08009d9010d4c80441be4ac000a08f011f00006080202c222002f80802a2500e010849405c18800120cfcec000401efe4000e0a13c0000408050c900328881100803853006808801805ac8800100267180068081b1450002488034,
  0x25556c0018080295d0b25448046080017b00a0208026080050b3c8f54800a080014b0df2c08006475f5c000c080443b007ddc800802e33400402b7814005c080011b010a9c80820800313063b10801e1bb58c00620800859753830802a0a5fa403ba086b0ab000038809c080047f013130814aa90c2401140804be9010b4482ac080069d3fc55c80dc06f9fc0012061fe0002a0f47ac002c0cddbc001608000e301867880a808002f508007cf0061c900500800e3508f4688004080028d02bb90801e0800277095bd4801a08028df00452080660800713030f5c802231d070003c08017270c6258800601e21c003608034ff0004e0801a08004a90c803c800a3c6978000c080032b00d8c0809c08116b9000798821224351401685f5f0c001808002f505038c801008d47350000848006081dea5000c18805a9a6284004a0809929000430800408ba9b5000018806c0a4f1000180821923000ba08054,
  0x8047ed00033c80d807f224002c0e4fdc00400806e3b00600c8006080281f0023e8801408000a7043e80806a0800acf92f9dc80260815da90000e0801e28033c015a9bc970002ca9c9d8064c080009d208c8080360800fef021924800603b71800a210c434006608020a10007c88032051f94002e0804fdb023028803c08000b50fdd40c03208002ab01237c8018157aec0006081138100262080540b5702500000880d008011ef004a28801a080222503df8480062eecb8007c4f36e0000e02d34400340804fa50271ec80620802e3f00254880102596980002026d0400122b64b000542423080024080243d0709a08018080ae05000950808e260b5c00aa09db80066c69e55800180807907001418813c1b870000b6053c1400a00268a400480801e17002034800c24b51400800313b4004623af600006080208901257c805c,
  0x36bf240006023fd8004e080283d0005fc801c080063d04d1fc802c0815b570017ec8024080975b001acc802208baccb000030801808123dd000840804801fb30002c08415c70002188090126fc800ac0801565005be0808a0815ddf000504801e080017f7b8df080c0080de7d000a5080a208025e1014124800c0804d1b026d0c804202b6b000323e498c0066198800002a10979c017a14aea8012ac0c45c00140834b310001cc804e1000025103ee080184565b0001608002e701dbec8008042634001608002dd0d6428804a0843fe7000034804004d9c405960804f85000e48805a1183c4001608066b901bd08800e080b729000b3c800a0803c6b000a088032029cb400a00801e95004b6c800e7ffb2800100c7488001a08020471481bc800408006f70749c4805c3f2a8c003078a4e400880803aa50190ec80c819b394004e0578a80084080569b0007c08082,
  0xfe5b00018080085f035580804a01f30400420804be50006e882340a8d000010080007f0413a08036b201dc0020be4f74000402130c005415375c0038080588d00455c8040512b44002c5131f4004c08034c900483c8020514e4c0148081fed100095480420813f550001b0804e05cde4003008009070c10d4811c530a7c0300b155f400340802db3001f4480120824b6b0001508084045b58011ca3dd500264d0784801082637880018080008308002931881f9002aad2064000a0804f2d0225608018032b50009208028db0025e4807808039a700c38c80e401c7cc00045e21d4000c08d1059000024803608056b100c40880840800ce56a6bc080ea37563c000607eae0000c09e7309000018801a080005908000970a2d6d00462396b800902ef3080062080032b01471c80340803e1100cdbc8030080014b04365c81f2028e4804e2,
  0x8d67ed0000488018094291f00001880060800827005d9c800802f944004208085d30042c8809008000bf080023b0444c9004c08279cb00009080380801b4114ed008040080035f511c8080740e0068010c0802a2f00c18081b6083e0bd00012c803c08001a50cd1f4805c08005f300755c80104a925c002c08918f100004c806a067a8801dc0831e003dc0801669068208800c280000385d4108014073a98004008074410004f880489f913800140809aeb000d7080d001e150000e0801229001a3c80304964d4003c080138701bb5c8004080243d060e7c80b040603c00b208000a701fbf08018258ba0002ab7aefc004a08b58950000388028390888001408005fb057ec080fc08006d319ca088018d0df0800dc085ed6b000060801e09dfa400141325b4000a02d67800425d384c00320829d8900028080943b7378003e0800db7006ff4824608061c90003b080beca3e540012,
  0x80bcff00930880700800185060f788008021c280018083ad3f000088809c0f005000280801b55085980800c0801b9d08cce8806c0802605002c1080483a0800005634bfc400225a0810004406f248003408004c7a02d2080140802cad001e5880de0809e1700069487260801421006eb0802e05948400500801337000fdc8004080052f29f19c80180800101089d5480b4081cab300042c800208000e30800517041c3100b80202200012724cd4006e100006b193820803008001a508001bb074681000408000c10519488044080fa7b000110801e082f74900047c801202a0d00034b38db8000613e3fc007a080008b064898803c08273af000370805e08009ad0077ac816208001751b59d08006042bc4005a5f3a30002608008bd45278c803c08010c9027ae483960815d1b00028081f80800053079f1080041a953800a212294c0014080018d8c0b0480520800089020ef8802a080006b080033706b70d004408002cf10e4348052,
  0x84be5300013480e4094765b00001480a805e174006a080019101299080cc08bc26d00001881400e1f880042080102b009cbc80760800f070a90f88024080008b202800804808001cd00a23080360838aad000054802c08016eb226ccc80100f2304002408006df404994804416c78400340801279072114819e0800c91567be8833c0805f330082e0801e17ec14006e08020290022b880c4080074f12e10080c0080810d00078080120c8b4400d40837b1100017c800c080220f08bcc480160804eb5000570801208027d10320f4801a16a8a800060cc49400300810da7002adc80060800c5f00ba20800c0800551021b38807008001a30c18d880127b465c00360801079019ae8812212b584017208000a30cedf0836e080128f004edc808a080007f08000b5242201004889fd10026808005930031e0810e0820f2300008480180801169224eec80300cb73c004403196c001008001fd015a148044081e36d000fbc804c08007610062dc8002,
  0x802c93009084809808381d900034c8040081b5f90015b4803c08dce4d00006c8054c7fc8c001208005cb0178688050080364f04d0088046021714002c08012df00121c80280804a4500eb2c8018080285100153c802a0803f8b04b2d0819e08004eb0189cc8186d611d8001403ddc0005455b218004208664f3000194803019f60c000c080015d021efc802e0800dd5008340813802d390032c0a1f38009a080134300519c80920800223008060804c08002c503f6d880326fb47c0072082c3dd0004c080903110e0006a71f9f400a40801eef086e1c80465f5b780024080038f288c90802c08001c905f278806a08001af07a99480e45f583c00440834e290002e481542920d400d4610c3c00a20808b2100f3a0803a02298c001237381800aa1497f403720800259006670801608000a34a100c802c429b8c0082baabd8001839013800240800557003450804a,
  0x80052714a1648066129c3801d49af670002234c67400021bdb98004c08050a1000c308020a111f0001c080028d006c4881523b4d0c05fa080264b03f500802228722c003808008ef04f44480f60803e330045a0802204e0cc001a8d1228002e080006d26d7d4801801b66c001408002a155654c801e7a6338003a085d6f500008480121a27a0000808082f90002b080060800dc70022dc80642bd37c0024080028300a6a480120800a39006b70809008018ad0081f08006036edc0066080010d467328801207c56c00180386c4006c081129900012c80a42d3404005e03ea48000c0f6db0002c312d28007c1f3f800018080121f01ed50810a0818da50000ac8174080201108992c8348080024b0fc9f4807208004a9033820826a53bcfc00e201b4f8003808d8f8005e1552740042080024b020e98802c080007f023fc08022,
  0x8004ff1a6f9c8154aadb9400080800617005c6c803a025848004208000a308000a70db48d0078088e9d9000024802649688801ea082cd401ca932a1001620808e8d00031c809c027f7402aa080004908000b5052b0100480802afb001a708008080222505c360803a02ae7c0032080493700ea38800a08007732560d4801e080035f0126d8801e2cdc9c001206e2380038080259d026d58806a3f6ccc0026081682b000268801802879800240817299001150803408027c50016f880ea0800347400d34809208002830dc690817e08013f919773c80060800c25978468800e080472f000734803ac62b68001e0800c9d1973dc801e08015290014a08072090012d00002480240803ee70004ec82240cd4425000004823408222e9000f4481ae0804bf10014e880de01a64c0036080002f0a2000809808197770009b08016a5f66c004e08231d3000168800202102c008e1cff08008a08009436106148014084b2770002b48024,
  0x80e4a9003d7c807008118a30009cc8098080061100277c8012031198000608033c1002f9c80040807f630019ec805608186e500009880de082b95100008c800c087c2c001c0808c53002bd48014081dcab00024480486f9a040006d4e0e800060c56140040080113901017c80020800067038f18805a0801ce1005b7c8046355ae8005a01f2840156080469d0003a880c6abfb9400080845fdf000134806008024f70010c4802808002a15067b4803808006c5002954817a91640801d20de87c000e423958005e084fefb00018c803254c68800104cefd80110080030100692880480800a130c6028801e0800cfb0c277480160397e0001208005fb00525c805019e4dc002a0b397b5000008842a0c1a34008409ec1c015e0803e810023b0800a080002b3009cc801a08008c3016ac8801609ecdc005a08003fb00b1a8802c080079f0060b0804c080006508000b3042c49002602701c0054,
  0x79d31c006898621c00280800d21174aa480263b2aa800120804b0d006784805e06028800062d59c400364297e000149e97980010080017f08275880480c9f780050897db800a8994558005e2798dc010407b7ac005a080064d1605e0804c0215e8002608017b9001634807e0802597002d80863c01bf5800e4080069d05e040805419ac7800700802e010128588060080005306f888c0660e3e5c005a117a980030084a1d3000258800c1f9b0000320803aa501b82c8046080144502673080487f278000540800773004548801e48825c0144080af4f0066cc8024080021d048ccc805004a564000a080d7ad007668800208017330229ac804e0803ff10009b880d2137d2c00160800335009df88014080121d000c80803a080008b08005f3025eb500960802807002e2081dc0801a93002408809a08002571a204480180576b405e208000617992008002,
  0x828b43000984800208077b3019d488012aed7d40028080088300a374805c0808ce900b66c80280800851033b9480480803dcf00057c8134093a94012a63df20000e0e8ce4000a146250000208005cb0208f480300b614c002a0800f670040588024085f6c300023080ae081067500022c8006080247d0436e8802809a7b801ac0f45a000100872400068a37950009008001610a453080c608003c708007570060f501726046e00158083173500011080b20800a3d94d6dc81160802965000fa0801610bc6c002a080181d07a820801808003d1010890800c06db780020081ca470007188064086329900003080a20561cc00ce082577d00019082080805f950010e0818895c030003c5b0358000a080005946d6348002080078d00d040800a0802d9d000d448014036f14002e0803a6d012b888050080187d000c5881862bb484042607f39000a6c581ac001808062dd004f5c80a8,
  0x11e39800024a23e40042080002b345670800a08004d5bf2c14801408009a31ebf5480181648dc0022027e40001a2f63bc00040826017000dbc801a0802e97005510800a08013d50019ec800e08006d3027c20802e080085f30b97c80260811645000d58804814f908003c0b35d000460b17a4004208000e912cd20802008000ef012e6083c008006bb266320817802b53000380893d9f000040803a1101e4003c2ef2b4001e02eb48001208006d97620b4803e1fe51800460801cf311ce44809e27e930024605129c00a851b33c003031cb2c00040a845f900000c803008001fd8026a48036080024100bfa0800e9b1c440052080353b00d7a08062080b9ef006b54801008002ab70215c828408005292ce114834c02211c003e04bca0003c0800449004558801c08069b3016e308066080a4cb0002dc805a08027370008d080a8093960004e08c76c006c,
  0x81b97f000bfc806608188ab001748827008005ad002ca8800a0877b1f0000548026080f7bb0016788034080017508001a301e6c1006803d33005dc08031910006588042080013d062cec80460800f4f171dc8801e080205f086a6c8024080392f01a004805c080156500c3ac800a0800565238b78802a2d2d9c002c08120170034ac80a02ca7d4001a028c280058087200d000138800601b63c000c02556c00140803217091dfc80280808d41001554801e645870000808b604700002080482251f000160e3a5400425719e0000e99142400960fb7f8001e08070a5000a9c806c0802f1103f91c80340828ac900066c822e126240053c0801e8f000c0880b408018b3069e6080302ef28000540837ed9000128806408028030047d08008080016102530080ca080062f1a289c8030059b14001429e4ec003a0a94100024649e7800180800a57b8a418807403409000761b98ac0096,
  0x8006790219948046080096b1ed368801289913c000608000ef080038f0399a9002c098ef770000208022083f9d9000084806c7d4f2400543d8ce4001874157c00ce0800cf10076d0805e081075d00126c803220d250001e01b844002a080223100fe6080040804c6700079880ba02574c000e08013eb01a3f88040ce2d880056080017f054c1c80fa06ac3800060b3394003610000830fb3708018080010f01e840800e0805e2d00679480de06fff8003608032b700056c8064082fcb10000848180080040f009bac822408030a300d73c82f8080006502f094805a0800223133c38800808018a70068988010080c019000558808c3c9400009008001bb052960806008060bb00d8208096144df4006a1f806000504d2d800004153e88000e0806c5f000224801e08206d1000a608028913d10001808005cf003720812208148790000bc801001a2a4009c080349100044480602053140008,
  0x80092b067628800a0e35ec003ca6a0c4000ecda6300010080030501af1080248c25d800120806fe30108e4801e1192c80098428a2800ae08be1ab0000348054089e15500004c801c32c6340026080565f000590800c1214980094080b9b7003510801a517d140096083a07b00035082806e9bb002700803ae50007b081f80801cb5000c0080b00817e31000d60809a0802e9d00126c8024249534000208296a7000460807c083639d0000488128056338003008010af0cfae88018080a897000238801c9475500008080018d081d008066080064d002b34803c04dbac000a080090506ce58800e0265b4000ad272a8000e0aa9d400060801867000a3080128a071c00d00554c4007818720c003e0800aab0021e08264080340f0045c880040800e6b0ca590803808003f509532080c6b95c3402102ecdcc052c08005570617dc80540aa5740020,
  0x801a0308cd7480105df2dc0048081e575000084803e08047b1001508800608006ad110fbc8034030c54001a08414a9000040801608000bf1209e4807a644960001c080546b0009d880300803e11008b6880a20821df300120c81e208049b502f5008012080050300472c803c495494001e08004e10079b8800c182b9000420248fc01f80930dc04380805945005fa4804c08015b5125d848002080062f01ba308076080062b01e414800208000fb01c2a08012080478900839c8016080032986385080320252c400be08002bd089670803c9c5298000c08053410283e0801e080146b25d03480067777c8004ac65ac400347dc0c400781131b400ec2f70c401902b20b400480865440038080657d0006ec80780800be100256480e808000d3080024101188d03020800ddb04781082d4080351d000c1880180808803000e28802a0806ef9005ba4807a0d60f0003a080679100792c800e325f400054,
  0x80002b067e1c8052529d400032b63a94007e0f18a0002e08018fd14ee3c801a080004f08004b1048df1001e52d92400820801db70011d0808a0f8b8c000608bc5f10000308038080006d3011008004080387101a208808008019a922994880660804115002a7c80d608140dd00018080660802b6f003ffc804a081a69f000520805e08006f7027d8c80fe0801183006c0880c408001cf0179a082f009740001a408df68003a026004002a080006108002f9041371003c080010d1304e8802a2b43f400aa07f0f000ee0f16bc00864c7ac8004c08001a508002e704e39102308879300012081da4d00011c80063fc7c0000a092f7fd0000248014080132d00ded48078034cf40006925b0800160800d210513e48020083d4630000ac800a0800db7009228803c08136db00105080381028e000362322ac0072a3d9b000fa080169f01e5f4841ad8193800de080e045001734802008013ed00100c800c,
  0x8018b324d474800c418e34007630b640000c04a8c8001208066410029c48006025c08002a08104ed00279c803e08004bd094438812c0800199080033504abd1004c346a28002a080066500b70c806e06402800180801bef00d118805e0cba24000c03071403fc0800cb901811483b40800c770eb854803601b168008c76b9e0006c0301d8001c10e57000680840319000040801611e62c0054082824005c080016714c77480120806d7f00529080f60ad0e400100759cc001409a4d400160800679051750801e06cbdc000203cd900010166a7000622fd7cc000620f2000006599cb4005a08f840000a0800f0d2b5bc48008080428501074480d238e0a8009a080fceb0002f481fa08008efc15d30839a080033d00468c8014111c64000c08018e500153482b0037e9c000e0801b7f003620800a027bac0074,
  0x81497d001e84801e08008410182588008023c3800246188300006081f26d0011b4800408006550075cc800e03bc6000300800e1d18c2c080405d7ec0000613338c00440800f17003b5c804601cce0007e080fe5f00035482d02cb8540342081d8bb00090080240429a803740800f4d057f7080061b7e04005407417c000421c4bc004e080004308003f506a3390008597878002e095149900000c805404413c0020d7cb8400aed79de8001218cd7c000c0a808c002803b25c00120447180024d6d6d0003201d2fc00180800d1f00610480520648a80006896dcc005c8c04ac022e554f3802e24e9e8c03180cd85c007c080048100dfec812002a3cc00440800c2502312c801c08002cf199fbc800c29f964000855636c002e0805975001458801a08002d70800305013575001608008ad0038588032,
  0xa3860007408010e704af08800408467950000908012080005907f0bc804849650c015c047784000c29a2640030080092b6bfdb4802608005152816008004081d6db0004c8802408011150a8db08024081435d0003a8802408000c511b0208066082d4bb00027c816a8be680039c1be488035ea739c400720800ce507dd18800e080063d12ef8480225bc998000609c3c8700000c8024080015101e9b48026080b7ef000268803a0802dc50005dc80a20809f05002730800234ab6400069a98e00078089cfa10000508036175cfc00221cd4c000020800f6b0880548022057e2800260803215009bfc80703fecf4006808af67f00002c800408003f5955e54803c0800f6708aa8c80e4851fc4057851343400cc36a2bc025608026c901848080840e6d78007e05706c00260803ba7006cb0802808000490800067113221001a5cddf4003608b3b0d000040802a0801feb06ac848004,
  0x800c410027c880dc080109d2c88c0834a154dfc01443b861c006c11b4b402c4122f140022080382100990080060800d01582ce4800eb21048001e1d294c00040800d3f0f3024801e082c83d0005b8804a08192b3000c2c800c08001cf392b24800a08004693a91b88012242424000c08012df059e1480600800d5515fdec807a5189080076080013708001eb0c1d05015247a89800dc080c81d0086a08090080009d7a49c08050080a07900076080700800b8902dfc0801206009c007a08032f9000dd8806408006d30980a08054080009728c2a880721f4d2401b04ad1bc01282db23400ae1e1a480210029a380088082eff100010880f208c8fc006c042cdc007e081374d00026081980802813000a1080b40659a8002a3380440046040ba8001e08025f900dadc8012080010f08001af1a1c49004808009770034c880120801d4100123c802008013f900efa48022081bc350010508018,
  0x80003d2abde0803c57f14800180824425001228805a4ccccc009a080092b0063f0804a08018eb02149c80b20801ba702c53883b60800b11013aec8142041dd800c0080007f025db8801a0800c0782e074801e08008f53fccf8800c031a2000480828f63000070817a08001070146ec80840af904000a25d94000120803feb02a7bc8030720bdc0030080263f108dec802a080015120d258800c08bb49b000030803208003b90593cc807e098bbb500001080a21e0a3c012608005a707bc8084cc08000533b785880620804b0700094c802801d9ac00200fc574002461fa7400100c1ecc00380d95bc001c08029470009b4801e157c08021e08016b50c5a1c801608000e50800407018ae10032081c67f0006d480e2036198001a0cd594002e472db80036030024001a08024f50040d8801212ba7c00d2019ac0002e081181b00057c80b00803805003ee4807694d3b80050,
  0x4b41000c00800e6b05d0d0808a08012af43f2c4823e0864a1b000120801a087884005e08021fb01623080423136d400780800ffd00783c802caa816c011e092ec80294080009d0ab9008194b73da8003073d918007813de88002808031d5017ec880c8080038b0077f880342fc9400026083ff5f00005c80300802195007bac801e080224f000cf8801c08000f1512be0800c09ca6800360800a75012c6c806208006f740c708800a0802c09002f4c801a08001f7080051b0084b10088b602800068732b5001da0bc9dd9000004826208dc78004808071950024a88006490e6c00c608024cd0042f0802c04da280064090630014c0810ca300305880d2082922b000214804c0803bad05337c806208370c70004a88028c688f800840ad700010e080524b021bc481560808fef0073f88008081e007000118808e0ab82d700000c8066080038f009540804a933c6400160331800050,
  0x804e67013fec815e08001a300f0a0813008004e100a0808320080300d0122c0831034b960006e0cb40400340a8d2c001824cc6c00549e0ed4005608082bd007538803a2aa89c000c144a4400146988e4006c0800ef943271c807097f59c000651bee0000208000479a30ac80100809b6f0019a4802c1c919c002a0808a5f012cb080241f182800de0d90f40016080003b076320801e5cdc0c0018261b94007a085dde100028081d4088688020e0806db7016e9c800e235c600064080030170210880140804333001a50802a0659140028080023905768480480802b3f0880bc82960c86b0023e080affd000624802c0809af30067648012034328004038437800140809133011bd080dc051af8003008b3aeb000018804e0800e8700297c801e080031d3bc7c08030087d3dd000060802a082ffe700012c8014042fa40028373df40032,
  0x80082906faec827e08015c107b638838215f63c0146071248004008074e70005e8800e2107ac005a0801aad13b23880280801a7d00e778800c08008150043b0803c08010850078a8805058bd480100080029307e97880d2080003d677c948036096e39d000018801a1100440004080e68f00498c80320803b2300a1a8802ebc082c0032080beb50002f880406d21c8004208010210051cc80020801c2d01b4c0805208012bf1b0d5c800837c294005a0802983081068803c08004eb005360805a2c0da4002423263c042401c55402fc08004c7009154801608001c939d90880082e9ee8003008004550518388022149db4001e0a0ff8013408b2cab000020807608004eb00d8548050080f193001324800a08000c10a1400806208000a304db04805a0b21caf000008800c085248700023080180dc1c0001c042468005c21e5f0000a08214c005601f8b000b2080f0e9000d148048,
  0xa4c90001297f39400400819489000d8c80f813b1f40082b46b58021cb3cb80023008008db1b63e08064080e7dd00016880360bf19c05d81e9fec000c080a0db004cac8012080013702e4008022081f6f900015c80120494b800020737cc00360ea1a800700804b65031d58800e0818f050000c4801e08000e9080026b019071000408000bf080013923c569000c526110002c08080150009f8801c08026ef0035408026396d540034080006d0abbdc80fc08058f10052a480620adf3000c60800f3100b0a4805243fb60018685b3240056080149f22d518817e080028104aed481340807ced00908c82820264800028080760f005cd080020800593023d04808208000d3080024b0a6bd9000601a8140042081bc3700022880262e7c740052037008009c08009fd037410807a1c0dfc0010263c4c007209641c5000018804e080acd9000a8c81580c22b9300000480ae042fb0005e,
  0x8060d90258fc80489d0cec0050218a040036035d38003c0800b8d02d7c0809409d73fd000018800208000df2620f480e408031c3026f24826a024248012a0815eb70008c480480800b939f13d4809008907e70001148032061130001c204ee8003e29e54c0012080481d01e5088030080335b039aa880220800eb7009ffc80080804be300052c804e6409d8000c080154315ca308042035bcc00c408000f15061b4816208006a10081008282c5b0d4011a24da28001408000e901486080be080005903e93480140804409000a54809c083553700029c81d201a3a0004401d0680030082cf930006b8803c072740003c41a118001e08445a90000dc80580800d0358065c800e01cdc000420813099001e1c80ea5b81e800fa03903c0024430854001808174ef002afc800c084487f00014480443fb774002a080009d080064902e2f90054442ba0000a08085a500aa7c803e,
  0x800295941e08801807a718007401df9000105b533000540800acf01bdf88002080013902fbfc80520ac2c000140664480016080244305fed4800805e48c003001d704002a06c5d8004e0800757004eac804eb13a1000361b1844003c281d440094a8fc3c00120836019000540800c080016f0f38b880364fdbec00300837fdf0000cc807e0839d4f000060801a0806d3f001bac810208041210004588106083128f00006c81ca080c313008f78801c2163300072356e8c018c08007e1008304839602bd5800240506a00038044ed0000c08018f5001058800a08020ab000e1c801a0b37b0002a080261505dbec8012326d68009a08c9db700006c805008b890900003480166a1a78033e2eabc400040801a890010bc802c080cf7d001f3c80460800c11036ed08056080115f41aafc80640a22dc004a0246c8004608221e300009c8024,
  0x55818002c049cd0003064aff002b2be04ec044a0801d7b001958802e080589700adc4802408010851131cc80120b3df0002a080263b0114cc80360804d29003990800806c6e0003a08019ed1ddc9c802a0801ca3002fb8802a0bc8d4001e7adc180012080668b000cb48030b1a38c0050116da4005e080006104a688804208003770093e4800816c3840022026eb0004e52ec84001808016250037a4800803bef400820804f49001110809c0802921005418802c08038cf01ea60803a06ee74004e0815b89002b50802c080031d1b432880fc1707400126061c340016080049345d2d8801e7536540020080079d00a534801c0bc4e4006e080220f00129886040800af30020d0808c42c63800b8080025f009a08800e08028d508732c80100800f7f013b0c8026080016f5e9b208046080438d01c91480300800209011b5c80a208000e908005d1029191003e56c55400d6,
  0x80089b08f67c801808001af18fb4c805a75cd680008080277306984885d003c358005e0800175019efc806008044c900267c80420800c5f0301c8800e63d244003603245000c4324048000e08b4e7d000094801c0f2cc400020800065061cf0800a0800cb9002c1c80200804d590006748006080166d00f550801804d2c00018080cae500047080400803dbb016d1080602043f00048080509f0003c0803640bbdc0038d97434002208714a1000060801874b6b0016201acf401040805d1900077c85a008059db0022948016059ce80032080026500ce5c80283dcc2c007208006fb1edda080a208c335500003c80360a53f00006080050b0bd54c8012080f961002dc0800697c29c00120ef070002a0dfd1c000e080008321c520803c03a85800040803e65000660802009d720000408013d9000d68800608005cb1e6fe4804a08040b7019478801e425b9c000a,
  0xad9d8000a08002dd793a6480268c76280010088a3c50000d8800208014e31d115480540809f91002fcc80dc01dc94018c080017b3346a4802c08343a90005e4804e089d81100006880820fa56c001403a6f400dc63f2ac007408044230011ec80600800dd5019864830c0802e190092e4806008c38d10000148310080222b0b6ebc8068ce670400180800b7b001da48070080092f018ffc8026080486b0201f88016024894001a059fd8000408143c90000c0801208140fb00015c805a08245e1000f48809c0805e3900ef70806802bbe0000a0728dc001a3f16b801fe329f5c0138332804001c096c0c00200800ae700418c80dc0f3bc4000e8037e000640800d2b018be880261c9484002e08037610004508048081d8cf0014a08044081568b00099880280931f8003c3cc810003802db2002da367584001208030cb00b8f880567e118c0028,
  0x80263502653480540fcf7c001c0806a8d002bec801a02b328008e04a66400620804193009928814a078e8400220800dd5083ee0802689f0bc02e208009fd0078d080d2080ea3500094480400203ac003008016f700099c80780814a2900012c804a0815a5b0008d8800408001fd13c500802008026cb008d408034083e249000498815c1694a0001239e73c01b208176cb0017088010be7ce80032523904004615b1180002a80674003c9b36ec007008027e302369480c60800239050820813808001f71df850835008026c90a34308136106c7400b6cab7d8000603c664001002ed1c00181f851c000e6229c00078080038b01493080520801d4b0065c480323ef60800120929fc00a608091510014b880380c76a8005455e64000cc1072e8007e70d6d4000608003df0f2ea0808a0802e1f00073c802e080035b020bb08074,
  0x92973f00000c80320805da900923080160800d0101a274803808078d30001f480220800f290013508038080028d03ac00800c080554f00b43880460871c450000cc821808010a5016b748126d60ea0017208240d7001104838a0800aab00265881c4cf45e0000cd1343800c40800815053640800e08018fd003604801c814674001e4a4cf000540823623000648802408000111da240c002080bacb001cb4801c080075500a88480080801c81002114801802b30c00a20809c2f00f88080040804ecd00d2d8800204d1ac0018084892f0003dc81cc080624b00059484e008007730031bc8002808a38003608051c1002d5c803403933c004425540c002a080009508002092284190004080028d0072308090080808d0145b08006ab6d5c001401e70400820930e0d000018801a0800065052c4c800a10000497d39d080a808070f9000fc0801ad8802c017a2026b80100080e0d5005688817c08006830b8b20811824c9900002,
  0xceb080018080002b0800265446bf9001e2d345c001a08006bb0042b880ca08004fd025aac838602e7a800d8162d5800340976e0003008000a708001c9090241005a08005bf4cd7548090080edc50015848054037aac010478511c00881348bc002408155b9000834802a1306b000960800a633f4eb4801e18ee68009e0803c6b05b694800a0801091001158803c0802fed0079e0801e02aa44002608354a7000188800694a6d400301bd1240028081073f004a94805a09ae7e1000018800c080017508002390c1831000e080153706932c801808029e300474480240800b2304bc74825808000c50800151017ec502a40801933002694831aa1aaf000040800b6502218880245a2c40001e08009a306021c8002556b80004008008830cc3008024083388005a0800fbb02b8cc802c0832c6500055c807cb2deec00b6090170d000028804606714c0002057ec8000a7f97f4005a0866c230001b0801e,
  0x811c9b000160801608026ef02cf4c807808171e500099c813a08365890001f087ae50094c001808008a5004e6c800e0800593027638801e2280140066080265902b520801c079f3800ae0821ab700018c801e080410b010530800604953c004a3b3810000639d4d40034083faa500003c800801a49400421e90c8000a022c7400300806bbd004ecc802608005d143cee880340800049058a408026080a231000f8c80220800a6f002f70803c0bc6b8004a2c11ac0028081c6750013bc80360800e6b002b688116080055d008a5c807c055d04008a04f5f00002080026b024fc48448080bee7003f84811a0e2e1800ecd1c8f002340c6c08006c080021d5c9090803c08041ab008318803608011690237ec8088bfd4d4005a25e4c800360ecfc4004408025bd000b5c80c60a3e08000c61d710000a080fdc0014c0a21400a61393f80048,
  0x5ba5c00044a0064003c08034ff000c24803c080d483000804803e08010e707a378804608bf4fd00003c8030089f011000024801a124ac80022080041b3a0e0c800628942800aa08c88c900001c824a068b50015e3eb78c001e08026830500c880220800ddb001b848062081bf790000d0802a01e754005e125e20001808001c10d44f080d80800679009b40800e087737d0000348006d2f658001e06158c001008000971dad14805a635aa800cc080011b0b3e50805a01a88c00f2019988007625149c009c0800f1700216c836e080139d002728806002f8b800fc56afe002ce08478d90000cc803220a32000341000011758e3880449a17700088080042501eae0803c080023b0b9a4880180fe6b8005a0804d810014948014081132700074c80ae0b38c00060080071fb59e80800c1b177800720814fef00020c800408017f51e58ec801808001bb080023302fb2d0056,
  0xd1586000cc329f28009c0e2c50001451a85800100800d870326b88062072ae4002e080d1b100178880260802e07002e6480120803161001a688034108030000808000c5050f00800c0bf69800840824dcf0005e0808808016d30447f08012081f65b00036c803208011fb0a169880407f7ec800ba080099b003d4480741d1bd40448084969300003c823a080052f065ec880507ccdd80094080049d49b12080025f5ec4006c173264001e264da800180800029080004335ca89002808000a3103f0880140800977007de080781e4b10000ca5ff58002e080004f0d2ec480d4971d3400d0080f8ef0001a480c0064a7c00140801f7b0144a4800a08032b301ef488006100000dcf444c80721347480030080014b034e18802c0800241008810802208087bb00446480200800ec30049fc80340808f3f0016d48014083ae190000a4805a0817d0d000178844ed3559401a012e6d40018,
  0xd5a24006a0810c1f00094880140800c7300353080884339e000b408042970036188180082de450004c880329f6df4003c2cb97c00480806cc70018ec802a5112f8000a09ea2400d8080042700c54c814008020ab0f75dc806004a264024c0800083080013d3b816d01d204ce48014a107a5400200800be100161c80be080085f00dae8802c08136430001108028080008bc0840080140405c8001c0800f670209a08032086789b0001948016080060d3749d082f60d789c001c080107b0602ac8032080a0b50067e8800a5b8f2400120800eb720b9b080207bb6f00094398778003608000c7080015b0399fd013e080178d01e00080322532bc008a3449980028080236b01f4e880d4080549102f03082be01a41c01c0420dec0020530c84002a080e7d7000100803a100001162ebe48014080183b000cac802ad49170001e43a504000a16f5c00068080448f00e2d08268,
  0x3f4a400b057d4ec016c0800cf101a9f4808608004c70226e8802e08265d5000534801a0805387000c088058080083f37a8c88002080990d003fd480a86abd9405ca080bdb3001cc08028080041b527b50803c744528003208032d1001acc802208003590085b080381884e0005808009231b5e508048991920007808001bb08001cd01f1d1006808086c5012e2080041785d800241c7df00008170300003a0802e5b007fbc80080803c4304384c8088080051504395c809208002a5005ed880360800a6f00be6c825c69f0fc01b2435f4001180800151022c50801a080009d03aba4803405418c001e065b0800620801d41001f3c80520800a1f5a2490804a082f65d0005cc80282979b4002c2ce22c001810625c00703bc3f400ce0807cdb00b6088262037794001e08000ad018a38802c05851000400c7890009c02ee1802360f89e400a00b412c0020,
  0x8000fb01d364802408044bd04842c805a08021e9008ef8813e02f7fc0312080004703f9d88044080b7d3000ec0810070b3c000b408018b900ab4883360650f40062080040f0627988048964a3800041f9a1000120801a89001b5480260226a0003c0800a493ebc78805e09517b7000024801a057058001e02a094004e0800359515d20801e0cc04cf00000480060808e79002d8880763e3bd400300b20d400020800a810177f880463ffe040128080010100fe0c801608000c736a74081b245b4a40256080031380535080321648fc00340805b7902ca54802c08077f300f4b480400801d7d0e60c4808008030fb01552c80486600f401720800f5b02ef3880440803ff1001270802831ca4000541407d8036210ba94001c08004070079bc80660800137080014b00e971004e089d5f10000cc8048080026901f7ac808408286d50000cc8020083385f00068c80c6099184300001080480810ccd000c40800a,
  0x1e5b80014052060002e1c43c40042080002f1287c0805a08001c1080050b00d32d009603a3e00012788c1c00689781c4001005ce740006b891400038060e5000a80801ebb001d80803408e1e8008a0808285010bfc801a6abbb0002208039dd00428480c002dc6c000208091d9000188806020ac08004008082b1009a988030080008b080015b057af900a82577d8002a082594900021c805410140c001e0800955296520801a0800655025d8c808e0800593210090858262085c004e080121f007ad0824e08004270553fc804e0841d850002d8800c080100f261ce0803008008231369c080a60801871009bf4806c033e1c004e081bb09000780805a080059f003804807808910c0008040cc4000c080008319c79c801e08000a708001c11a9669000a08002ef09432c806210e760007e3af1a40004080039704f2e4802c0800e090149d480467aec68001208003130210848018,
  0xabdb00210080d5370001b080a415d418003408010fd11c8e0800e0802653001114800a0e5050000e08002410522dc803008002934b26d4801e05a3980054070010018c080009701ec58801279ae1c002a08000674f1780809a0804b3b0002f480120803dab05dac880240800cb30083a08048039d5000f2080477d000afc809c096f2c006008021af01ea9c82bc036b4c028a05b178001008010390034f8801210f0ec009c0800cb91128fc8006080374500096080261ef72400520800e59002fd0801e100004306d7f4800c151adc02b808096e500d1ac800e657eb0001c08002a11e70f8800c51d14000140bb5e8000608010b1065d8c801e080022d019850802e08001eb07da24801a01cfc00058080becf00603080c20392cc002a0804577001ac8831205c29c04860802eeb05b8f880220383040012081d5670005a080260801471000c7480285f86a4001e,
  0x80074b01173483480b407402bc080080f0202bc800c18c7a40038080321502f56c80220821233001020804eda123400060809e3300d06880ba3253bc0030bd2934000208010030171e0800608e06c002203333002848c03c800340801a3f14e560800c0a32180006029634002c080035f0139c48076130b78001e08009f730e4cc8054263424001a080060715f0e08040172b600030967a40000809065000ea08000c101e584803c0c958c0024080dc7500010480ae0801d7b1580c0830c286cd8011e080052f607df4805a0809557000ac8801e080dfb7000b7c8014a4ddb400220cf0f0000e075e84001e08001fd02f2e880c404b3900030080a5770032d0816808cd00010e0e505c025a080b46b000590806c1bcaa800706f3108000e0803bd100629c80520800be1002aa8806268924c007202c69000d0,
  0x800e7d004aac803808003fb0045ec8066080036d1a4ac0802e0807d0900c36c800e03a708003cc0973000ee467d3c006802366c028008059b1001d648012080356f0090008008082ac6b000230800a4115f40002025388000608025f90775b4809a180000d74b4588008080107b001108800c081b2270001f08070080013704431082de0800d55012b8c8414b4bca4002a02b078001c169320001e080890900132c805a080007f080009705e591001a74e36c00042db334001208060bb00177080267d329400160b3da800020d211c000a080003d08000a761aac1001408023bf000e6880162fb344007207de08002a08030e500155480203f0f9400d216763000b2080004317316c82ba08000473d5ad880060834bd70001e4809a08010a30e8de8800618267c0014454fb4000408001fd0924248036029070000208015d700d7e48004080a039006f6c802a0800191012b10803e,
  0x80359b00326080fa08018b3002d9c802a080993d004b78802608019ed101704801008043a900ac14809c0800377006414813a080006703c800806a0801b7f08325c81345c5ec4004608000531c39f8801e01e18c002a080477101de988020082aa270005488580080019912e7d8806619faf400320800d3f001588800c0800d850f45e08058299850004225e63c005672214000100801271424aa08012080ad8100057c812e080062f13826080900806ac9000b8080100abae0000c0808f80038d1c408007011df780008020528007208022850736dc804e02979800160801a0302bbe48044080107900e204809a08000e908004fd01de81405401fc3800744d9dd000ee0800119080019101d55d00440805fbd00664480f40838e9d00014483b6081f9ed0004b88010af5f78006c0866e5f0000c080727aea640008087dfc00040801cf9000c54804408005d100866c80a60403500060080118d147330805a,
  0x7bee140062080044f005780801c0800fa108470880060d110c000e08000c717cc20801608016e5132b1c8134080857b0029e480040801c45000e64805609d9fff00000880349f4a70019208004b103a8e480b0c35944026e32d390005c113038000a2bb4a40026088609b0000288036114c2c006a080013d03ff4880860800095090d0c80be02b830004e0807a6500993c809808468530000d4801008113b7002274812608008f90a3f0880f89b3e88003008004eb006928803c347e7000d22ee44c02ec08099bf00c2048278359e040012081b473000560800c080017b347128805ea9650c00140805a670005fc801805ef5400dc082f10d000144801e08000131603808068080f637002630803a0800db7001c5c803208007c304a948810c08007cd1a4cc0803216ac8400100b5c8c003c080c34f00017480561aa428001608001fd00f96c800808965c010e08123710001408030,
  0x4afdc001a08006fd03e0788046085672b000054806ece2b5000480800047080016f41140100dc0800239103b7880a80813fdb00040880140804d51020bd080663ac3ac008a514670000c0805efd00156880360337b400100803b9b017304819208025cf062718834a08003d1003c44800a0800f430541808092c33ee4001c0802e3f003b94803608385070000a880020806b2d00272c80420804423000d70801608079070074348050083190f00012480120801e0b141f4080cc08001d3008df8812c2195b0008a760fcc00c62e0bd0004e174784002804e1a4003e08004cf00c8c8807c0da4f000600800bb901c4d0800e01e38c001c0804eb300039c801e080183b080d00806008002a533f2408018080041b05b2f080243eda3801220801e2f0024348004081d74700014480f6080022300b79082d20801459084184809602b0c002a02a0680024627551c0022090d8cf000030802c1ebe48000a,
  0x145c94009058d03c0036095c3000183f512000347e0d98001808016f70126488018161e680044080116f12b510801e0221140066238aa80058b84778003208009430688e4802808011a1001734803608002a5008988805611984c000c080422300196c8030080dd3500035c801e242368004607308c0050433424005a033d88000c2e46200016080026b034e6c8074505b2c00281a93ac03c23cc48804720356c40054080281f02f30480563c6f40001c08132cb0004f8802c27355000061b514c00100c39e4000e080015102e468804867c61800760813b490000e48006c157e00012081cbc500075c802a08039bf06274880180800f0709f288806608002ef00f56480ea14d828004a08008dd06ba4c800a01e2700068383a20007008114c5003b40800e080eacb0001b4801e0807a1b0020d8805e,
  0x8241510000bc81ce0800101157340801208053b901e79c8040080fdeb0011c4801eac16a0001a085a0c100005c803c84278c005408011ef32483c801c080031d02d6cc80663ed3d8003008000c708000f10138a900142ed6000028080009d1088d0800c070e48006e08043eb01709c8142042f780102080f5b100026480b009844400b8080010f08001370ca94504bc51734400140b92b4003c33f09400120b0005f000008802408017c90025a08070080003b162600802a2559e40044c385ac0148983de400c0080007108000837dd5ad009808017f30052dc800c08139910003c4801c080049d00de848138d8e1b4001e400b48001a05245400040847a3700009c815c737574000c0807be900039c801403ce8400126ba4300042122324000443125c00560800959020d8880d25477e400906db754008201f65005f602fd44006a080017b0c3cf0801a,
  0x19ed80186038cac014407d19c00181b0ec4001a0800a3d027d00800608020e3000a3c80163e50c800060c087c0014283594002408044ad00928c80be080019902c0d0802c081ecaf000128806001e2c8006c0818ded001e2081b408042cb00c76881580800ad9328ee880820811fd10014348120056c340018607d9403de033fd8014608021c105ca94800ac86a180002082d15d00014c800c08041ab05434c801c08023630431dc80141f666c0042848038002408096c100049080300802309021b908046027594003c0911c4002672ec00002226865c00860d71b00006415d8c00b2080026b141e40806c0805f330004388134080bfad000200840208099c7001474800401de74005406a0ec00321513180016087783900002480d20358080116080df3d000944803a08011690018d8804e05cebc006e03d70000d2,
  0x8221b1000180808435e2780006080075700ed6c810808155830001448032080041b0185a88144084be270001308070080001108001670e23b1037425946801140800a2136da80c01c049ab8001e08002f5009a148032c62c680004111f600008c5d550002a2b21e400a808056150044fc808e2b77900030080013708002ef03a4d100120813d570004d480180820b9f000684810a08036f70170688010087fbcd0000a8808a0b8d34000c0802da1026ea4803808035d50011448022080017508004bd014d19002c9a58b00072cdd24c0082096954d00001880744f3d20002e163404001e080026b0fc85880ae019b9c00680803b03003e548064051c2400420800257b265f0807807a9a0004a081535500028483f408000bf08001f704350d01645935e400f00326540070081dae9000084806601d6d00060080011b641a90802c1e473800040239d0001a08bf9400960802629011950804c,
  0xb7f6c00660333f0000e08008591033848432080026900e99080340dd538006c08068870123f0822217ef5c02840801d69000af4802e337c08001a21f4cc0004313df40060081231f001e6c8026103120000c1844d8002480ae80002808018b9023910804e080083303399c8020080df870020448018039e9c001208000df080015d041301000c09861800046832e000549c0df800422afec400e608007d304c118800a395c94001807299c004e75da280158080125f129d88822008011810020b880501e2a3800040807a2300147080840802e0300bc88802609a234042c0800cfb07ab34800c1a0eac003a0800061080006d1b703900780802bf9001ba88048080080500ed78801a09115c002208009ad00bac080420804fb700bc7c800208000e908001a30ff0c9003008017951d79f8800408039a7013f50807808058d5005e208024606678000202bda400ca,
  0x35503400d005771400020800445391d1880940800347028710842619071c01b0080082704dba4821c080010d08002ef0131f502580800f0b3131dc8020080226700dccc801808095090006bc800c1bcd9400300802e1f0026448036349c18000c5d3b90001e0d9264004608005a703e95880080f2488008e080016f104d6c80120abd9800480808f2d002f28805a080059300afd4803608008db062028804a05914400300800ac109d51c807c097bb400ec067a5c043036ad640050080132d0081ac800608150350003c8802858891800500800c0b055678804c27a350002c0245a8002e0804e35004ddc803208001af04a4c8807c081ee11000e40802c0800d21012928807e04f10c001e05d8b0002e0800bcb076bfc8006085a70900025880e41fbf00003808024f7001ff0807208075d1005d7480340802e970086c480202e726c003cb978fc0076d1286000a2,
  0x801b6b0eeb608014080e8190011088018080325d097aa8803cae84500076ad7cfc000808006f75f66bc8004080013708003ad01d8ed00260802683000980800603f11c004008304c00840a867dd00000c805a56686800b0605248004008011c3012258801207a91c007e08e8b3d00001880200804cf301cc78800c080092b02a1a080300800737050c80806c8d85280004080b58d000360800c080019902ce688008287638008e080020b080023300b93500c60279f0000c08110f5000108801a0806f110002e4812a01d73001b20c6b6c045c03bfe4016202bab00028d8f00000122842a400020800a3130e3988070095e38006c080006b11ef20800612faa4000e080044300d61880d00800565371b0880145f1ef000180825dc900040080182c1950004608260cb000bc4801e08002e7080060700e1d9009619cd7c000c080060d0047048032046fa00004091ed2d00004880ce,
  0x8002cf012b3480245b4d840012052980003808037f70006b0804208001cd1d007480520801ead00100880262ceb7400460d593000143a95080064080008b06d1a080660aa479900000c802a11f100001e189dbc03d20800a990f19e0841a0803991000f9c802a091b78006008001e700f7088050080899b00e3f880a208016cf026efc808a080d321001720801c13ba98000c080562f0002d080021513c40060080262700b09c80160800d79010fe080ea0a758c0074080030102ed9c80181dea9c000a0802a5f0760e08080080035509dd608006081224d000e5c80481651fc00480812af9002744803c080187f17fefc800665a1f00024567058005e080095f003f54812c0229ec004a023200002a0803491000ddc8040080008907b12c8048080329901d0c48036024f3000bccf1a7807ae08713ab0000e480502a8e6400280800c07004d048042080038b0410588024,
  0xd76d400340801faf09ea0c800209f9d99000008802408043a500704080107186e0093c080bf7b000fd8811408000b510ed808024080021db67498800208001c117e55c80100800dcd011964800c793d94004a0800b3f1b90288012080555b000dcc8006080210d007b888004076bf00008080009d106c60803408035410148f8805602ec240052155ce80020080274d001768808a0781040054782e9400120806c290083a8804608009850017c48026031c900028099de000a220ffac00020801105007d98806c0800199008e00806676450400880b9dfc05ea080b9ef00061080300801d3f0071f0803c0803e5705c99880463d6cbc004408011c303eabc80840800fd31224f4809c01f13c0016c8a16800127510ec005a0800e590b26e080480876e0b0000f08012130f5c003208001f700e01880540fa8e0003001bd0000346afd2800de08008a52eb45c8078,
  0x801835053284803001e8ec004c06bf4c00424bad8800240538e000146fe39800460800fa1002ea4805a02cad8016a0812ca30001ac86aec793d80028080d06f0020e88282080052901c47c8006034ff80020036d2800060800bb900248c8028080023b1a9454800c03e2ec000e0805b6700f268801c080a3010052e080080801d5d01dfb0803c0800761007238800a1fca3400840800af32304fc8006080021d0965108018080002b08001df1356c100ec080013992fbe88016080055118aefc8008039ebc000634b2e0003c457c78001e081c62d000584811212bd48020c0882b000de05b8f401fc046fa402e208003cb3c34f88152963e24002408c54c003c08014b10026cc80f008137f5000a84800621eff800342e788000120890b3500003c800c482ff400120804c0f0010e080369469a400500800aed58cdb48060099a840030,
  0x80e17100128480482984f400300c015c00ae0873099000060804a33a124044e0801d21004bf081fe0801ebb005e74803e419758003008045130014788012206644002808056ff00540c800608008411987f8803c080001708001fd47d96100560802507013a9c801202e0f00022334ecc005a0810ec50007988006080074546824c8032080472f0027e8800c03c730003608198d300052480427a7a60000432da0800503bf2a8007e56839400ac0844df700005480ce050cc801b4080051108f2208144688fc8000e0396a405b208497c50002f88066081a17d0005fc8006080446f000b00802e0800b6500306c80c8054dc4003c0804b0b0017ec80125b36e800340800943011af0800605aa1400022d9800001071226000365cd0e400302193b400200802add000b44801e62f1580094080139f000c30802a0890d37000024802608004eb0ae3d08036,
  0x36e1c00082ea1bc000c08026cb001994801c081173b0015cc806849304c00c408718ab00003c804408e0ff500003482ee0300f800165e07f4000208022f709dfd880241c80a000100800c5f003b408036178224003614497800120805fd500846c813e080085315bad880240800251045c008042080169f036eac830e0800e8700142082ce8294ac002c0a3f040006080323500ffa0804805a890007e080655f0020b4805e080008903f3a8800234daec005a0d1320004008013693b4ae08038050990003a080003da6e8c4805a0800d1309bb088006662814001e056a00003c425688004208579890000fc80b40801e07006c6c81d00800a13011f8c81007278fc000e3336e0004201d74c0018024efc0042087d28006c08016130012b0803a1821e40014906bcc004e08000531f4458800ab81844000608001e72cc2688006,
  0x9b8584013e080220900268880020342c400780ecb9400821e28500008093fc49000020804c3795a800360800335080047f007a65004a01b02800240a79c0008e0804c7303d6bc800e08fe3c5000038800401d70000a208000959be7f481e2080135d00ae98811e0db714024e080b5fd008720829e08017771605b482160685c8009208028c102a7dc800650d3f800249293c0001e08010fd0025e4801608000490762a880260eb7e4003a05eab8001408004e1890a508016026a0c0012080f319000120805612ea14003a08007f700948080120836e810000b4802a30e2680020121b88002e772a04000e03e1b0001e6cf1f4007e080010d15e848800a01b594004809331f500000c836e0676d80090087b739000098806c08011470738e08052c8313c001a080127104323880ae08019a90114bc802e08001eb09a0b0813a18bbac0094,
  0x80179f00217883aa08009ad5cfabc842c0803b7b055484804208001c9080031d025259001e08023ef00250c80280206c4001808001b108001c104917d003808019b5001aec801e0724a0003c080a561000c38800a5a8ba400060e3f58000c08001e700855080240801105009af8803e081831f0009c4803a08017e1071118801e0aabbc000608000e307bab0801a08001a3b51abc80220800fa1012f788038080016103a3b88004080489b00330080080f0d1003643a7c5801229205cc012a0800d011cb21081fa47d73c006c0b9ef6b00000480760804b5900403880ae8093ac003803c014005a084c7e90002a8803601b10400040802e3702922c801808eb6c003004e1ec0012b27df000321dc3b4000acae828003e22531c008a08025d903a238802a0456dc00dc174bac011c2b450c02c408f49e10000348082019ab800d2080aa3b0006fc826c08002ab03df6c801c,
  0xaccd40498355af40356080014b02edf0803a08021c70bb83c80540496d4000668ba2800900849ec7000318805001d8d8002407b8e000180800071080021d06479100240809241001658802a080046904771c800a0805efd012e40803c0804d27001368805641c984003603f9b0002a46f124005e119ee00032907714002a080006708000a72ead3900f4676080006208175910026e4801cca400400a8088e9c002a226aa0004408005030b6398807203802401b603cfc8025c08003cb03909083fc08a312d0000188150035b380008869d58001808003f102a57880300802ddf0067488034080fa250062d0801e080364f00084c8062080094d8aff7080340802ba5003bb8814cb9af10000a080a931000e6480120801d5d029b38801e0824b1b0001d4803208018430a7e58800c080227300e8408040080a4ff000240806e10271c000603c6080036081f6270000c4809a,
  0x7d149c003a080009d08000e3bf5861001808000670f1c5083140835b4b0001a8818602a4e40076d50ed0003031eab0002c053668015a089dcc3000054810a54d6d0001808014b7033ee080100c1f80000e081014b0030f4806a081c8c5000990801491fb38004c08009490c98108050036d3000040813e310003a880c2080268301d5e480160801e17017d188012080011b08007cf015985006e0561c8000c0807d63002120801c0800959080c88803e0e7be404960801f850fa08084020803c17001cd480788fa174002c0801e8f01cde48006161548002208005f301e534804a0801b6b018490800c08051a3000578802208d63c0036080008303d308801a4f8b9c00240856857000064801e08bf5ab000050801e08001cf06dc04802a0800fa700bb40802e08009352283fc801a080247d0046108018081d82d00008080360814275001d5480d21e28d0002e08013932c9a6c802acfa440005a080089b009ccc81b0,
  0x4708c0196080386f05d1c8803608027a7076ecc80020800c2f003638802806c1380014376040007812f610004608318b30004ec807a01bf7000b2080002f0982748266080394d00cf20802898ec50004a0224a40024080b1310098cc803a081f8250001808008080033d04867080a80790a00070d2b040004e0801f3900a1ac8092a64d8002bc0800c910e76d881621081440108080002508000530b4a4541dc0805149001e04800406155400621e271000184ca380007e03da2c0078202a74014a10f40000ee080160700680480060808a7900055880321c120c001c35f514003e0800593003b0080b442b318001008074b1001428802008001a300a568803a074a54020005e864000c0b4e3c00543aff040060315554003a0822bd900009080144b46a800b208139d5001b6c803c6bdce4002c08019a300e00c8030,
  0x801af3083484805a86728800800804e1d007538805a64ddac007008002ef0245948006082166b0000788054026a00000803e33000060840d9300011c801838e8a400460362e800200800445005a98807802e3580046080319900051c815202373800d25a9e54034002273400120b628000967287b4008a127140004408002231315b8801e50498c004c08000e508001e70309850074082a0fb00008c801c08017d501aa3c802a0800287025530803c080002f738318802c08001370778a0805e139a1c0114080319f00d29c80540805029000324800e0d96b8003008000c7080026501c6d9001608cfa8b00002485960800a81002840800c0802897003b78803c0486b0004e0b0c14004c083b40100006c80320815bbd0007e8805e01f1ac005c7aba14010c197424000c07f7f4001a0803b030049c0801c0293e80032086cfbf000184805208007270654008116,
  0xd5d5c40066041f78000a0210fc0090080059901491c8068080669700043c8004083c1750005f4802a08003f104bc788042080305902df3c81220ca21000a20a270c012a0351d80110a39a68002407adb0000a082445d00107480200805a1f000a648030afd374013c02148c006c080ece7000bac80061ce42000360800067080009d0548dd00b40801ec7068a0c8470143bac006475a77c000c08001eb0800407009205000e01efb000041fb4c8001a2f45b400600e30e400220544b0001426921800725ad18400ba08018c1058c3080cc080955f00030880540801915008710819808002ab2d410081ea080011908002cf03672d00300db774002a08011d70dd0b8806c08010a5001560800227e7dc02440801597002a6c80180996f6700000c804e02c6b80164080012501b28080c010720001ba0423e4001e08014d5007650800c08090170002e8801e,
  0x9d99c00122d3e300034080219508f478808a080cd5700012c81684a09ac025a8c5130000a07c8fc004e08000950ae06080a808067790007b080b00802add000c70801808005e7071500800408001373361f8801a080017b01d914801808021c7026e2480de0803c170017a8807208016331f987c8040037eb4000808006a3005b5480a008009d953c76c80de0800bf500dc68828a03941c019c0811fe3000114800e08003050512008010024a20001403c7d800580802f09002d4880de0800d0f3b5854824203d778001005fe08001e0800f0b0022bc805008011690c1a9c80040801003001f8c8012a8a7a0009e0828bc009c644b34003a3e6538000c0800407007f2081160801cc9006724808a0f1ae000ca5558f4001a0ff69800ba07567400280802441004d4c8114019bcc026608091bd00116081620800dcd00920c816e0807219000d4080a605ef740008,
  0x8011470515048012088b22f0000c080aa0808143006c74852208035650028d8801c080010d0101d0801e0800757059b14800c71f724007a0800be100aec88046a836cc007e08112f9000d2080180ce01000120801a5100270c804208052bb0002b88020080058103bd0880040804c3300198080065b575c005c08892fd00003480a076d484007408005cb023ad4800a080006b08001f307d881003e080037100bb1c80401b1a64003c0fbd0c009e1e421001920c0f8c01320507f8027609c76ed000014804001de740030035f7c00484f69a400ba08036f7000ac8807ab8205c006c080019914f014802a0800649402968822c0801327092a00800c88a298003208002dd0a50148048a072cc00600abcdc00043cfd440012340e1800080a38e8002a08001af02176480fa98337000e401db0801620801ba7001e9c804e080007f3706688168080136905e4e88002,
  0x822483001354802801a8440230080ceed00365c82c80800af100186c80fe0803ab7000e00800c087388b000028802204125c007802fe8c0008019f7c0088080156700eeec800c71c94c00480ed14400201c470400460803aa50004e0803c080681701b108805633d3e40030af3f0401c6106650000808055ed02e900800a3ff3cc005a02e42800140801cf9007b7080a20803a510262ac80581213bc005a0ba4c8003c080003b09a650805c084be4d00026881b6108cf4043006b3f40146325de00064084b71b000108801408009490039b0802a080b17300418c803a0227880006080344500287480c61cd07000660805f3b001dac802408000490a9ac48084042ad400120800d8702481080a808036b9001500801a29b5c4001e080229f006eb080060818d0900148c814ad47830000499cb8800140802867056b4080128a439c001c,
  0x8001854b7fe0800c08003b91605a8802a76aed400060ab0a8000c0e1c300036080033500b4cc8006080026908006f1008c29002a6a602c001208034e101086080f80800653002bd080180810e170002c080700200a000120800ed5012dbc8026080026507ab708192663bfc01ce08024bb012190835a080013900c124835e080f35b000240802408001fd173568802c09897d900002080065d45bc0004080013d02703c800e1e559000040844393000318801a080550d00236c80160940980012d7dd14001e08029470a681880240812373000420803008002a12cc580806c081aef1001d88800257ff6400b201cd400036065d6c00320808e730013f08028c4512000380801efd0009b08126039f04010049148400362e4928000811ae080070080fca7005aa8802c0806cb301c15081c6080881f00f684810a85c930000a0ffef40020080c3b500017c804004296c0080,
  0x80922f00130c8022073e18000608033b905403c809603b760004a08001b101be44802a01f748004e0803a4b002edc83d001c74c006008008a50186b48566b4ddf00006080153d00469480040800db700788480020f69580040080519700a428800e02293c0070080085f03aa4c80440d8c940064080fc9700018c800608066eb000300802a084ad0500003c80300d46dc001e3369f0003c0f8b0800320eb70c00400aeb1c001a0805fe3009c80801808000c1080035b0342d1002a0205fc0100021cb4004a0800c1106138882e8083a5dd0001d88348080458f012e78817408024670db1a080400851f350000608026080c86b000de4801e13b368001c089ee0004808006a10936f080800397100084080831b009a1880820821bcf000084801e787cf8001e0d52c40006080016f01104080482c8710001808000bf2c34008006080705700128480360212e80054,
  0x445d40036088eacf0000a8805608006c5024284800a0808351000438805ad83984005a08006fd02c1f0801405f348004808006d9002e78801c080004709f06080ae5bb7d40054038ae4000e01ed40005808023e3000690802c08013813f6118814e03a38c0408098f940078080148d065e1480687cbfec00d6080011b184aa0827c080f99d0002b880080800049080015b1eea29002a0968b7b00001c800602ece8005801cc38002401ac400050232220001008000e9080024b0b8381000e080735b005a2c8018080630d00135480360800e2f002b28807888ddc800240d8110001e081b6cb00016c809a0800251070b6080a80803c430383108098305060034608082b1003f8480680d2c3400040848a250000cc800e567da0000608005ab0030dc802a06694000ae08076db00d72c8060c09694001c0815f7900051c807e4f70d00024080279d0145c8805a08003a916ad3c802c,
  0x8046d3003054804408006411b844c804892cc24004e08006530534f8801608022bd0088bc8060133f5c007e092b50024c0801a2d012f1882f4c0c57000ba08009e34ba9d4801a08001cf0364e880360802eb7003f64806008014a101444c803c0808dcb0039bc800c08072ef0006ec804e2a7ab000660803635007c94805211d2a00006082462900012c8014080976f000adc8070080016100ab6c804e08004cf0188d08176080838f00032c8114080010d0e89f4801208005d14b5d88800a2f0b8c003c0800a5716d394802a64bb58004a08079f30005ec806a052ad0003e082060f00009484b606101800060801c1307669482760800dff5bcb5080300834093000170802808004451316a080601bdc20003c027528001e080564d0002c48060080010108005ab020f350006080089b0493e0800208012d121e3ec803a080057754f768801208031030004d4801824632400d810f8540014080011b0fe2fc80a664c0b00006,
  0x4aaf1c00106df92c002c0244e40054080db910007c4800a080045519b6f0802a0f324c00f00342fc006008024af00bbbc80026710a8003008116f5003ea88078084bb990000c8805a08035b701dd448016039d68003808a808000408000d3021270803208f45c00840409c4004208015970d5b60801e065af4005a508cf0002a080059fc5d874800c056564002802160c000808008e905093c80481605a4001e080063d002c68802ece34fc000e626ea00036059dd4001654229800186059b8038c42a000000c0817add0001a8809c080062f08f1b08072074fe400300804d0f00377c804c078144006008051cb0029c48008724694003c048a5401421a80f8006009a3f800c204adf4000603c988003a08006d3004a04810408273a900007c816c6bafb400120c15c0002a,
  0x33abc8000c4696a000c60bbd9c00360801345002638806402dde0006208001a50090748016264db0003e080510b0011ec804e03c71800a601f44c01440800d8107d7cc813e1fa83800c6579954000c080006108003b904d88d001208012b9002a00801a080738500059c8078213cc4005408016e503fcec807e08017bf026518804206769c001801a38c01440800449007b44811e240e4001e6080d34b0006cc81160923f8002208302dd000084801a083d9030001108016084167500003c802c01ef5c002808000d322476c801a080010f080013702e0b9003c080078b6c98f0805e0802fe700504c803c0800ac100318c80140a6d6c006c24554c00700802b6d00348c82ae0801183004ba0800a08000f1080015b0be5b50014080824500085c800c404504002e589d700060080013d01827080421fbabc002c14ea2c002e0801f49027858851c08058a3003d8080600800a3100d440800e,
  0x92058015e08018b3002854831ccb3c640002064e10002a0f455c004c081e4e5000aec8056083f0350002d8801001f068001e080015100c3b48008080a757000a048054080099b018acc810021bcc4006608019c70ea858803ebefdbc01fc0801cc9014c1c814a29d6f000780800a3d06888080306a1d60000e4b2234000a081075d0009f080080801f1b0015e0803002a680000c393578002a38113c00161d050800740802069005f00803608aa44100001c8028081bee7000204803601f908009ca63da002520800ef955470c80ae27d56000083a90d0006c080947b00050880a00df398002a0802195002a6c8258088f09500003c80c29f7990000a05ca9c0062080a9130010888006080132700211c8024080024b006974803c080269b003e0c80be08003d148e7f080380272e0018a24164401f26ba4c8002a080022308003b30120cd000e,
  0x804fcf000da4800204eae800960800355022dbc801ecfebd00232080008307ddb481e8a88dc40076081a8a3000090800e83162c00940801acf006cfc800801b94c01da34c11801680811c77000a4880342e6c50006c031a2800080804c93006a18802208015b502bb0c801480153c0010080006d080020b09d315008c2d96dc001e080d69d000a28819808001c1022a688112035d24005c353f6c00400801ead0010bc80062ec8f0010e08b2b4009e08017f3008308801c080002b1753e08126b7a6bc026a080299b03f78081ca08004ff077d44801e20000052cde908064080085907393880860804a1d0007648018082f3ab00011c80400801e71039f9c80420804333000948803208003b301d5848072b38de0002a69d33c00220800347019ab8801402df200022819b64001e080025f301b608002024e8400ea08262a90000f88046082b3730001d480200800a490e47dc80ca,
  0x8009710064ec804217d210001452ab58002a080017504566480160883c800080800a7f975a188012080316d070b4c801008052130209dc800eb27638001608000430e0de4801408238c3000eec800a08002f5028b90804808003370ba120804201a3ac004201be58031a0fd1e4004016b56401c40741040006080028108002cf007d510030d54270004203994c000482dacc002a08004cd6a77f0802608003370d11a482200802c390181a48242138440001e11bfac000c08010513ce474803a0800823c613f8801e187a7c001e08016db019c80806208003df8c3054804c0810777000804803c0805d55000d8c833c496734003008010a5005c1c809002283c00148c1094004e08039b300085080064a500400421196e0005e021ce4001e080568300e7a8805049ccd800160800ce500c15c803e08184450002e080480800fa75db890801e0814c5f00016c807c,
  0x800a1324480c80120ce610007e0802fdb001ca4801a080008b08000c102e3610064773c88008055d5b801fe08219b50000ec800a08eba8005c080055d0401f0801e0801bd1000dfc800aacc380003e18836c000607784800400a0e48007e0800b2900234c80780804b85006984803c0825579000f548018291cb400c8080fd7b000f4c800a1000065088440803c61e2b8004e117bdc00c008010870022d4800601e360000214503c0046080001d77d7b0801808018f5001e608018080ba25000390800c032028001808038b701c578800608084610024cc803e037360002e08001376c6da480480800b9b2bd8ec80260800191478ec8802a07b37c0028080040f01aff480480806e950027b480662acf780008080321501043881b40aecf00632080c59b000afc81f008006472ec5fc804e080004307be108002080bd4f001a54804608000ad039e40803e89855c000c276184001c,
  0x48baa400060805e570006688034313d10007e0800295080032b0063fd000e0214b8000a0800935589e6c801e47a138004e086ff4700003c800c04122c003c0801877000c2480020801777001b38805408002332658d080480800b5d0028a0807c08000ef015fd883b60422a4005e731a0001100680600016080384b00267c80c60834817000078800e081561f000c2c806a08024050f19c8801408000971f60d0804608b1ded0000b482fa31b930003808077a70003e0802408008331e236880040801fe70006f080600d0ef0000e0801693001cc4800c080c3bf0008fc805a289ee800c091c8b8010008de31100001881e647b2fc00501da20c0012080049d006e08804c08052b1000480800e14a6d4001c0800f07003f8480323d94380046072bdc003608001c908004ff01af7100744fc0b801ce5cef640402080518f014dc8802408000ad01570080420801e4900409c803c27fcf40028,
  0x279c00001e0e0a24002602beb800461590fc001e080586f021a50802c080033d065db8804608002dd0d08848038cef2dc002a0809cd700507880040805dc101cb0080a8954630006208005653fa5ac801202e32801aa085daeb00010c826808025130310ec81b20806a6700194080300801b9107baa083960ccca40022080524b0009f0800e8d2554004608495af000048800608009f73bbc2c80ea08010910200888006023994000e0aa24000a00800061080023b02e381002408173d5000a98802402cb50006608001510ca1f4801a0805d3d00485080700638d00032087dac0004080067f00e6ac802c08004810055e480040c43a40012080d1030009608008080029300ee3081f80824b33000da082108944000004845e380018110778000c088ba1d0000f0803007ef30000c01e3480054080226303e4f0802401aec802240800ce37b260081247dc418022a,
  0x8028f7022bfc80b007dec4000c01fb5c0016080233500712880e408001196819008066080026502cdb480ea080138b01c620876808440e1000090800e0805803001fac80361af048000c08018e5001330801e41a31c005a084bcef00040080400801945005880800c654d98007808010f11bebf880020851c53000274802808031d5000ffc80740803cdf0229c4803c082aa2d00065c805a035f90003c080222b0fa9e8800c0b79800064080a4f3001068800c0861fff000060803e8b2eec001808012d12b7fcc802a0800a9900d660803c08006f100921880160809b2700141c802a15b688001a03230c005425a5b40078024d64003a0808db500262880628bee440012019a80005408129fb0011c88010080018d0114a88084021b10013a14743406ca083575300013880f209d5f4002408058df00265c804608096d1000e108012019a7c00061b09c00032080092f04169c802e,
  0x3077c400060800f7f01561880088b09d8003c14c6b002500819bfb00009080063d3a4c000e0805149027d8880300d028804182207b800f208008ad0279a48208080570100036c800c17d864001a7b65d800360800e870a1ad4801e0210500012082345f000d7c80300800d8d0365ec8004080096b003b34801a0809949000230801e21e1ac001c2917d4001e080013d4f200081b00800685038d608020080025903d520802a55e9ec00760802303000c60833008007d38fbbc0800e080413b0103f4853e3ff378002c9cee300024042a48001208d290700001c8006148e28004c0800bdd03ef40800802b2100066571d5c00060be708001808006a138cfa8801e083b4770001dc801e080071f08d3d08024058fe80034080001d134580806608a43e70000e4805050e60400300800a67026ecc808208f3e4700003080260f599c004008451e7000084803c,
  0x2e08800ea08017f500773c82ec03adf400440803577000bb4800a0ec910001eb1f9b40006080019900bcb8800824f84801020800989003d54801608560b90000d880d208010af00615c805a9729f00084080006d64f18880b05af0c80282080169f00449c8096272618001085cba8000608020c3015e4c808a087de5d000108801e02ce1400066689d0007208002e300a65c8038792794004809167c003408001cf506e7480660801e7101801880500432f8018004a438012c0adc8000dc1f234805240801d0900b380800a080010f08002c503150d00120803f41004458804e08000d308002bd056d9d002c080b61b0004fc800a0800773b2e9c0802c20a718009a080061f42522c801e073ae8003808102f50000f880163ab45c005a08023290f5898806e080510700215c801e44e85000280804973008340802015958000a202655400100800425030e94806c,
  0x8028c106525c800825d59c0046995cb8004208004ff109d64806e08dd1800c40854d0010808071590019e0824e01afb4009a0800049039ab081a009f950d0000108012089150700001c803a081b497000bb8800208001a3112aa48006a98e9800460801d530008048068085f4770001b481b4080010f70fc2c82be4d7858002a082f3bd0000848008082ccb7000a6480180803143001d2c801c51afd40056341f90008e0fecf4001e62635800c6070c1400500264d40064080090500629481f45e7bac007e0800fad5fe480827a0aa694004a0802dc70097d8803c080006d0b1b80802a08029e90021448102698b480088080397902e9f88014080079d0022f080220631bc00120801d1b04d508800c081097f000ed08038080340100100080100800acf4635608090080059f081e40802c2ead580028bc82d8000c08003a1008a008012c2eac4000c080bdcd00027c8176,
  0xb8508800283f874800020801ddb001a8c81d408034f10041b4828808c34b100001c8070307e9c000c080159703a3148002081ddd70000e0807c08032c9006df8804808041cb007ff8804a7883ec0022c19b000018d84a10001a640a2400e8c3f0b4003c08001910800209014b2d0062080043f00637082ac0f90f8003a54197400360298c800063f7b54000c08001b102147480a20801877073e3080241a4d98004a08fdec00180f1c3c0006971848003a2a7b0c001e080033700edd8800c080003d08000710c4a110014082334b000358802e081b6e90014dc804e08008dd00201080a40802263058718801e080042772eb0c84ea08002ef025f0880f801e3b800061d98c4006c080092f00190480060809113003cb880400806cfd000228803013ea98004e40bcfc005a08008230e7fd8807a08056ff0024a4805437e3ac005808000b54ff53c813414576c0190,
  0x769b5400924d3998001008016690044e8802a080026908de4c808002641c0018462854001253dac0002404dca8001e080d5350073f480040829baf00020480440803ea100060480280807d4d000c6c80203cfa6c001266c9980012047854005a7491a00072081a5010000f480780800607025f9c801008287b9000e1c800c038a5400c8399a04003608005e7013f2881085700380084080391d03cc8083ea08042cb00081480e40809a1b00035c8352080018d08002a5030fc100300830e2d00006080180874500038080179b0040c0804c020898004a08039dd00124c8004230de4003008002390f8f3480620804787012a888078080205f0992a880a010000950199c8802a1e06cc003208003fb692300803608022e50116a4803a047b20000c080028d049488801e028764003c02db1c003244da100120080d9390006d0843001a0100030080d4e70001b08044,
  0x809c670011c4803077f46c00a24514b801220803bad0033ec8210084bfa3000094842c08041b70009ec800c265d7400600801d2109682c800a1ee250009c0800a9fbb3d2880380800115080051b01d0d9000a0f21fc00120800a812eb8d0801a08020630424848004092672b00000c8066080a6c90001688018030fa8008a08009f502d18c8012080001d080003b1d22c100304906e0001e01a3dc001e4a386800ae08114a70017048066197040003816cd3000120800e8f00151c806031849c0004add7740098080f7bd001324801c08161f90000fc804848a22400020801b23009cc8801c080771d0011d080720d896c003608002cf08003710121210018a4f070001e120d5c008a08002b3005be08012081534300015c8002080c6f10079b8800a080fe27002d3c8002080026b080039700d1e100b20800455217c4480aa01bc3805a45089e003780861487000030800608000950367ec802a0208500012,
  0x834c3f0001bc8056022cf00004080043f1943888006080594d0036fc809e80d560004c217e7802c018318802080800f5300727882a6027f9c005a709f6800a403ef5000124f7b4c000622198000100800445016020801a09c730f00001480d08bcee40090083381700045c80560800a3d007ac0804201e40c001e08029650a6c00804e29d104000c08022db003904800a2ee5e8001201fadc007811b2540030080319900af14801e0800a3119d778800e08005d5029dd480900749bc047a08077e9000ab884740800185127db0809a09a6a400980ddc5c002a588ff8005208002cf0083dc800e08007cd01982880367e33f40006969580002e0801ad7004aac80242213ac001e080059306c2a080187c5cf0001a08084cd00143c8022080166f0021d880121e4194006c08402a300003c8078080040f113514800c7d6c4c000c,
  0x800eef2bc35c8044081b49d00056c80340806e930004ec806c080033501c53c800e560f60002e080161b00f66c8084100059903e364812e080006b080009517ff6102fa23569c0012080011b08001b702daa900460817fd10000cc812e08b7f01000020819803b1b0003408007790aeac880720a9b84002c0800b030025cc80ee93d23000a455f08800420809fa3004d448016306f7800a808008dd0b8128803603ad1c0050080025900938c801208009d90154d880dc080017f041f40807e080669b007efc80b608002f500a98882200800d4f0015d8818235cd340076071328006e95e42c002ed84d10003c080285b002ec88024571a70007208004d502a2f48146a00dc001a212cbc400c8463edc006a5b4b08000e0800151010204800a0802e79001c088092079c9c000a0822085000750804a03b74400b855ead400260800a850780a0801808034690571d0811e115a94006c,
  0x289f5000ae09fa2c00c818b1ec017e7954c8025a29326c003c071bdc008408082610002a48154082c3cf00036c804e08004939e7570801e080099b0027e4801208000f1080017f054ab1000808005f300f880803408002a100e0888122b2cf64004e088ec5500003880280968dc900001880020804ce10178cc800c080014b080056500fc4d0030a643fc00d00c65dc008c1eb6cc016e080015d0357b880ee49a154021208620f30001488060080028121cd888010a68528006c0806f2f0016e0806008006d902ffa08020207ce0005e080246700e034809684a27801700800337146a08806c048f80016c080181305446880920804243017ee4807008024bb00fbdc804402fb0c00be055320007213349400420800251008958802c08045130007a080720250fc000a0800293012fa880ba05d3e4016408001df047e64823208047e1000dc8800208002090800239075f5d003a080065b00b61080c6,
  0x800e710c94f480a802036c0010080127d000ffc801449d63c001001ba14004208001f32a9bd0803c0802e1900e71880267e581c006a495cd8007e0800649003da4801208acd090000a8800c080616f014a00801e080149f1c3e3c806c0c6384003c080009734358480de363fa800a20800a7f073b3c807808009c7006c9c810a273bb0001808000c511e9c08010081b54d0011a0812840681000600820f090005508028080001d08000d3086c41006208006470838fc8022082f9ed000468805c021d000072085816300019480ca0800065036768820c080395b0682f082a6080267b004a3c81860801723003b48804c08000531d8380805a082d25100014480063bacc000380801a7b0444d0800c08190250001a8800a0816a810007148002080011b032ea0801e0812d19001934803c080c73100022c802808017c9017ea4803608002654f1850807a12cf8c00480802b3f0538ac804c086960500006c81c80801a870029ac801208006470f31e08048,
  0x9d9e0003c08007f7001d8880140431c00082080130d001a7c801408006cd05ab54801c080058f003d74805408136c700048c80120800125103bf08012092b5c0074080064918791c8042066800011848d050004e07bc9c00180800ffb0012b4808004207c003c082cb130000dc8054153d34005401cc9c003c08020e7005bdc800a0477f005a00801b6500741081860801a69003834803217a1000016080399b00f92480142d835400902f432c00100bea64000e0810f0d00011080100813b6b002490801e396ffc005a08000715ae4c08002080089f00277c801ec8200000340be72800140800b1b00c130808812eb200014447848002a080285b0014cc8066081eedb00014880645ad350015e0c62cc7000004829a0f60e00384087f8610000288082080003da0b2ac805a0580200008080150b0495d08004080031d02d1f880304e7398000e,
  0x5ba10005088a4b000840800265006148803c0c0890003c080ac27005428810218f5140106080113900100884dc9eec9001364749b40038081e3ad0002548030080365300aa2c801eb27588008208018ad0228cc8074097114001e08001c9d10e90803c0806c97005458807e15b7f4002e08002dd00ae60803008000fb080031d051841002a0802da10007bc803c095c040018852ccc0008080b80700028c801c08004a905c5bc80b6080127d00179080460800dc90090548014080161b11cecc802a0ada08001e2625d403f00801c4f000d9c81d40800d2d00114480160461e800d80799f8012619749c0012080006b068cb88084080090700c93080420877ed30000cc806608031d5035ca0800c082a5bd000a98801e080eed50002dc802a0d42980026121b040010071fdc001e0801d4b04db508078080061f0181e0802a08000ef033c8480201cf7d4003a080092f00caf8803c,
  0x801025000e8883020f47a4002a0834f1300043080168f9c1c007e39be08000e08018c1000a9c809a303618000e166a240076082f02d0004b080d2080011537fbcc8066080008b05c70080ba06eed4001404b66400160800083396228800e0816a1b00016c801e080125f00176080604a1e60008e18024c0002056500007208023ef00068c8060080682d00f1b4807c2f2cec001808003fd00764480804eca64002a1882a0003c0804cf1000548808808011590432488074cd08b0024a0800a210bc034823a0800a7f0025f882420805deb01a26c8220080079d007c5c80c8817e3400340801d3f032ebc805608061c900dc0080180800a8158b590801e49610c005e0855e130001388002151274006408087dd0004ec801e08432df0000f0803c08013070020588012081354d0027cc801e1ec708004a080158f2e031c80120800397303040800a08031ff01ebf4806e08032ad016d508070,
  0x8000c10ec5b0810447d8c8004c88c7700222080060d00378c804808001070133d480780804e1d02c94c806e0c0dd000660803ebf0013cc805e08786bb00013880560800dd5008dec8040080016f08006830113c5003e0813b2f001b8080280800251043e90807a574bec009608009c757d03080100a99500032080094301330c80400bf2bc00d801e504000c080074fbe48448012080be25003c6080fc08001070172c880680b2ec75000008806c0800119016d80844e080e6c500522c8006080092b0ce47880781000025d77378801228cf14000e1b00280016c9b0340024088d7af00003c8002080b26d00461080120803c43000bcc805a08027190468e880700275b800200800295009e3880d0478db80060080074b00274881c812a6c80242576454000c08022bd0017cc8006081171d000fa08022080f82100018c80240fa0140026041e280036073de4004e0801a51026fc08036296a040286,
  0x2094c002c4fede4002a08000d3011080801808001f3044470801c080004908006df03bc29005a24faec004ec6aea80018029508003208234170000748018057e3c001e082060300009880360801445088624800a24562800c8189848013208a14b300004c81ecd14124011a0ed6f8003a02808c027e103108007e097c24001010a4b400120801ea100a6988006c2c88c007e0800b89004470806c0df1b8000608b90bf00006c804a01974800460801e010014f4802a08259e7000078802a02affc00d4252bec001e080051500490080ea080c9af000404800c09589400640802921008dcc805c09080c00460230e8003c162750016408001b73703d880de0803401060d9c80dc08000ad018eac80fe0323380154080119b0030f0806230c5bc00760800013a48800807208002c506423c80ce08003f560ec8080e4080314303ea888064,
  0x21f60001e0801b230008f4801208001cd01e78080300806341001020806808013eb062b908030080004772dfd0803a08002950418148036080229d000750800808003d10889008016044d9c0066061cf8003c273bd0000e0a810c00d808001671049d483129b776004f8080fed70004f080e4080026b080035f01cb89000408012d1011d6080d80aa7300012080d0210008c48042080038f0049388054080f6df001e60800202ecac000c0800355007b64801008060cd00d254800e080334101ffa880062f918c005e08019a300f54080601e1b00001e0803aeb0009b4800cc3ba5400020851d1b000068802a0f12bc002808a186d00005480120800a810033608024685bd800061be0340018721d4c006604dc1000aa08004072777fc835a3487e8016c0c8490003c64c5d800e40801915003570837420961800360806403001c3c80100839db500006c80ba08017c9063a3880ae,
  0x9e1b64009ead343804500303f8030c0801ebb001460808403381800a8026f68003c05e3f000a6080728f00eb748042080274d0054008038080011b58d77080220800cb300a0a480302b32e4002008089cf0002b480100876db700003c80c6051300003615090c0002085c900022ba6b1c002a3dc548002c08004cf049e20802e0841a110000b4807808002cf0a170c802a409e0000660857e2d0001bc807208024f704419080e002ffb006d202305400040802351007cd4801e01c2a8002a0a086eb00000c801a0872ecb0000a0802a08060ad00842c806c08042f10392ec800a0a6fe0002a08008c307e99c80080b307401ba08cde7300001880300800be1085548800808058c10025b88084082a1fd000410801e08077cf0004c480a8265724000408002f538376c804e080037329a720802c08b0669000058800a01d94c007242e610000608032ad08d9548012,
  0x8147410000f8801e027fbc00340800e35014ed480960825fc9000108818e0836d4300061484600803b110006b480a2233f28004a080031d080059900511d000408321370000fc803808047cb0091cc80360800f5b022bb0801e0806085005374801e08610b10000e8800c08002654bc0a0802808001010c6a50801e080191b02244c806211fe70003a31d184000e0800dfd1b1b4080100800d210023a0800e083bee500005c8022080009708002a1042841000e080e837000a3482b008028bb00102c808a080018d04ef9084560801229005cdc814608352df000088800602cd1c005e22a2b0002408005b300a7588054034d40000e080a05b007ad4800c024e3c009a096fe49000018801e080006d0b2e3c800608446b30000f0803e06d64c00120800fd9006310800a08003010106bc80200ecf8c0012080095f003bd8805e12dd1c001e4f18800014074c38006c084b8000422965c4000c0c37940018d8c0f40010,
  0x185ef80012080092300699c8026080645d00ca5880580814237000af880ae0800ec30b628c8084171bac00a4181edc01da1db76801960803c1f0003cc8234061104000208012530029b080280800191016500800e8528cc00063673a8016c0801f390be20080360438fc010a19c88001f00800b93022da08012082b6610000548062084d3d50001188048080232f00ddd880ac0899b590000308012b3bcd40008484a2c000c080169300fd248070080010f028a3480500801c99005524804e0799d8008410f52001e008006496e98a080460821ea50000cc8036080671300280880d808e5ccf00001880ea0800f072b536c80d40904ac00340800017080095909b785000608007cd028f3880841000017080006119320100c60808365000c24810acfa3600102084c66100007c80f60800053066e50810ea41d9400061a4cc80094373320002408004b100a878802a1e821400361b66780080,
  0x803d790007e0801208012b50a5e04808080a73c00f4038a6c01dc080045d39f094801608005b34589d080920834ff900029c804815962c00340574ec0002080015b014fb081020880c1500007c80ee08004a31eed30828a080138b034db4801ec4bee000580801069026190800e08064750026248028057a14005a0805deb000810801208004450a7184800e204230006408012b3002f888012080029500be44801a0823099000070800608006530071b4804c080026906bb5c8048080067f00303c80c00801bc503afec8102084eac700004880020802975003914816808046790007fc802e0801ac901ee8882b48d7d60002e040404005608019db0023d880182c3a68002e2538cc002c06f61402fa08001a308001df051401013e080144d09b594800a01b39000383fdd0000420800e8f0508ac800405961c0032091eee3000010805419aa68006406a0200024080edf500040880620954940016,
  0x1edb800de080004308006d903604d00160800f17071a908096080630d00050480506cb30c00e4294104014a2bb44800040800025080006b4176010090034f2000060803c970006fc8086080869900167880467f8edc003e07bac0000a0801877005d0c8036080457f0027c0808051d8400046081e9c7000aa48024080046929d5ac802a0800301011d78803c100001fdbf4208054080011b13b318801808e48800aa046c54006a08000d3543ea0822237c4f4000e203540003a0803e6503dc7480240800151153cfc8036080059f0032e88048047088006808003050119088160080ff4d002aa8824c08071c901a1608290080a4630022c0802866f150004a15a88c00060801d9f16e1f08028027000001a081449d000104805401f8d4001210003a101f700800c0b35cdd000008803a09e1c9f00000c800c137eec003605781000360800161069a2c80d408056e700ee6480cc2b14a401d2,
  0x8000951e282c8008212564004e929f180010080068501642880080801a7b0226e880dc18972000d80800d1f001fb080f608030910166bc80120831fcf00012080020800b5d0204d48024080071f00dcb4800c08014591fd13480280801a8702b68c808c092f94f000034800a23b080003e237e74006a02a990006206bbc4002a080010708001b10321690090bd5d28003c037d80000601eb54007808706400660803e770021f8810c064aa0011a08001cd31f014802a08035990053588146084d09b00017c801808c23ff00001c803c08006d3003ba481780806b950015cc8192081f3e5000b1080b687be240076054e28005008000ad0b8f7880420cb74400066fe338000a08016af03182480149ab0ac006c080007f471c448010026784001a040ea00010324240005032096000460f7bfc01b2080b0cb004d90824408032cb0120d880ce0c295c017a,
  0x10d344000a080002f080007109c36100960c4eb4001203069000380801bd703b9e08018080062b7e5e70800c080146f01e6b8800a0805245004bb480180868b490000248042080cef50004b0800e2bdbc40100085ad5d00003c842e0801cf3000c5881562e8cc40334081f3eb0007a48056080041908005810064d9005208004a9039e0480120800ec304b570800cd80978001808004e14fd2c88024080008901ab8080a4081259f000188806c08011e7001c60802e08000a707ffd4803602a7680008100016f029018805201a82c0002080aa5d000160801208d43400eeb6a8a00002080108700218c805208a3c81000018801ea1afe4001a0564280040082acc7000198806e080f257005f6c80fa1df1a801700801acf03e5e88042081500d00013480521358d0000e101f2c001c080018d0442ec801a0811f0b0001588142087e5ed00012c86240243cc001206d128000c080050b0f4b60808c0800a850039c8800a,
  0xaf40800060814aa90000bc801821e234004608000f11062c08170080b08700c260800c0be2b8002a1a4b7400100292d40014091211b000014832401a24c005807446c002a08009ad004b6081be08057a100535c8418080edfb004aac8066080123742b8c880360800101079c748014038abc000a080044f66a740800e715e3400063f7cd8002e10719c00b401ac34000c14c1b400205bce7c003608005b332f09080180800f9500d0608016080110b00261c805435c3c40018080004f03fccc805a090b88000c080509f00891080260806bef0038fc80dc0a3a4c0422081604b0008488018196b28002e0806dcf0006cc802a143a18002a08015c5003dec801a08064f7000aa081600800cfb01896082f44709b8003207a264005a27e92000100810f07000480801447459800a808003470e9288802e080085100840c801a080503f006e088042,
  0x8015430011b08028080012524e7c082b8658fb0003ccdf758046e08020e300d8b480320e070800a00800edb00aff88018a15b7800c20801a3f01f30c80063db6b8002a084fb43000104801e08000d3012a48805a080f5fb0003ac803a0584a0005a3df1ac000e028670002a19c93400609c115c00180804bf7000ebc8036620e6000185bcb700012322c24006408010853416c480500801aad0013c4805208016bd203d00805a0800be11e915c81ce08b956d00003080ead2260400cc03452400200800a850e92ac8036081857b0000f8806611326c017e080e3c900741082d256fc6c00a00801b5901ebac8050b32a5c00780803c110007ac80420800d4f1231a88030080576d01bb18805208011a70da0ac803c05d354000e08002230b8f40802e01fa7c000e05c2a800544f642000361e3ea400700802a4f07677c801833549c000e,
  0x82b29d0001dc800a01e9f001680ccd2002c40251e800b4080015b1916d0803c0800829002c88800255b2cc002a08000d31dd3e080600800a3d008de08004330e5800300809241000378804432f050011a080359900091c803c080b041003c04801075e9940032080289f021b80805a0decd401300800301080052900804d0042080271900f49880382769e8003c08ff00001208031430004f48030081836500107c800425ed8c00c6210d9800562785c400783587cc00ac0800059080035b064bcd00080801105000ee48586436b4800063041c4028208039e5004b788186080565d003264806e21746000180a7830007808011f50028408036082166b000494800446f8cc0042168a38004a0801c4b048bb4801e083ba85000058802a05c1c4005e0f0e280066080040f0096b480021894d80006351b74000c191b1c0034080023b013f8c803e,
  0x8043a903e5bc800801fda40022206748001e080058f002bbc8038080715d000acc804008d6b4002a080060d5c40d88024080001757abc08050098c60001e0805461009f4c8046080003d04369880300d7328009608112b10014ac804209874bd000018802c080d6d9000830801613f77c00200803a03007234801607bca8004287adac002c1d1e1404480868cdd00003c802a87d3f8003c01d760000610617c0072086260300003080063a72a40014cca4b4005e45fb40003e0f5a5c00d808090fd00c814800a08044fb00bb80802a03ee140020ab8084002e0800029080006d1cfe3100b622d1bc012a0744f002f6a97c74002a0800185183cb0801842f3a0000443945800500a7ca8004608011c337effc8018879cb40014adbabc002a08000b308004eb024c81003017e7e000c00a7720002208000ef08001612cbc15002c,
  0x1908cc001e35a918000608007d300a05c80660807183019d70805a0bb29c0120080072701f8fc81683b09f400560800ae701d5a0812a38940c001e08000e5080025f01797100440bb91800c0620f78004e080267b006554847803cda400260842ea10003508076080187100f3fc8068080553d002d448010083d59b00012c8068390acc004c08014d5008c648014080013d0791e4801e0870e1900002880fa262f1400e4214974004a09c5080042080006d05d424800c0802c230081c4801c080022301fe54801a0b5b1000100bf31000140802dc504e9088012b5f36c0022080067f03bac0800c0800dc70626b8801e59ba7c0006080038f02bf2080782c745000e4083cc9b000138802004076800a0142a58019a61e2fc02ee0800a81765818815c080025f013220814455aa8802b8219f9800100802c390015488044085c40001008002f924372080a2,
  0x867ced000084805409a89c00061d0dd8013408010f10014b081b05b5470018c08000d30165f880226409bc00240801169037cbc800c080871d000894801208001d3044070800c080006d08001010b87e900780800a67006f788012020ae4003202b480000a08013df002094803008061ff00162c806805e4ec0016080115f22b9f080aa0846e8f0001dc80280800043080036d0c9e4d007808005150dba2c800608001f31c28708044080384b0337d8804008677ad0001088026081c6a30003d480220800c2500286881f4085f9710000b0815c907228003408862af00003080180800481b4d320806608806f300003c8026080f4630000e882dc08602cb0000508324082ef330008a8800a02c34c0008080486d014164802e08005b33b0c88805470782000241e817800a4025c3000601820f000103bc670000e0802ab9075d4c80340819a47000654805a09a998000c080028102982080020800481418ce480040d6b540018,
  0x30548001808006d30087f8809c0824d2b000aa0802a0801025002dec801c18900c0002105530005a0801d71024c14801ccf3c6c007a080c4cf000fd0804885b62000240c3cf800b8080002b74f178803008001b70487c88008039c3800120289e4005466c6bc00160831465000300802c0800e59000ff880520800d4f001af48116080015d01040881900802f09067b488042b5c07400f008006ad00d7ac801a6708e0001e026084000c0825eeb00013480660816249000d00800a080002f05a4bc8006080031d08004eb011761000e080a6990001e4805403f68c009a4dda080206037ba400521e4c9800b0069a8800840800a577a477080720815dbd0000ec80960d5bc002e25eeb54008408015b500109c802408b18e300006480640821d8500083480c60837d690001c8800c0800119050640802a1904ac003008038410005dc800c8f9fac00420353d00042,
  0xc6b88001e078654006e080148d0ab950808a080c6970008bc80040a7571900000c804805259c000e680848019204996c001c0800ed5023754800c08181b10000b480120439b000020503d4001e04709000160803e230100ec8122ae692003226a38b400140a8194000444feec001456996c001e2f37980010047778006e099d9c0088042f54003c4f35e404a402cea4000c080006d08002cf07bc3d005408001d31632cc809ca2fb3400181d64b400740800f0d0015a480120a0948000c080042d00faf08072081c58b0000bc80063f4940004e080025f591644802409ab5e500001c8046080007f080009548f39100d828686002b208008bd01dcf48068081e761000124803605278000640800d7901a8c8802408086b70009f080260800b8d00d39c800601e968000c080017b023f00802a0802cff00cefc800607be60000c,
  0x80a0ab000768808a01bc3c001a080045d3913308034935e68004e0aaa9c002c023d1c00a0081587100018c801a0804f19002f00804801a0900030098d1000ca080a58b003c3c802008006d3a10f6c80665281f0001c08018130063a8800c0842aeb000120806c08003fb00cc78801a126d5401ce7def8800f408003e53b613081284595c00028082bd170000f0800e08086f500180480460805219000318803ccdc1d0004423eb38002408002570c0a008570b13e60004008019cf11dae0801e27dbb400300804c2100048c80140a6fe4003a5894b8000c0806d730005d0803c02a1680024259a7000745942d8003c0848eb900025080880800107056220800c0802d7101c668803819a4f8002a2b1a7400300842371000344803608069a3000c98803a080e791006a2c800c01ff14006e2024f000882bc200026c080010f0158188070,
  0x8001a329b41c8024080467b003fb481140c990c001a08002c507d57880720d093c002211f8b000360804b85000bac802408000e5015114802a080993b001ba880fe7b301c00048f232c00062a2748003c08012711c1760806e08028f7054e24809403888c00080800be9326edc80280807b35009d44802c07658c000a08155b90005d0804ea7dfcc017a080187f092b80812c046488033c08a4b0000e284c8c004e45f808003608032150009a4803c0800acf00dd44803608011150bf918802e1b84cc000808052bb0054d48034026454003c08e7caf000024804e38fc4000241f8bb802fc08001a30894808070080cf65000360800e0800e9500c55c80040803f91000da4803808003970085dc805a01bce80042088e513000034803c0800c1132eef4808a081a2c100081880de080010d18f4dc803a08007c34ddaf8843807cc380008207e48001c08994f90000608024,
  0xa515b8001c0801ecb0010b0802c08010a541f6d8804608003b94c78448060022b2400240809c4d00c83480305e173c000c09cd13100000c800608000b3039a808054c59bc800080a8b11b000008808e08002f92c223c82a20800815015d588028080bcd1006ca88002347d4400825e7310000c48d878007a20ee5c002e080125f001518804e0802419019e3c81e208078dd00093881240800287016500813808001df0a755080260800427017fcc80062baa880088080457d000768806008143630009d8800c9d07d000980802d49001660804c1bdfc8004406c8000036c2a5fc002e08011690015488078080077300b778800206d9ac002a082dabd000430802a0800bdd14e57c802e0800a990a08c0800869b9b00072ce2e3400c6080019189c740803c080177b029d3880640802b7b02d78083c2081a3bd00014c836c077c6c0048ab52ac003c0800cf100b28480540c97dc001c,
  0x82b9bd000054800608002c52bf7a0800e1297cc0040351fcc0038080092b008be480ae0800e09007bc880160800b65021534809e0821d3300059080460800a75005cf481440802ff50726cc832608016a9051d708450083a6610000b080488ccb0000041fd238006008016f9015858800803ede800c4cd5120000608037d50686048042080006b3626d080aa0802fa5009cf4804603b790001408326cf000988806c080008908000c5677771007c134658000208030850027ac801e0806751000718804c059e200048080068301e150800c08012fd001758813e82839c0012080486d00142880626ed5740022144cf0001e04e8ac002a20ad800024081e0cb000168808c1fee600072080016f0296b4819803ad24013e2c44d0015c08003b32b245883cc01e640010c0447d8005a0808245003f3c80560806d27002c18800625009400280ab84c005c089cd400c6,
  0xa6a7c00260e8070003c10d69800dc0802b13080b80805408011810118f880320804997004744800a1552e00024080121f126be88146080560b00151c8036363fa000040800a31005508806203af3401200f0874038423c41c032a0febe800fc08007eb00794080ae5bce8c009413b5c40020080944f000afc800a077e0800060804bdd011904801e08018fd01662080120821c61000b34801805d60c004e08005fb0d9cb08072081a96b0008c4805008194e300038c8004650eec0086042f980046080ab1100036c801e01dd90001401f17800760812e39001d4c81e2080570100086884a8087f853000138801a0800d69277e8c802a0800fb5061a60800a081098b001074800c08011c3000dbc80120802dc503afb080ec6f03f80024080d5b9000df0804e0ba37c000c09019c009023a8e40072020048008e080429700060c805a08025b1004ba8801e,
  0xba69c002608915fd000020806a08f9dc00380800cfb00a0e4800608068710052d08034167a7800da0818e400220800821006990802c0b126803401804980158067768011e08552d900003c802a0800c5b1112b882dc08005b303dda08054080041b0083e88006045a4400a402ce04003c4aba2400540805117018d34806c08fa5df000014806c0816343000fc480040812e41002acc8050cb6294001e180000d080003d383091002e7798ec002a080003b067200800803a5b000240800833044998800a080ec1b00171c80903ea894002a082153f0005a0845809c4b27000010808e030fe4015e3cccb8001c080010109d560821010000110800025220ec1009628035c00c208fb19d000010801c08002771ed84880560bb19b90000048096036f800004080745d008aa88030083461f0000788002d7726c002894a6ac003208030df073a208082d2591c0002af5c38002e,
  0x81003f0043d88144043fc0057008009a901fca08226080027700ad94806c08000fb01941c809e08000bf06b30080460801445005a3c806e0800049d7d4a8802a887c740082428ac0002408006b9046b788024080013303153080060d64ac002007aa14003a0800a7f004fb080203f0970000a08045f5000e048026083b6cb00005080123c72dc00360832bcd0001c0802e7f3944004803681c003c08026d5003f0c802a080061f01b048805a083a74700006c80480805a4d00c984803808002ab016db480c03a90240076080007f03b088846808006831fd0b881ec080085100294083186cb550005006acf0000608add0b0000bc80160f17e80008084280f00042880044fc62000bc08034810031d8801c25d13000201fba300034080438b0021d88026081c27700017c8018330ac4008ad0f7f8001c1f2c00002c08634800780af868003c080b98d000c40800a,
  0x8000e901342882a0145ba80450080087100bb988006021a14004a0836b95000188800c080004f0e09c0807808f02db000050801803cce0003604bed400840800a6100aba4802203c1380024080033d00672080964736dc00320834357000190801c0809b4500577880141b6e900052377ae40066080004705ebc080780549f00002515a3400100812409000654804a17ec480024a04fb0014e2866a400c69281580048080e4490006a88024244b90000e0200140012574b10008e15d11c0008080204d0183dc801208022bd0008c0800c080006502d3c88006080314b004e64801077be0c003208002950063f8809a08001a508005810106d50098080085f117d94801e080043f0cf328801c7dc640000e0800be94ebb4c802e05f14800140800ffd0043a0805a0811ce900019480242d24c40024077b64002a02051800240199c0003c,
  0x21eb6c00788d75640024061094004608000251ac9d0808c0800463044278803408085eb014bb0804e05f604001e08000d3cc724880300801ec100190880240843def000090804208004bd5e3b0c804a083801b000068804c0801b83038400803012cc60001a02c504000408007c90042248018b0f2ec006e054a48000ad465bc0066080003d047bc8803c080080f168300804e0802b9700894c801208004c71011c080a876c29000b60814d0b001aa4829e08015c503c7f8808c13e25000300483b0002e080c6350004d48006d2d728002a0598d40056081b97d00074880d84856d800d6087d899000054803808418090000c4800a10f4e800060fc7ec0054021f9c0108080028d00e16c80480800ad96cc1a48026039518018a01b804011008048590033c48012080ebfd000dd0804c08046250009a88020080b1b90004d8801608001c105c82c803e0800b571563b0801c,
  0x807a5f002c3880341ae170001e26e89c00328bc370004e0801003002c9c800a032dc0006c92fbc8008c08001fd18d4f080d60804369002cf4817c7c7fec0042080008b080037707c70900d6c38b4401b6235b90001434154800040800683003f6080860def64001e0807e6b001fd880161684ec0020873a7c001208616270001188054086c49f0000e0805e080045d29085c8368086b3c00540800dc901000c800466660c000208007374190608052080028d1279bc804408014a100a9248066465e980336410954002e0808f9900186081380804273001ad08026080826f00edbc805e0801c0914c628802c67da500040d54dd0009e12dfcc00523197d0001408011a70013b880344e27600024080502900d908802c04388000c41082b800b60259b4047a02af28011a2e56bc007808019fd00869c817aa019800006,
  0x8956c5000094803a0800257041be080028d5ec40006297590005408003d703f0f8805808000c516fff8800e080457700121c806c8958bc007001ffbc0008097d5400ee3b13480012080052f030774806e0aa7b803c607433c007e089f40300005080dc08002c508006c50068890140080259f0008988082080004f08000e32f9c350126061158001a0823a65000064803c1c387400ee088e60005408001df0de1388008081005d000fc8804e05d004008808000e90872ac801208008514155a8801408056e7001a508064050778005c1853b0005e0229a4004a08006a196f1a081928de32c000a7ed5780038180358000c0611600006050e84056a080543b00544081660800f4301da548012068970006e0800125afd5848064ccc054001e08003ad016170802c08004ff0921b8801002d8e80014274bb000b808089db0046e080540462d80020,
  0xba07400280807a69005724802609cee8d000008800a08017a50c8fc48078530fc400123f0fc0004a0812763002324802208011e70132d88018080a27900037880200201c8001e92f68c00f4c27bc4007a08009431b7f6085c8dab650000e080264b0066648030080568f00766c802e112ea8000c0800dcd015720802c0804be90162f881003694080198080059f090e2880480800b890151f88002206b34001208002f908003fb00596100180801cf9007bb0801c15490800240da3d0002c08028f70222e8802a06e04400220800049080024b057c0100500f11e000900801c450031c080100837f7f00006080ae080370703dd9480aa642dd0000a6ac68c00f203ff8800a00800cfb001a8885d60802c1700fbc481e005e35c005c7e2354000a137400000208ba70f000044801c08002ab08002ef034e55000c19a04c0002080166f000e68807237ac5400100808c99005c4c8008,
  0x8001f72167d4800e65eb50001c0803bb90453a8809e08002bd021d4c804208cd9af000068800a24b49c004208035ef0005a08048334170032a080071f1927a4802001d4dc00066c47b0007601fd1c00cebb9b38003c37f850020e42302400e40801e8f0010ec800e111bf00042b03d8c00280806ddb00543c807408009ad0072bc803a207900018c6d28e8000601983c001a08001c9080023b011a09001e08397490001048030a60ad400060800d810b410080c60804dd70028848060082e0cd0004cc804608001af0181f880060803a1302b1ac801a0811e57000118806c08a7d001ea06c54c01760823c5100107082c8021b4001b2080061f1e6c64802215cee8005c177920004207349c003408009e300432c806c088078f00012c8008026b64000618158000301dbf6000a80807133000d708064080f0ad002aa8804a0852faf0002248078,
  0x2814c005a08111e5001038806c080149f091c508366080194909ca44800203d66000060800407003c8c804008577450003248050080649f00047c805e4a59c80180080336b025de8800804968800120808bf700262c8028080259f002d54802a0800305080063d005821000e0399c40006349108001e0801951142814800c412d8400b216c380000e0801613003d24802e10a8380110080095f0255b8835a0801835043a44800c1c0c7c00a2081f81900009881bc90df6000046cf1c8004408000e51645908030093158d00001080fc082ce490000c880a0084654d000438800c080079f0031e08050091d8000580613500002081f6a5000434804808016f70047e4805e080001f100980800c080348b027a38801e080d9a500083480203df3fc004608000bf08002ef020be1000604a94c00a204425000a40801b9d001a0880040800265031140800c080563300a6688018036ca8001231cb3c0024,
  0x2cc900078080044f004240808a486914027c01a0ec017a0598c0001208005e70063c4803427b19c00120800359d6e93081ac08018d1035e88834c036720000807d2d0001c063648000e0800c3107d11c8016082c7a1000b1080060800355554934800e1fd75800fac97f440056123748002a0bf8fad0000048016082d2a70009a88006080156500d7dc801e080000d08001b7a41001000c080ca4b000d08803279a0440094080191501e0b481803c0f0c00ce08004eb26d7c08124450438009208005bf0241fc82520828b530002b080100801223455f70811c08001c9080068500ff8900d20800283048d0c803a080059f17f3408090cf95a0002625eb3c00820800b150d76d0802409d43470000188006080aa170046a480540a5e86b00000c8038c72b2c012a0801f670072308038080092f01f1e0800c3d8bc8007c019ef000e09df87002aa08023c903ad7c800808190210000c48178,
  0xa51b84004208002a10eb398807abaed2c010016b9fc029408059db01632c80de080c065002df08002039644004e0295900018080023b162140802e0800083806ed480180819dab00027c802408054a902880c80626d5e7800420803e11004514804e0ce168002a0800c410ab7248028080042550352c801a24f4f000221ce264003808058d5003b24801608001a52fa270802a041afc001e0be4400008175490006676363400d808cf3c01301625dc05f4030564024806f8b4004c080015107b8dc801a079c30002e0472d4003653b9080060080285b00241880020809841004214801208021130e8c60801808052c900ea70802808047c30031e0808a08001d304620c807e01e9f000021d2edc00341df6ac003808036ad008d8c8006382288001021d8d8000860f8480066080103d005b7c800c242bcc0012,
  0x8002a1066db481121a20f8017c08000bf096e20806c0801e170014d88100080043f0126a88020080017b080037102c309000a08123fb0001a4806c080135713fb5480187c5264003208004eb007ce8803c065b7000ca10065c00780c8a5400ce081731b000230800a07e84c00500801609095c54813808005f302a944824608001c1281080828e08004c10b7acc800a080050301b2d0801e02889c007208003351878908038051ec000840800823bb0198802a0807e7900226c8046419ce80024c69a5000fc080107901add880501727f800663d8ff400c608027e3020da0802808ff70002a0800223008f64807e0d740000b4080875b0091988014080127d0175908010061bf0003001da30003c8169a8009e08004bd091eec8046c3807000120a410c002a080296f000618808435a03002ee8702dc008c3122cc00423a3238007e0817f3500010c8028,
  0x814f570004ec802006c3ec011a080550d002cc8803603fa7c00602544d4005853ce14031826312400065cb1100062080004904dcbc8036089d6ff000040801075eca0000e082218d0008bc806ac84e10003c19ecd80036080567102b59c8044080016f0405c48090524e0400a60800e8f0098588008054098008210de7400380604fc009a0800035077ee0800230a3f4014a080cac90002f8820a0800ef90011d480b40801fb500635c8120080162501a554801c0814f4d0002c480380802d61028c0c810008000710273e4801e080235902875880c208126490035cc828e08018a7005728800408008838f01c0801e01aa9c00240805e1b0002dc800601f8900054072888001e08552430000548020080cf9b000adc802a0802a9707473880880800dc927fb88803c0801dd70abc908042080010101e93c8012083c3b30003a8800c2d6210006c08003d78c52d8803c06f2a00152,
  0x80083f0400d080940d015800480802fe7003828803c30fb40004a0801aa70035748024080382100055c802e01b9180008080128f1163f88024082190b0010f0800408191110012a880140804cf10049008054080c3010001e8803c08160f70005e080340dd62800ba0802abb00369c80bc08016151de454817e0822a6b0004b080c20f97dc0006080009d37780080222ae04c009e023980002897ffb000f8c1bc4000ea08003f500930483060923e002be0943c39000014801c2e404c001e0b8a7000140a9aa800160800a6f05a564800c08003cb1a12ac80080342ec00281bf24c0078080004308000832c9f350032080e1ad0009b080401545900092080616f012a84803403b364000804a7f400340542dc00600360540036095520002408004a325e438804a1b3ddc001208074410006e080cc080a7930001e8803a0802813016be4805a080062b002d6081f2,
  0x1c26800f06ce6a802500804735002e6880080801d7502d838800c0801a6907b6b080540800d3f0012588064020a60009001c8000018186630008408004930565c880ba080017b0da7b48054b0c22c01801cc1c400381219cc0064080003513dd6c806e0800a13001bb882b6168c54003c08000e91178048002047bd0004e5f06e4006608618d300011880dc0800e214623f0802c0806e29002948804e0255c40132121dc800720f1ef4020407fa8400b801d4540008080018513c9b4801c080ce0b0011648002252bf000a2686f0c00760800745008ca0800204bd1c0042591cc800040801b6b0949b0800ca38fd8003c08c34001d40d29180246036d2c004a48315800040802d4d0065108060ce61f0037e0801697001b54812208007e1062590801c08003d1030228802a0897d0900009c80780800053148e248002,
  0x801093018440800a080b8670015fc805a08272e3000108804a080790100a89480160c3c7800560621ec006cad95ac000a0804be50029a0805c9eccf8001c085c5190000308098037000007c080050900ed1880c662328c0192080325d037d28815208013f900a1b48010080051b002ff480921337f0003c04fcd8003a0801ddb056c9482900a5d1c02f89ef7fc005a02c1c0003205d0dc00420800dfd02fd68807e94b59c005e08006f10660608014b937e8002e0800b51010e3c80623e7878000c081855f00064080161f941c005601ad68004619ee4c01ec3e7024003c080138b05571c8194adf4740028043c1400080809343006afc804e01e2f8001c98dab000aa440dc4014e4287c0002a02511c00141b29e4001e0801273219c98802e12af5c00e00c25ce100000481b408014990014dc8026,
  0x80014b08007610122d100240846d47000048800612267c0080081d6f30000c48034080050900387c80bc08064a3000acc80e21acb98006c0802b5505bb60820408001bb2270588002080a3f100215c805a080010106ee60802208006c504362c802c081609f0001348006c276c800365ccda405380809a0f002fac814a080a387003b28803615e484003208434570001d8800408008e1002610805007ecd0005a5eb95c000c08005b3c69f0480123f0760000a0800d5547d51c803e08001f30288b0801c08007c917b2d8805c0823ff9000b608130080017508694080200800059099200800c760a08002408006d9bd1ba08022083ea0500017480c80817ad3002534804204007800040801a8908ea4080800818b27001cc0807c08145430014e8801a082a12100008c806c0800ec30d7c748190080b82700060c8018080166d00116485b408068ed00149c806a05ab10000eaba4ec009402e6bc00d208000534084688032080022d01eeec8012,
  0x48b958003e0802615007934802a080417b00c86880ee0804c7f001dac801e0800abd0594608030080003d0ab540c03208135e900265c803a08021fb004098803c08040870209d0802c100003ba0e47880c608095b100422c802889f79c0086023590005e08021b3001f5c81a008001c1080029506341d01d204d2b00072175464013408010a51e3ed483ea028b10004008002c5005790802008001671af4508040178350003008024dd0008d08006aac82c000216d14000180600100022086bbc00060802add00d8c08006173bbc0030087581500015c803c0800209940d648072080e4a90002b88032080568d001114810291177002e206460c000608551a7000040800a15ad94008a0800755042a38803c02fca000025bbe14001cd54584000608018ad000d68805a0930b40042080092b0e1c60803cbe0c38001e0855d6300006c814006ea94003608001cd98e4808028,
  0x8000c10a0de8803e03efec001e0800fa7003910824c0801ec7000d4881c008063f50014e8802a038e140032100010d19be0080546efee80010080048b017fe88048080032908004d500a09900120800ffd02781c8032080b93900046080700695400096080e6f3004a94806c2569bc023cd7cf5400060a9820d000008806a080e68d0002c4801e0801073001b4880ba0803bff04c194801821dd3400cc2000007ac05b4807a1995380004053eb0001e080007f07b21c804a08008f50a7ce0804008000a70764a080922a424400240cb05401680830aeb000094832402e38400043fc84c0062080016100f7d0803c080041901db78808e01ce3c000893e73400280805cc900201c806e080245f002800800cad1f6804a4b635a00064080227f0009d8801885198800240801a1101fc20801e0800095069dd4803008003df0176f4803c08049e5000b64803c08011690ca9ec803c0803f0d0022a4802a,
  0x82b6630000c0804a08000bf0540dc804c0815da90031a4804a08031ff00b80080300882dd70000a080526c9d74002a0d9cc8003c08000bf0669f08198080010f11130080ce080025900736c816e1d3588019608007b53b289c80140de83c003003053c007e079dc8018c080139d008fc08264080267b0410d880101a2e48003e048e2c000425e6cc005008004cd65b1e4c004b7d4940018080037100dbfc80b4080102b00464480141216cc001c05454c006c08091450007748014080094f0077b481da82160000ca0800b6f5cc73c80c8080080f751aa481fe08005d5002f20801008019c70a26c0803608006fd0e19fc80ae080070904f458809c032ac0004e080092b0b6f34801a0a01b000ac08000d30605b8808a0b4a74031a2625b0001c0803e2f000438804a0806faf00086c80040803a1f0033fc807a01b238001e080017503a8f481f80812c9500199c803a42faf80030,
  0x52ced401ae0802f4503435080a80800fd300e6408228080da0900465081f808031ed019e0080d20962dbb00000c803008005f304d0f4800208003a1005ff8800608008231642ac808411ab2c002a49cd500018088e9750000e0800c0820d470006b8801e0800071050f8c801e83b67000365ddeac00220802cb7059fa081be08179e100089c80240cc7cc00300800d79208964801001e27c0050080006d080013d02fd4501080820a3b00016c80726a85180028080872b00e11880ec080534700b120816e08027e305c9ec806005c314000cc84be40016080183b010ec0803008000ad01ce6081020802291006504809e4e116001da081136b001f3c815a08490130000a8817c05d2c0000a097333b00000c800c080188f0c06fc800208003d149d5308016256c7400a4089f2f30000f480642efee400ea2800003905200c32a6dc9bc009808fbb25000034801208012310a66d8801eac34bc0016645c900018,
  0x8683a700003c802a08001eb08004c10076690078584808000823f078001808e0d7d0000388060043aa802620b034c000c604c7400080800449003e448258080133709d8dc823e0800233bb1cd080240801a050025f8800c08002ef059370800c08000c501dfb8810808206e100067880b00808fb3000328800a08092bf0023f4803820e57c0054d2a64c00b804bb64000e06e0b0002401aee8005aba73e4007208012d10010d08006083a2e300030480780801b4f0008ec81a808e9e69000024812e25c11802fe080102104fe0c80121c37b80042080219507827c803c080223906bab4801e0832c5f0000908038082c8450000a080344fcae80060055d8800e60cfd4c0052080169f144df882762de93400480804a39014d54801408003fd008a4c80240d0eac0018278f74002408006ad3ddaac802a08ebfd500005080180800017080078b09fc210024080010d080024b02b689001c0815dbd002ca0807a,
  0xd94d0000e08000a701bf04809c080042d053f2c801208000e90328d8803068481800c61083ac002a03077801ec27ff20019208191ad000a9480ae1a0f600034080001f1c9f08805a080dd1700012c806c080037100d1dc805606ad00000acbc8ec004a0800761741128802a45905c0022d7c64001b808053ff031390803636d69c005247d2400020080009d08000ad09e901002a0b7f9400400800cc735e5248024068d3c001e08040b100f5e880c2080e77f00209c810608000b38ad9c8817081bf98013c080079f0bd6c0803623e9ec00020824cd70003708058080009512e6a080ba1f0ee402ba0800ae5a186e8800c08227170008e080464b0b1c003807e784003408011590054e4800c08015c100ae54809208000531bee008052080036d08005950090b5000608000b30291f0802008b3d0001e4f969c006671d7b800d2037d3c001201d9c0000a,
  0x80881900a44c815808089ff0070c480300e6dbc004e08004ff080060d003c29002808007c90046c8802002f818001e309adc01a208bba8d000078803208005e7053fd4805a85a5700016082d287000084801208004cf08005db0041a1001808157870024f08012080300d0058ec8060252d5c002408024c50024fc80620361c000dc08044fb01af5881ca8e513401600804d6b0027b484260816b17000a98800e084aab90003c4801e020d70000498d378003208096d300133c800678fef8002808007eb002868807805704800720fbf340020a6da94001e2d7df8001008002ef28aa78808c0689c001423976440192184c68001a021994002208000ad4ecf60800860f2f000060248bc006a,
]

theorem S0 : RSFrame.seg 52065371000000 52065371997574 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514104400405115115144101145011554545145544155555145154555155554145545555155551541555545145145545145551145545545515115155101145555505155155144555515114145545555555155554545545555115555545555445155555545555515555554155555555555555555555555555555555555555555555555515555155555555555555555554555555555555555555555545555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555155555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065370991808 0x0 D0 7586 = true := by decide +kernel

theorem F : RSFrame.finOK 52065371000000 52065372000000 52065371997574 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514104400405115115144101145011554545145544155555145154555155554145545555155551541555545145145545145551145545545515115155101145555505155155144555515114145545555555155554545545555115555545555445155555545555515555554155555555555555555555555555555555555555555555555515555155555555555555555554555555555555555555555545555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555155555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065371 * 1000000 ≤ n → n < 52065372 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065371000000 52065370991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065371 <= b) (hhi : b < 52065372) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065371 52065372 RSData.cov b hb hlo hhi
