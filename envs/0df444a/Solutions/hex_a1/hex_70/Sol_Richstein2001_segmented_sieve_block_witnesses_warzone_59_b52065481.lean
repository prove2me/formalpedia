-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065481
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:00.582393+00:00
-- url     : https://prove2.me/submissions/bb528787-b330-4540-a916-78d98c1ef85d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065481. Every even n in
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
  0x1c94d8000a08002f9023ebc801a0800b15023000801c1e763800020801ae3008584803608043ed000a48802208005b3016d7c80508a949c002e0806ae1008c5880860521ec00b862ac84047a080052f00d00880020800119010f7c800c0801f4b009eec80480c2a94002e080228503d0e0802008018d1025720809408653bd00007880023197e4001c3a79c4000801aaac00040a50cc001a0800b5d06f6b080100800313025a10805008018130513d0800a08024c50007d480920800c8348a9b8801e080187f0393dc804e8a7d600036081d34b00077c800a08207550001208038081d2cf0006d0806a080002941ae1c80380803b2d0152848030080083f05606c800c0801d210085ac8078083935300051480640c45cc0054301644000e0801475009bf88048061be8004608002b33676448002080ac37000998801e08001993017b4802a098308002402e7c000660801fa50034dc802408002bd01669c961a,
  0x3bfc44009c977534000c72791c02560800dc9003e5880aa0800097080009d5d37850226366528005c0800101021fd08028080b01b00048082f408002cf006df8814011df5800160820dc10000b480629b8f880054080821f0005808084254db800063029ec009a1e9618002c080232f00da6080100803cc703e6408024043788005a2d819c000e080065b01a948804c089c100036bf829c0128093bd40162d3e07001000800167015f9080500800e2726a2f082940800ab500d4f882020f7cbc0080080029301b46c800c080f2bd0002148058026d840042080064102d678801408009f712fd3080047318c800c60810da7000a148002080475d0101788028117198008008002a508144880b2080118d00522c8032ae4120015003740000880802e370a05f080903281d000860f133c0304050e740030063a14007e0800eed3dfb60808c,
  0xab2d2c000a08050b700fc3080200828363000b3080a808005930127a08360052ca0004690c45c00360800ad900eef88018080011917182880260803091005a148256080013902bb00800c0800283194bc8804e05f7cc00f6080c1c3000360828a084e23f00025c80ae080f4a300013080180800257700fc0803408000530800161063dc9007e0800e8701c5848014080285100184c800a0e2fe0001401a1f800340686d0001e072da4001208006d9006bd080623d9f6c00dc081c7d1001b2482f008003f102ef5480280834e410000b48122080254b0c5440804e6f69d40022866e20006e09e3240060118a5c000402c694000631521000ec08194db001058839c1c29a00046080ed2f0002c48048080008b0f88a4802c15f014005e0805bc9000c90804208078850081cc80300800a85040a7c803e11939000b412df5800b208001f301140c80a2706500004e230b440020,
  0x8001af153da4800208000670419788018150968007c167cd0008a08001150175d4808408032d1000bdc801a01a24000100801615195c60800808192110008b080a80805713000640801201ad14007c08001a507316480060f9228001809e32800440800a938085e0805808224a5000510805417d198001e08046d5001314804408003cb16e6bc81e404c8fc031203aea8026a081aadf0000fc801a0801c2b000a30804e081d8430013848016039b58003c080325d079c50806808058ff004340802a0801feb001aa480340839ac007408009a9001abc809c0806a6900203c8006080004308000c5053ae900166b142c0006082b87d0004e0805609344c00180b4e5c00180210ec001c7ee58c00bc08013bb20353481b02173fc025c233ed4001a080017f080026900c8c9002a080042700cd24802e080380b00166880904d12e8000208265fd0000948046084ca7b0001388008521e480012,
  0x8009430052408046080fc3700078c803e081b90d0006688030080205f0007d8803c080018d08001af02392100040a870800e60804f25008ccc805208005cf404bc8803008bd287000018807a11fd34002208002c5007470801e099d7400180800e8f00984c8066080758b000378801408099bf0001d0803608042b5000d4c805a08002a50173b0806a3146ac02e83879cc013202f568022208fe2f100003c8302194380003a43539c000c063ccc008473e7440020080013705d9a4802403974c000c6712c400160804bd9000c6080180d8e70000c023118008425e990007a080038f0041748024081092b00355c802a0800049032840802a08006b910821480184d356c001809fb7400123a4fa8019219647402400802f7501236482b873780400100800dd30070bc8020db370c002e080b93b000d68807208000bf0920c4800606e50800061f41e40030,
  0x27c3c01260800239012f3081b808001c10111a0804211a19c0010a332fc00725334a800122021340066080588d02c6b8811c080044500be3081e6088311100001c81960800ce3002aa881080800665015d08802c77a4f00034080141b33db78800e58626400062fe180001c0805ebb01e37880240800b1132a90080140801bef00473880540800fd3001850807c08000fb0694988026b19b44008408d3ac02da080033b87ca5082ba08000ad3d5914801608016cf178050800608003b900768c80c08c51040044030c440006080211301cc90802e97bbac0014022aec0244aa22240008360f64009008009eb00f1b4813849d264000a080006b08000fb0de27100720800fad001c2c800e1c86b0007e0800a670028f4807c01bf54000c08061b500039c80180802c23002424801e081ac470015d880327e74cc00363b985800c0080010d0ede0880364365ec001e,
  0x8031730006e4804a080947b002398832e0da25c004e08012df001a40803e04e36401560803127001a48800412555000020842f5f0001f480d016bfb400aa04e51802440800959003810801e069f54000e12fc58008ec3144c0030080a5a900759c800808055630002bc801e08341270000508028080001d61f9e0803c06b8c800360800727abcdec80364dca90000c08011ef008598800227c05c00700800089080062b01e00d00500800c7700298c800608043eb0024b88028095e98000e0988ecf00001c8006024770003c0802ed3004e98800a0b1a44044c080040f009e0c823a220628003008005bf006a58801003b3e8009208006bb002c74807208d710001e04b10c0046058e1800300800fa70193688014080071f8fa9408016080f72d003054802408004bd61e48c800c081b9bb00020480a808001395118b4805a27d710004408058550007b8808208141f50006b48024,
  0x80094d44d174807e15c558002423a8a000067abc8c00140800277008e9480400257f400065a816000a2080e1bb00114c80240800269045f84802008cb98d0000648064caec0c00500803cb5000604805a093830d000028802808028ed073398800c08044c90012f080120800c5f00f0b4801403ad54000c8fbdfc00160801e9500468080140805c8700044880240d949000300964900054080f2ef000178800a0800b8933e45480240801f7b001d348048139d7c009e08855eb00002082220c7a83f00000483780803235007144810ec0379001ba0801327002244824e080092b07fb808022ca11b4000eb44120000a0753e40006085500002a02c4fc000e0822f49000170803603b05c006a33efd00008080090708e340802e15c99c0018052d9400300810d3f000384801264ac10002001b7100034354ca8002408153af0000c080ba,
  0x7c20c402040630940006080afab001900800c0802a65017108804c0eeef0000c080018500bdd8812e081097f0023ec8048096a1df00001c804c02f3dc006801cc84051c080b6e3000db4800608159b30004a08004cbdd98011a08022db005f04801202acc00012629634002c08895070000348004080127300d1dc805c09a7cc00820800a9f6a3b00812c080040931657880a20803e63009354803808029110044cc801e07be6800d6083a7fb0001d480ec08032cf001d2c80600802e7f007e4c8012592c30001637bb34002c085537b00003480660802c41086b00807c3eeb4800b4080061f2a3f608054081fd210002b8809c08016090018c0802408016d300b5688032039044000436891c0056081280b0006e0811ab892c402dc0f168400060800c07009e4883f0624f28001008278590005888012352a04000808000ef01c5d480a008002090283d48018080118300e3f48030,
  0xb88e60000a08002ab0444cc80ba0800f47009b2880c20802a0100277c80100806e15000a8c84b20820bbd000070801e08014e70ad08c800c09dfc4001e0829f2f00010080ba0802065000a3c80ca08002231766888084054f300014ac493800460808eab0020f4800606d290002c09c947d000008806c08001eb0e93008010080019902c9a08002c6247400a0080262700cfe4812e08c9ef90000408070096ba0029008000250d444080340800509324738803204f80403b2080138100a17082fa0801f67016ecc803608010f349b21080260817bbd002584800c047884001215cc980012080002908000a7238afd003608259550000b880100800b8d0028c880c20523c4001c080035b0800449013a650002080b1b3001708800476daf000060232ec00720324c00002503a5c0018104d2c001808031f702515480040824e83000684800808cbbdb00001480ee2d11b80020080048b00980880040801b41002be08086,
  0x49ee0c003a5025a801da1bfbc4005a08090c10006008050080008b15d820805a02401c0054291dc4002a0afa5000660804025007fc4801e080c5a7000148800c080bbf9000950802408002330a8f98810cc8caf0003c048018002a0800a6f005b2c8054081a857001bcc8042081afcf0012488050080059f00f668802808004a3044b38804a9b0f740006080064d002ff8809a4a4c9c007402eff400a00801e49015edc84587e410c029a484948001616efcc007a08062db010fa880640804ed1001380803878157000c408564d100019880740800fb301d1a0801207069400420800eb70054f88010419448003e188b040076087fabf0000f0802c0806f79000868807608000df03f114802a0802fb300efb8806c08262c900060080080800abdc8c350808e081614700033c80440806cfd013844815418ea84000c0816889000174801e08000954b09f080060803d6f0081fc8092,
  0x802e8500a56c800e081d41f000290801066f81000740800dd30055488096177fac00040800b8d00ffe4801e0361f8005a0800cb3012f5480180800151080038f00e545003207a09000103fbd90002a01c5fc002caaf0540024080336b0860ec805205233800120800dbd005a3c8002032ef0002a081357d0003f48096080041b6b983080222cfd9c000e2961b00016080015bab7ddc80aa02aaf0011808020ed0dc020813e12a7f4043e0803dbb001f3880e6080c8390030148016080137b00357080181ddc0000440800fa106afe880de7ae00c01bc0404bc00ac080009d2318c480266510a000220a281c00624f5da8002a0d12e4000c02f39c000a071358000608071f500102c80c808058d5002864806c40d234008408003e500e07480e809472a700000c80487772f4038404488c01401b532c001c034b3c0050,
  0x98c84d00001c80040807a9b0023f4801e08000c7080018d1381e10006080067f9e1bc480540802a8902c96480082d5e240256086bcdb000030804a080166f0228dc80a2c207c8000408000b508000df0b0611005005653000040810b13002da880960802d1d0a8834821e239900043e08101bd0000dc805e11a798000e08cfeb100001c8028081a8cf00159c802013ff9c000a08000950800259031a89004e0800b9b01e264800604bc60002c0800059192368802a6c5b2400820800a31004fb0814c1b6b78001c08029ab092d60803c080074b029ec8802610355c00480808c8100175c80ac08002691ef5f4813e0800859009768802008065f3000b78800635b19c002403949c002808035bf0029dc804408018770250ac802e08000431c035080e670794405f40800be94de27480160931a6b0000308050052d3000220801b3b02a99c80181e2a84012e08004d5003fa0800a14702400620802ee700b668801c080032900f8708012,
  0x840639000194805a66f088006c91cab0003008394b1000050800c08103ed0056f8809c0806f530063e082808e3f20046e080335b0149348042080010f08001cf00f481001e08020290879e4801408032ed00065c800408135a90007ec801402873c00661fc4e0007808001b100b4b0804c080164500ecb880860807577009a54809c0806593004484800a08000530f2940800e10807c003699f6f800180826add0000b88052b1684c010a1dcd100028156a80000e08022bd00494c805e080872f004b4881ce0cf0e4002c0819b9100086c837e45df28001e08005bf8f94ac8046080189b007a10800208009231f60e4807805ebdc00180bdebc00240b6134003405b34400065d6390000c02ce9800200801d87056408800c08001d308001e7029921000408e1b0f000018814a08019ab01635c80020800f59074900800c0805fcf0077a8816e2ad6dc0004048b94000859674400a8,
  0x803bd7001b7880e01c6838021008005115430f8824612d3fc00601e3a4c0052080cde5000258802c8553800018080095f0083b0802208006ad451eb4805a28ab98000c0802f0b0036c0801e080092301c014806241324000120373fc00461c2690003c03f8b8000c565b00000608000b312729c802008023ef02ba5c800408033fd02d45c8018080229f098994802a08030df01795880ea080484700093c87029441f0002a0801835004614800c0802e7900cc3c802409cee6b00000c800208004d5018998805a03f05c003a0a6470010e0800329249444802a097e00002c047728004c08003fd080047f00c031000e08043390003f48010080883d0001a4802a80808000380847227000070804208a2bc0024080973900017c80480b6a74003c08022db06f47c812a0800335be81388194020a40005a081534d0000ac802803468c001a1b131800041912800032,
  0x100000d080001725aa31001e080035902dbf480140800a810342c4808253f778003e08005c92d30bc80120811a73000208801239e584000a025bf0003c080571f001c3880200801087014cf88036080058f0122ec801008001fd1a40b4803008029690005c480480816f39000654805a081f69d000f788078081a16d0006188078080016f219288806e0811359002a44800a08037df00a758801e080109103eea4804808001150178ec8050097528f00001c803a080109d00214880f20400b4031c0801f1b018b4c802403a554008c7ac5cc002808022b701454483966d5840003008232c90001e0802634788400160819697001d88802c0804955000490802808017330024c0802c5f736800900803577002948806c021d9000ea01a314001e082272d0000e08088080e6570011d0800e1e956c0010082211b000a8c8008163d2c00700851f1900003c805408016970803ac802608010f10829d0802e1ec48c001a0800ffd13a720807c,
  0x367bc006c080075109abb4807208037f1007ef0801a0be24400280f120c000e7c67f000280807f150072c0802c0a0b08005a0840def000094806a02466002de704d0403e208064490008a0815c080017b01114880080841ff900035880e20815a910018b48032033cd0002808008bd2dcae0806803f4f000220a938c001a087deff000038806608467ef000104801e08018fd038590803c113d9800180803c11000cb88024080568d0004608030080b0bf00020080160815b330001a480b408000710931d4803c036894002a081c463000ae0801a0802fdd0288ec807c0802d4300a76480661ef0a8001a0800ac105233c810c080230b007f7480480800347005fdc800e16ba9000282b5ae0003c84ac9800320800c610109ac848c159c8c002e0be29004e2080071305e8ac803a09c0289000018800c080793f001bc0800e057434005e06bb680024080017b080021d016ce10048,
  0x803acd00073c801e17b5d0001e0800a9921f92c809a08158050002a080020802dc501e17c803c080026b00f10480541ab2dc00280800ffb019524804e482670001e279e040020a099dc005e08000ad46da1880600811fab00121883c0080044500448882de0deb2c0070080ae490022ec802c423b6c001c080047f0ec064802008008713d157c800603b7e0000a2b166401fe08005ad027510803008001df0d97d080320be63c001e091b700084066c8800220802a9d01b264801e6221e80026861a1c003a08000491aec088012257d3c002008002ab0247ac803cb8108c0004080e377001164819a05179000221e5574007401a0d402f49844b402d01c1d1c0082a91c58002a080068317241c8042080c13700066080663f942c0002045d9000d80801091133de080360800c25516b54800a080ff1d000a20803c028308001e,
  0x80586d009ed880060800f4d058cc481300801d41014bbc801408bdc230000a4809608004090091a8804208a5b6b000034813608009f7004788842c080075101d8e0822e080115f0013ec813e08012b3037b78800e091c0400240805e730104748016080215f0086888014299d700028080010d25800080262fad7c00189faa54001c1c14fc000e191830001e7f105400040804e2b0056948002080545f00809880300809ac3001b388048197fa800280c7a8800141ce080003a08002e7036cfc80c0d684a4001e1bbd9002840800a7b0027e8801e08000a708007db01d03d005a028d380024078050001c080002f2ffd48800608008a5064be4801e083398b00009080380800407015c2080540800eb1022918801e0837b7f00032c80361129f0066408001bbacd41880d80800b290b75e880080800bcb7031c880060800cfb01e91c801008449830000b48018080074f0603e48006080007108002dd150ea1001402e9780036,
  0x75a440008d5c54400280836d4f0004d4802c29a2cc002e08000f108004270350a10042038f4c00241e8f3400085b6bf40018194134003c0800cb5022d0c80064fa090001608000a7059844806c08001a311da2c808608339e9000800802411e588008e081a6810001a4802008007cf11dbec800c85175c007e2872d8002a080107300464c803a080a907000780800e34d2b4009c0244dc01020800565018e78811a081dfe100008c85700804faf001c4c804659191800260b6bac00280802d650032dc801e08008c3126c9080180801c8b050e80806008001af0201c080f0105360009e080cce500025480040800061074b14803008015c101dde4800c074dcc00064f081800480800869006a68802a080058100315c80500b02b4002e0800edb00514881740804fff0022b080980597a000060dd36c000a080065b004800800c08320b70005288032d0127c004e,
  0x905e800420802831000b04800208500f3000070801e080671f00495480701c11e401d68d13a8000a08df0c006c1456440002080025f006ad880a8adad78000a12ed6c001a90f580000cb5c4f80082080088301395c801898166c0038080021d0c1d2c803c302b7c00462f79c000840346c8057603d4640054080440b00528c80ce080011902d758805e0212c4001803696c001a0800e21002f9880240801d63001d608012080135d092df480240801b5902392c805e0806ee300e3e8833605a294000e08000df080014b024911001c980bc800440800175025df0800c080da1d003328802a089f919000044804604294800c6080b7a900039c8026282260004605bdc4005a080062307d0a0800891efd00018082ecbd000560808a080738d0009c4800c3e7d04000c0801505000a9c806422bccc032aac98000576080112d05946c8030,
  0x80243d014af0801e080183b000bf4810401d18c00160801ea101e7e0808c080a9d900258881c008809a7000078800eb2a92c006a06baa8003c01ed2002ca950e2c02940802b97002d0c80d2081306d0000c08018080002907aaf0800e08023c500fd5480121e5410007608187c3000e7c800208012cd1135a080540800f17009d4880c608970930000ec806a08012b901cf088050080059f40992880420800c83008c5c80a801f19c000a1b62d0014001b290002a080343700ad2c809002482c0004080074f01b654800621136800680ea938003c04c60000880334b0006e0800935496d14806413a34c0032080010d012b4881301e18a8005c08097b100c47080220800b15029de4805c079fcc005e080ab190002e8804e048f0c04760981b003300801a11000cd0801c081016b0007c8805608008ad2a02cc800608024670017c080580ed270008406e0280018,
  0x1aabc02ec06bdb40018080ba29000f6c80140a73740024025f9400280800c5b0220ec80480805c390002f4819a137150000a080a001002cf4800c0802d9d01029c805a053fd0001acc124400de0f6dc002a4080115f0015d88048080438d0006188066081f2a900080480620805441002828806c0dd500000c0573c800340800191040f80803e01ea0c01ae0800337129078815808020c3013f58807208001a563c35c81b60c9ce8002808041930403088014080044528d4d080340800dab0c50e880c008013d90ab0d8835c08001b79cf65080400801df9034a708048080001f179580c01405ffc800820e400c000e081ac29000548804e08006cd363afc80060800511078010800a27558c00c0080110b000f3c80540806f2f000b1c802c40465400420a475800220878fe300018c80360279180048403ab800b008060bf002cd8801c977b20003e182f54000a,
  0x3eb16c003008037c90004248030080856d00031c8028085af2b00006c805c0916cc00180807bd3000224800a0802c39000900803c080247d00064880240800c410ea9c08002080ff070001ac802808013371e1b548056342640008208008e9044b5c8032080019903bb48802e08011a701a1cc80262fecd0015008004812acfd0849e08037d5001b44808208063670026708008080035f007f40808808003fb16dc7080268054b4007e06351800ba06f6ec00c60f1c58003c679910004c598608007e10cdac00443b1b240100080920300078c80382b50c4000ad22e500012080775d00ab9c800cb3d4d40036025248001808001cf04f0f8800c0800649ba6de0800e0801147000d64809a082341d000db0802a0333e40024831c24001e080007103c7f8805a02ed4c003c180000585ae448012080051b004e1880060801f850d08e4807e080069d466c20804a2fe2c40198,
  0x28cb8000a08028d909b04c80060801d6300dcf8800c12eee0003208007270163dc808e080091d08076080f804a8d000cc0d3c2800f67fa59400f008000c52450548228154cf4004c6f356400325f0e00000408002830cd8188006080843b001b9c80c008001cd08003f100a10500b60800f433f470084f80803379023ab08058080159b11766080200801faf000ce0801c0800d79002c2880446928a000640801d9f0261d8800808584690000e88004043380004219467c0066080c5c3000a50800230605c0028080179b032214800c0800425060924801e035e98006c08ab9170000908006080059901224c808408071ad000294803c10000250735b4805008005e70800647005f3d003c0807d8f00094c805e08012af3517b0801e2cadd40072070f500042080002b080002f089c65005601ae00067c1d5b78003c81e9d00014080327503a8688106194c640212081112900074880100bcd780086,
  0x80022300b8088020082ca80036059a6400b2081825100049880bc3fb51001c02851b0005c054d58002208005cf003564810a3ae760000c01e53800160800b2900537c817c2ef124008a0806251000fd08462961364000a080092300244880140a6a3000780768a000044e14b8000602f964004e32913000380804513000700800c0800c255f9498800408001eb07a2e0804e0801f4b0010748008a1c0fc009a08001af037b0080440f434801780ecc88000e0801ec100075482a00813fff0005cc80105ab964004808008330eaaa48008072a9c00be12b3d001400813c2100041081022767ac00240823ccf00014c80223f942000540800641a394e8807e083856f0001bc802a08710f5000078809e067c6c00666410e000fa15fb1c0194090b16d00001c800419e87c00ae0804b0d0106e080c00800f4d0c87608044,
  0x8054e90232d881b40800d012f670080320834d510003ac801e048da0002a08000e909974c804c08013d9008934800e06078800b4080029510039080120802395000d34804608003054fc2c080de081d66f000c54821c10f35c01b0080b1790068dc82b208006d303a5d880a822d08800120802bf9007ddc8002038170001c0814629000258805c080629b000b60803008016af1043c0802a037afc000601bc20001e080141b0063a4805201e780001e0800d8d0bb56c80aa1328b0001218b47c00d886390c004608000e9c00bd08006081c001000564803e080092f0e80b8804601b5340128a0f5340084286144030c080019900a15480640825a63000f3c8072080121d0310208018080023b006510806808056830006a08348080ccd10003d080061c1b1c000c94d144006412f96c000208244d3000ee080584dbc500054464e08000608663ef00003c80ea082a5b30008588018,
  0x89b59f000048801201eaa400263c9308002a2c579c008e0800581025548813e15897c000608099490021008042daefec0176022c30017e0807a9300092484f808018c10626ac80622db72000480949aaf000010805201a1b400120c7548002608004cf01131480640800fad0051cc80aa0800e7530bf60800c05b808001008f54d90000188038133658003601d0cc00a2077a88002a0808293000814801208015c109e2f080186d8be0002203390c0032c5e858002208206e10013bc800c080003d2abab48090080ce7d000f8481440805b0f0003e4804e080035b005f2882340801a3f0014d08030080364f0117f0811008009e302b79085084dbda000240808d2900c0d8804202c91c0032033610000a15da1c004e108900001a081f2bf0008ec800c0800a2100422c802807c68c004808000612ad2fc801a080051b006b208066359f440036,
  0x80669700305c809a081a8ff00024080420801df903dcd48036027b7000a408da51f00003881ea080010d0482ac81261cbe88019203c15c04466060b8002408004cf080057700335100060800449bb1c14801c0800bdd0578f4801e08015bb000bd0800e0804fdb00147480285b94040014095b0c000a6cf498003031a8080098cde60800de0800329018b0c807808007b5003c4c8004080052702129480180810cd3004f44803208023090cec308064080f607004d8880080c32a8003008007092abdf8819c08001156f1080817c080080f106918805e6a0fbc008c0810b2f0007f481147d2e7c0576083f653000560800a080db4300024c80061f87800054080152900c3d88014082bb2b0005908004095fa2d000018800c027f300026032b4c013809cafc00100801357356cf48096d232280012080006108001511e3f3d000e283f2800100802159000d68800205f62c001c1e58a40042,
  0x805297000b00800a69401400e66fe8a002280804a8f023e1083000b5b10000a5e69bc002a080018d08001b702fd7900780edfa8008c0803b59003b608004064788003808001f3037f28805408013f9000f40802e080020b15cbc4809e0800e5d0c3a588084085c3c90000a08012055ef4004c091f5c003c1410fc001208001011d09588038054ea8002e0800977004d3480060815ea70011d080180426c00018081325b001cb080366a062c014c972f1400ba01f3d8000498ae700522080102100180c8072080247f02cdd8802608b9fc003008008bd44bd5c802e84ff6000ba2fb32c0036b575800008024250016608009073cea24800e08016eb0365f880223da75400380ee06c003c01d29c005a0800209b95c4880f00804b6502141880aeb8811c000608079ab00aa608010080015d02ea40801808000a70272108074071818005a,
  0x802af1003cbc800a08002a10482e880b002d268001c080a283000210804213998c0054080021d00c39c8074205394005407e09400fc2a7aa406ac16b9cc0014080fe1d00056c8058080015d027984801408c384000c03615400060800815001b408070080032b225f608066064bb4002408000610b4b1c802a78acf8000c081d6e7000a20800c087ec3b0001088080080d1bd0003088084031840001808002cf4da41080ae031e74001216cf10005e0877a4001808032b30009cc816e23d2b800600800191047dd884146ea7e00242080385301571c80b42949f4000615c62800640499200032081862500086c806608025f9021a70805a2c953400400b16b40024081916900030c804408019a9036f1480820800a39b4c0d8805a709ee4003e0800e7100e8a8800c0cf820003408063ef0002b8804a8221e4000408000fb00f5c480ce,
  0x800e1d00420c803802e9c400060c3c50000a033bac005a08022e10018a8800e0e1ff400522487180012c0a1dc002a080553d0002d080366b0394001e080af2700097880086c41380006083142900016480180d59c4002a08009ad008338804e0800293006c44801008035a1023f1c802c03e414002817ddbc00241a7654000c0800c07046f14804808020ff00086480c00a706df00000c801e080017b5dca9880501215680022080057717144481b069c594021e0a4b48008e082f95f0001bc832008002f908003a900774500c408005fb01575c80cc08d24c00543dbce4000208006550043d0809a0800b2d016be4801e080ec5d001440801a01bdb4001808013c3002654809a08009a302a9a880960807ba10132e4803e08024dd013d80803c0801345016cd880400800119527778806865a848002a0807ebb01066c805408007ed3a3804807c083f3cb000594800208020890042408012,
  0x80083f010f8c802c0802c5700269c803408024af0094bc802c26b15c005408091f300259c80121c0660005805a45000060800a1305429480245d465c004e08000491998008048080022302eef0803c0825cfd000258801802bf38005408a893d000060802c080095532ea188094148b60003e080b327009c3487d8082eca900021c802c55e4f4001c080b2fd001f1480c8047ee400100dbf6c00ea316f20000c08004cf015c18803808c48f50000288094ac11f0000e080116f1f9094804e5334c8001e2200c4008a035e88000608032cf00649c801c0802c81049e548012097a400012dbcd2c002ca7a7b4002ecb57e80068025d18000c080006d08002f513508100761245840038080146f00c434802e0800f4f01ccf8805004a048005808002697d7df88060083216500010880a4080129704bef0828208004c70221d48696080306702e040808e0800923005cf4803c,
  0x11f6e800d4080135d02e61081360801efd00acec83360800dd31756c880240784b0000e5e6e14000608005db092b58800a08f214008a08032ed0013e08002b42bac000408932b100002480320814ac100025080462be27c0006080f5b100016880080ae27800641a334000660231540020080e6950009f4805808002a501acac802c9b213c004208001fd01b0f8803a10b5dc0068080045d003424810208021e5021ca0805407d678003c0d6fc005a616d71c01ec08079cd00239c801c0b89d4005a0800257082f508018080020b89868080300821a63000120803c0999ac50000188020534098001c0802a0103d9b0806c027b28001e08001c9080029500812500900800de5085d348038719b0c0016353160001e080ebfd001704805a3588f0002a08042d30216e4801e0801a93024de080120c666c004e080e22b002b20800248ba8c000cac0ff40040,
  0x8000c5080010d1b550d008808145f9000f84804e0801ead009e40804e024c84001e080025f07b40880260884c8b00002c80184af75c0006914aa00060922360005877cfd0001e0791dc0002080260f000b50804c08010795141b8801803322800260bccf41000004803c0800065080007f04582d000c5a383c001c0800c6d018e94801e0802b7b0033a8807a01b89c006a08000f101e0f0804808005ab05e5c0803c0d2fa8006008000b5a2883881b80802fe7008b188090c88828020a0807f6d0001dc83fa08001cdd7673080080800905017a20801608015172ccd0c8080049a840076069fa8000c0828e2f0000f080fe03595c0042083bd8b0001908036034c7c0046588b8800120800095143ae480aa01b5c0004609705c300000c804e08001b10de1988026060fc4001608000fb080013d3355e100020804d6500070c803404731c02e2d587900128080025700f7a0802e0476640006,
  0x803f65004e08808808000b53133c8804e23820c000208012c1001f1880187dbe0800400dc128009807bf9800183ac10800a8082fd2b0003b8808a083fb9900010481ea0800269dbc90080320805fcf00035c800a063b2800488e67b80042141024003c08028d5000bc4806e08004690108e08060199720068e08128ff00237c809808002bd0316fc80041b5fc40006855f000038059150001202cd7c001812ec8400580800641005d0c804e033ff0000e23606c006c0ac06c0096080735b0005508016069e04005602919800780251780052084b0c700030c800c2749140032080007f0a0fb8801c0adf700008080c89500022080d6125e8c006008020c30012b4801e08000672a20e8802408036d101539080504e8e70001c08143d70005b88012080d7bd00099c809e08e78b1000038840c180000d451f2083ba0e26140140,
  0x81774f0001ec80425f6d90000e26c06c00060801c55037048800408018b90117c0803e080961f0027d480727d9c2002649b0f7800f4080065b52d6d081be0803b9f06ab94806c080215f002cbc801008410d100009c81e8080232900683c811a0a5880b00000880b804108800480803383003d68802ad0fca400060814687000918801a0bd44c0010081fa2d000564800802dc8c00343b0c7c0044052e640004064e3c00a20227880150080036daeba788036085eacf00015c801403b66c00580b8c7401100cdf54010829fb2402a4080006d08001f738efa5001a080042501a068808a08054a900cb448042080188f013130805808006d320b4a0803857e6b0005e16c5e400ba20e440005c32958800fa08002e71c2564800c08016192cbf2c800c0804ce700903c802c093a3db00001c805a0801ca50040788192080bbf700085c80dc11f094003c080009d061ddc8086,
  0x269cac01aa0802351022368838a121b24001e6eaaf8001a08013070b14cc80120800377007d60809608107990016ac809c0245fc003c03c6ec0036035b18000a1000463003ce4800c08018b3004bb48002081dd6b0009f8803c080a74d00787080a80be1e000820802d3b003e1c81860808a49000a50806808002a501b10080240804e3d01b6e8800a03c30c00b6163828005a22cb4c002809ea6c006e08fe0b3000058805854e598010231a76c015608090370124f88008080125f0b32d880240809e530022a0804e0800683004654808808001f311d3cc80780804c9300c3cc8042438d80036e5fa04400480800977001c3c807e080c0310005c8800c12a400001e25e9bc00b404e8440058a7dce400204789240034080029300fbac80680806fd3002a748018080052f0d3b14806a5104b000740a7ee800e20b1e04001277ade00036,
  0x5f28c006617517001bc5fc538030e0800d55003ebc80fa94e5580018080062f021c48806208015650094948006080127d259f788024080009d01ba4080720800125012dfc80043ba1ec0030d4ae7c000e0801d5300a558801017f688000c2b15e00050080007f045b808006081d03b000194807e094028000408013af001a10807a48bad40028039d14009e08000a301f25080d20ea50c022631b90000180802a2f0464d080300805c1d001590805c080079d5f7ed881aa08bcc8300002c80d617074802420c623c03360b579d100000880062042bc000cd0dc840036114698002808001150320b88006634f5c002603fad0002208031430006b4801e0800bcb023c10804e080694901d6dc80120804c1b004170801a0baed8b0000048078082060b0000a4802e08008db70aa308440080028700ac70803c4712f8000a080377f00132c80422024400012,
  0x5699100068ce7860010808023ef01453080ac1115e800360dbcfc0254080041b05099c812a024e10007831ba20003808016bd038510804e0de214003a080051b012de08012080549100681c8072080023b074fe88014901d50003c0868e5b000218803a46907400140808d71004b14807608108f50053d08054a1b7e8012e08001c1015d0c803004fdb4006a0802c1700418880a4794e9002fa08004a305e4bc8004080a10b001134806e080b4c7000188800a04746c000203f98000b40800a6f2856b88288418198011a08027730261ec800a08001cd07fbc0803008000bf05706080320809a570003dc8022080a0bd002ef880080982e5b000028802a0803821010e1c80644a3cac009c08013df31df34800217ae30000c0da938006008ff20b000038800a10fd940038080a9430002cc8022080cc590056d0802ad53dec00a20833a250003a8803e08011ef239a4483a0,
  0x80075501bb70816a2a874c001c375a1400720801efd15df8080120801fd309f654803c0802fdb013be4803008047b100aa64804e2cf9b800509afa6800ac08008bd24ccf0833e0b020c0124088ba4100006c810a8934580072772eec001009884b50000248002081518d000910802216c794002c080dc9300179c8028080217300e964802c090b56f00004c801e02c7d0003401aa7800780803e77049a58827e080387100c7ac80e86a3c44001808037a3001f5c807402d46c00c40805f5701feb480de08000fb080016f03c0910044156e68001802c4b8007c160f200414083462100076880240802573003c90801e0800305c6d9a480140813e7d0016fc803c080079d162c5c804602fec8002014bbf8004808002830241d8801208193db00125c805e080e3fb00655880aa080833f0005e4805a0805da300593080c40800af1005b6880bc0854223000170820a0549340022080015d080018d1166e90024,
  0x23b00002209ed1e900000c800229f7e8007208000610a63b4803c01e64c00300800971114b748118080006118498c808a01e5280012080002f0d4514808c02dd94027c01fbac030c43d41c002408002a500c044802210aa6000a4076b28004c080017f08001d3009f01000608000df080010f00ff3d003c1176b4006614b110002408020110229c8800e09ab340240080732b019184804c083849700006c80120800a752f1a50800808005ab00be008046140dfc004e080253d0058f880480822625001068801e08002e30096b4804e267ab000f0080160f014fd0801e2097e4000e08004d533b228806c0800551021020846e6e57ec01bc26e61c002e080a4690002108032080315d01ff848028028d04000e0750e000100801d7d001140800e0800ffd0011148022080042d00cde080080802e7f001130800a080011918171c803c024054006e06b5a80162080139f04015c815a,
  0x1b5b80072080759d000da48044084891100008c80c001abac00346a98e4000e137278000c088e3330000a080280801709003570807a031f0c001005b32c0020d0fa8400161c8cf0005a01f38c0132152d78018c08001b11b1da0800e060a1c000c080526102600c807804711c003008000e30262ac803608059210041b080600838105000070802e0800af1075d44806201e8f00006080023b2af4348046590e68007808021dd00c5e8800208000e903604c80520801ab100ace080600f462001943f4168023208018eb050a0c80782eb024000e02e8980172ada77401580800f430033c4801618397800300800ce3010998809e08009fd07aabc807c0425dc00c61ec8e8006c0e943000500613f00022c91dac002c080363706a8d48018080d29d00122c806a303ed0008cc1619800420801c8116085c805a,
  0x1a3dc00861fe658007e080289f0cd0ac8174336fbc0004080249b002a3c8042024f18003c6bc1f0004408002330800493011219000c08004fd03dbd0801208005f300c704807c04e51c001e139e780204080ebb1003090852e08021b301bf9c806c295e540012080009705b2488018081b947000108800808017bf02fd68806603605c0040081997b00165c80980832dcd00035c80160862e3900027080501f5050004208005fb00ea1480540803bad008e548030081ddbb0001cc80940802ec1000fcc8050080b2630002748004080222b01ac7c80260289880084080615b00bd40805a343ed400a2080c70d0001d88004166ec0002c080051100d378806c731bd0019c080f475001bd8815e04bc8c000c180ee4004208007cf021e8080301fc1e00036ccfa94052e08013930038a8802e20a66c000628000052eb1b0c018080007f08002d70363c100a4026ed80016073e9c0012,
  0x3bac00054025ae8007405a310004208000250bccb48082080a1c5000ac881b20804be30003748024084a11d0000648022037c3800620800b9300d7e481c202ea30031e08000a34446d4803a0ca74000200800fa3146680805a07db040016153960001a02131400c40800dab00ca5c806c0bd84c0006080015b080063d00c00100960802f510405fc805480355c003c0801609157f2c801e01bfd80006d1f0dc001a277598001c070b00004808017770035108012083a4410000848020251c2c000408000970f5e14803241aca000e8021cf00390080ff71000bd08014392378057622ed54006c080127102110c80600c94d8f000004800408044a1000b34802a0801aff0008e880180802635011ce8805666bdf40022bd4308004a02aca4000408004c70b6e8c80020917c8002e0800a7503177c802aa266a800385204380082,
  0x8038b7012b608126080a0f3001654801001dc0400080b815c000408013eb000fcc80a22260380008b26988000a08009ef0020ac804e053ef8009e094b1c300001c8004080007108000e5da83a5001a086fb63000020800a088dd3f00006c802408003a10dd5ec81641d5c54009022951c003c0822e5b00010c8478089d0c000c0b91540012c8fad8001e0812c490017c4820a08004e14e973880b60251a4005808010f10222548014028a1400520800e5d043e0080800a2d0000160800949003c0c800c08009fd0037ec8006080d427004bf080440800be105c70882325dfad4008c0801a7b0173cc801808001cd08003130112dd00301ba0240012434ab8015424531000c80800a1f01a540803a8f1474003608001670341a0805003074000ca04998c00bc05249c007008007f7022f2c80ae0800053080011b03ddb900241c62f000061b1e6c005c651a340016,
  0xb78d30001a3ad534024009444e500002c80300801445355fcc800c028cb4004605a828000804826800a214d24400100377940048080cf79006084800c0800a39046d048054080008b01d8d480360818041000468800c3c30f000062045f4012087d77c00b008018770016f481a22ec08001820806a37005aa4804602e5f000140800e2109b2e8801001d7a8001a0cbb2400641ddd14001e0f78f0018e0528f40004080067f041db480608db7cc00f00802f4100171c827202c63800ba0800f0b35f0fc805414b0c4001e0886d5b0000d08010080529300195080360544bc002c36896c01120fd308002608ec4b300001480906f136c008201f69802ae08001a5043a6c801628dfd000d408dae800120251bc0064080040731cf14803c080e7dd0001448042d8f06000960800ddb292194834a,
  0x801c5506b25c809008006172727e4800c0800b5d00fa44807e084413b0002588068080017b045c5880101fdbc8004a15b974000a4f8de00018080fde5004c50805c050fc8000a0800301066b3480de08005ab005ef880bc03a75000a2045b740028bfd41400422eb258003208050b7000cdc80228c6250001e0842a250000fc809c042c6c000c080004f07bc3c805412624c001e08030a300aec0803808028df03e1708130080008908000e3064e910194080040f0261e88084080084100e74080180805f630032b080360800b890064ac8046116268003c04d460000e0800233080041b0095bd05b003f834000c3747540030062724001a055268001c20e5c00024085c687000048803808008bf00a2b8802208eac7900006c800c0804a5d00e0c4805a0800cfb074568806203b404001608165b300034880e00800b3f001ca880640806b9f00e28081fa07a5e40084081205b000dc4800a,
  0x80eb39000488804e08030910044cc80520801b8301678880a8080d721000918800c08001df080046300d111006c0806c5b000378800e08018e501b6bc8030059f9c002844172c002602e16000280805b8700027086ec206bd8008a86b3f400101e8f94000e40bea8001608004c75cce5c805c08004cd00b494803a0bed70004eb2d0ac00a208016cf004650812c08000353d8858801421c05000545a5c48001008159ad000e888026080051502665c805e67d520000608021af0024b480320e36f0002a0627640012080008b0326f8806008095390003888006cffddc002a6058e8002408000650b2a5080100800ce3236c1080260801349003e8c807808d3ff1000074800a4486e000de080b7cb00480c80fe08675710000388018081990d0006888030097571d0000288072080b963002f2c81080816ed700272c821641ab7802d00800e1705cc08810e13d434001c081a0ad002274806c,
  0x2f2a400d409c42cf00001c80180d886c0018080be8b00982c804e28fb4001e008006f104f6008180080fe950001008030080062b0459a0831e0ce5f40034164dcc00060800af30f47d08048324420007a0812db50001b4800c080004908001d31a23e5002208002ef02f9d08020c6af7000301ec9b0002a0210ac000a08002ab6600a880b4080014b02b3e0800806091000340e16180054080005947bc80807e08006c5018eac80440800f43014c0c801608003c701a310800c01f1e8000c0801afb08e020812208004bd05e25c80221b001801b208007570c283c80d0080d01300021c80de3fd938008a080032b01cb248012080003d080007142906100a40802dc700074881662bea4401ac08018550012ec801008005c94fa784801e0e836800560806689004ed480780800c0b0068748066080098f0022f0814232ebfc01340800905025aec80063023f800467b303c002c3193ac004e,
  0x801ab11dfe30801808a6c4f00008080284c503000c6085309f0000b4804a0800a39001ed0800608051f501b1348054040dfc003a080eccf000cd8809801c1c8003c019f4004ea082c4d1000804800c2941bc000e358508002eab9c3c00ae0861ead000180800e0804d330263b4801ea98c28000608847db000074805208008510071e8804404877000a6080153d21b6048044080089f01bb6c813815edc4012008002a504383481989d662400123f0a18000465bd70003c71d8580048b1121800c2080042708919483e20804faf0360c080a2088e3630000e4803008135af001df4804e08009253f7c80802c752468008824b9b8003608010930023c4800601a9a0003c0800e7d0aed0880f21fd37400120802635000820810608002b30200dc80c69039180008082af8001803cbf8002869c5e8002401b6300020080033d0047908106,
  0x80139f00f6d8807805f9b8001439f9b000300586100016029b8c000c94638c001a093af93000028809405d51000c8a33460000c08011c500b5b8802808002bd00b0b8806211b9cc00a208065c5007df0818a06dcbc0026080546d0044308052080006502fa3c80120803c65006eb8803e099cc4025e080032902d4108480080114700a0308030097630000a2ed04c00440819f7b00106c8010080038b3518dc801a0f7e400070081297f002e20800cd19718000e16e844002e055770003c020bc800181ef3d8004205d72c005408000651180bc803602d090006c059e98001408002a17aa71082460802d9d067ab4801c023d0c001e080025900717080300801a21035f108014081b1010001d8802e0800049180b4c80b408033f1000f5480320612a0009a11ebb4008634fd2001fc21649800b4080009d026ac08008,
  0x3d8d8000e04631c00540b7d02900000480341ee1b40044080353b000f348054080025108003b300cf7d008a076b3803040801e2b0078c080c0a93a4003da08075b900051480180814d0b00010c80a078b6f4001e086913900012080140800ffd0b2ac88022081da0d00060c801a08005954fcdc080361d3e64000a363840003e080076d08b1b4803a2b131000981253e0003601d3240018196f8400907c50bc007608041f30074b880440e25700072082914d000c34801c24147c00183c0444001808014330806dc801a0d6f4000183fef900016080013911e98c819208003a90df44081464aaff401d2080b3cb00021081081b018002a8082395d0002908054079d180024080577700044080222b3d6400060804b6d022230805c644a88001e080312d03208c804608009e30199b080c608003ad019fbc800208005171a4aa080487f7bd00064,
  0x800dc737224c800c0a9588b00000c803028404c002a157ad000d20800ed52dd1ac80080cf10c00580e3d54001a189148014803c97801c41f1920001c087497100019880aaa87504001e0804d81009418801c08037a304aa608012081374d00087c801e08242e7000d80801a080a40f00124c80780803cd1050edc80be080d0ab0006608036c2a714000e08000a7123d28800a3fba0c00aa0c27b0001008eb9000420437dc00ce08017cb00127083e80ddd6001700800305d6180080600664c00078080023302455080c6080972500047c8154080065b051c5480060801d2100b79080020f9164002a037b580052c208ec0008080013908002770342d50064080125f00b904800c080cc2b000d2c80360801b731e3168806008006475c84b8810e080085d03720c8068083b59d0002ec80060804e9b000400807c083cf7f0000a880061cebc400969664b000ba0233ac00d2,
  0x800c25001d04804e0800ed100a758800e0821e59000bec801ccf23f4003e080235300fef881f008000fb9d5378800e765cbc00044ef8dc0020080077300337c802251f6600060073320002c02333800101de72800449c9da000100800971a4cd0080620f619c001c08008a506f75c806808043eb0205cc814a0ebde0002e08005c90546b482d80818827000254804208013c31c961080b288d8a400740806b2d00628c804c104cdc00960800119025200800e4ab0c4000a2dc270000207303c00c69dfdc000107eace000960800a49007a64807231d4f000540800bcf001d288002080015b01e2a481e60803f5f0101088258080e8db00377880662842b4001e657e20000a3df92c0050d6ee74007008013910d179c804e01d250003e01febc0004080003d0f8934801a028c2801001d125803c8229ec80106,
  0x80018509d70080361244fc0052026130000e17b034010008004e11f788c82400803229001194800208e3825000010802a084ed6700025c80242741ec006408005cf1bb5d48020c0f00400d0080a7e30003fc8030080018d0ec8148002a49048002a0806c5f006b5481aa0800c9d0bf0008264776fc801de05ac0c0056777290004c084d52d000078802601a4bc0022092d180008c19558007610d9c400ec2e74a4004c0bf61c000c0800b1103315c803e2a23980090052ce8007201ff94013c08002ab05cb2c80421c2918001a03ec9c000a08029650299a080ea0955d4007408e39a1000064802a1ef2500076080001fc8f58c803c0355d4002a080115f03f52882122abd74005a08079af002b40824c4981a802100842157000308800627e98c003c08023dd1274d4800a0419700012050e5c003c,
  0x4ddf2400540800f470010d480604c5bdc0042818e080068225b180088af78f80036126174000c0800107080046902961d001808001b1094ca480424daa800026030244002201c590004e08530a100021c80b6100002b7f10788160081ac690000a8804a086bb27000034807e08003f54106f881b48b19100008082c7d90000e0809a08021730016a48038082df6500016c822c211f440050d1e7fc00181b356c009a058da0003208112e5001984800a0549780008080009d080011930bc69003a91cc14004a080e9ef0008f0800a02e22400782f751c00123cd8180090033ac800da11ad940012039cb0019005055003cc0893b80012080384705a924802009046ad000034801e080259d01cfb8802e08008330264fc801e0e95800050084382f0000e0801e18a594003c080c2d50047d480045afad4002024dcfc0072,
  0x2c52c000180800c250018f080420648e4003801a84c001608066470006f0803008001bb04b690802c0803b590005d8804005bcf801560381e4003c081b8030005dc80a80f1bcc0042080161b0036c0801a0332fc0048a7b83403ea082a815000298812c081ab550001d08004463cf8003c127d1000500800565198550805e0417fc0008080044503634480049212dc004208005addb4728801425de10000c080327b000f68801008087f700559880a20d0b9c002a5fbb600030080143b00bb80800c0800209341f58802008022210041d880040800eed06af2080060fc1ec001208002412161b0803009f6f0031a1dba74008a0800977a2d76880284be238008409fb1000c60809e8f0022148026024748006c081760300044082fa779a340264080352d00587c802a0298900018253400006a080161915a25480060800133012660804e,
  0x8a14b300001880060350ac000e11d6d00090cbc950003c0800e8700357880540434300064080364d005f88800c7d44b00096021f240026080103d0021c880b20800a210e2d4c81d60f6608019cc1b4b00014d11c2800fa08101f9001a34801a187ba00100080040732502083f21d2b74006a080028d28912880026ff5bc0042095237d000020802e080254b04fd34801e080ed2f00028880240f7800000808000fb02c3b080520803871007f4480842cbc2c00060837b65000408806e08189ef0008a480180865053000074803a0800059080009d0e1259004a1e4c94006c087e9dd0000ec81969fd7a0011a2a8f640002db71c8002418d420006608000ad080017f1d356d018aa56e400062080368f00be1c802e080110b0c5d6080c21d1fac023a027328024c2dd7f0001c2003e801280809fe5000308801894b87800160800071550f148036,
  0xe024000f4080ef1b0002e880b408780bb00015080063edd5c011c325cb400220abbe8000e02596400240818be30003dc80040801a89071cc480143d739c0052080023b00f6f080560a082ef00001480700800059080014b05856d0008ab6e2c000a0801f99001680803c080038fd86be880140824ed50000a080280800125288390806c08007450055f881920801ac902eb6c802a08046cf00114080bc578258008e08008bd04ae1481880c795400f621d63000400815a0f0017d080180800503022e008002617ccc0094028584005407a0dc027619a34000320842f6b0003dc801208001df00b1588084029a10000c080095526e0e8801807565800480f89080022080170900366c806208006ad00589081420f0edc02b80801d9f012264804a0803cdd030b988006186f6400940461940294080067f0049a4803207574800040812a37000180805a08017b900225c802a,
  0x800dd3133f34801c2dd5b4002a06ff78007808006c5004788801a08018f5060dc4807608da31b00001880140802263021c20800a08006fd00906c810e08477c7000090800e16805c006c0822643000e9c81020c6c8800e213050c02ae08002bd02915880ca5967fc003e049bc800040801b41034380805408024cb009c78805c080096b1d1ce0803a129ce4003c2220e4002640f3a8001605546400060389d0000c0800dbd37a898802034dba8000602bd140036080b7ef00182081560695ec01bc085950f00004c802a0275d800120906a4005e04ee280024080121d275ac0801809e730001e0c4104005a0825b47000060809608007f7002a54803e080041b329828804c08075f50036608008ccfb30000c54e36800400803e110097f884b80801a690d830881c808003fd01b2f88084080a729000190800a08004a30aa7e480660a94100008,
  0x8058550004388018080121f00d5a88012127e0c005a01c140002008279ef000080810024c480048001c38001be12bb7c006a02f1300030081444f00021080d49c81980054080680006661dbf400180c09dc001808009ad13f25c803cd47a7c00840802a1300399480b208001cd080038f0093f1000c081cac30016f8800e546fac0046137a3000ba0d7424002c1c81b4004c4a7054000808006c50fe1f4802a0801231000fc8800c08002a161171080280803cf1047280807808005ab016950817a0802c5902790c81a40808477001e3c8138080b40d00063c81c47a98ac000a08001af00fdf880560b16ac00160361b0002008005031bce908018081d521001a008016080114702ce5c841c080265910130c800c02e7bc00060800a3d0016588034085166b0002708008080fc9b002300803c0800e3b08afe8801e1527640016850620000c0231a80032,
  0x1315b4007201e15800d00800161184428808c0bdb20015a5e9644015e04421002da0829f2f00005481940800755003014801c0802597010fa480480800e5d5164ec801e08033cb0621f08044080493d00c3c880460800347104f64801e931d4000264ad25c0024049f2401f204ea780010080332500ff18800c1aa270002ab567dc0012439d88002c10e040000a082d87100006c801233cca8001a08003d1074104801e080011500e7e880a2080003d040a24820a080c72d00494081c2072dc4035408b8e73000034801e5863e800d880ddd8001e8b072c005e339150001208128050000fc80060ea1800006080229d00aac4802c080283f0455d4800a2755c8000608004b10133d4801286b4e8001a0879ae100002c8028080178d0011f4802005b2ac01020210b0007008000894a1a50804e5b170c00180c04ec004e,
  0x8001cf966784805e080008b06e88082060813ba300122c80822e84b000140800c114b47488030080406d0005c88034080007f0800133036781005a08029470182ac80080802b3f000a64802808021fb0ee8cc806e707fb0003a0804723026fdc806818ea8c00dc0809a9d00063c84f20833f7300063080201000035080006104beb100161b68c4002408223f900006c80840867a0300003c8018080085301524c801a0801693000b908012081e29b0007cc800c080075703a12480720198100040080010118a890802c07a318000c08022390015808012b6cf44005823bcd4002c0800a3d011104807c081d3c300026480b64e6970020808018d10c04e0804e08000670af52482820818253000b40808c080c7bb003ef88030021e180010080085d008bf88090268008006808006d31f4c78803a15f7d4012c08070ab000384807a0a603350000088006080055100954480820b0058001a0c08fc00366bd328004c080258d002130801a,
  0xd5018c0020466aa400224000003a84b50801a0cbda4002201e67800181f3d2800420800dcd0061d48018097283b00000c803213ae9000a00800fb312ef70801a0805eaf019bec811408036f7002fbc803608205bd000e68806448c120005408f4b770000188074080a0b50043f0806c080006b08000b3187a99003444fd3000180b21a00002080a3e5000fdc802a080062b00a5988070022e7800440800a1fbc8420808e7ffe3c001ea60128001204e1bc0060080316d02930480420a5de0003c198d3801ca1c26d400a61745b8030844a118001c08002a5014100804208000e5025eb480140809cf100790c80e8080017508006fd009bdd001208374cf0004e0802c08036b90031788444082009f000880801803f29000280800aa93b4f008018080308500a470801245ab3c003608028f7001ec0803c08012530230e880088abca8002e081d7470015fc80ce11aec00042,
  0x805713017864808208000171fbfd8802408005d5527460800e086b62d0001e480120800e8700d66080580800833004b90809608003e569338480420806d73000c008038139b10006c0800dcd00104880060803f7d0009048064027a4400366fa8a800240805c29003bd0803c08003c7d23348800808004cd00f18882380800bcf001ab880e60a9b8c023a0800527004948800a0bb29c000e0801b4f02cd28805a02251404cc080103d0234e480120214f8006c0e1d80006e01f97c000a35ea70000e0800a210a77d48052080127300fc908018060a2000020906dc001c020cf4001a083063500007080dc08cdfd9000018823008002a1007298801ead14540010080008904950c806608008dd01677080080e2720001608001b7023cdc8008082396b00008c8066cf509800100234a800b40803dab029b50811a0801bd9000c6c816a0b53219000008808a0422d401ce081885f0000b883b2,
  0x8017e901a75c8018131b4c003a0516000062085d3110002bc805e080065b2c9b8080240b0dd800480800125014088802608006652898bc801e0807163004060800c080010f0158a8801c080061702751080cc08001fd0c646880c810365804bab785d402c0080138b0ca5c4805a0809bb7004c00803c080334700a68880180dcdf8003a08926a10000b4802c50ab740036049d60000a0aee940048080011b03e184807a0898e8003c0517d0000c080013708cb28805e087fddd000024807a088e95b0000c8801c08000b5d8e8b0802404324800300f2e0800123e880c0012080062304a52080ae080029307392c8026080115f0af4d8801c1a2440007808000e307203080542e55e8004809a848006e08140590002fc803c08001f30209d4800a108090007209411c0020083329f00010480180800a7f05d02c800402dfcc005083c10400f62cfab805ee,
  0x6ab6d000660812ae700014c801cadfd6c001a0393b800100b26c8003056fda80008044ae8003a0800c730264cc80a22e03b00012080076d002fdc8054bce23c007e0801625001ff880fc356f100156032a0c006c02a2c4009e0800f4300305080840801381017ea8819806cd2803e20805bc90230948024080477100123c8074563954004097a0ac00720337e0002a0b8a6400440398a4001602e128000e4b9734001e0805dc10009408084080116301d49880220800397005ff4800629e2a8002c08000ad08000e3015551001e0803871001474800608005cf002ff880300805453001f28804808004cf009e988064082b7650004b0809801b2e002ce082139d0000b481e20b1e8004f277d9640016987150000e04796c000a08279ad000cc08024acb6d80066081a6b9001d948006042d20001808025070006308026,
  0x8a478500001880320800949013bbc8030080022d080024101439d00b20c4590007821d4a0003c08003df006108802a080510b0248ac801408007cd02783c817e1a9790008a064c2c00803a8fa40040057cb40206080238f010990807e080017b0146ec833a0800e1d002220805602114c001e06416800b4080100301c570800c08623cb000038804209e63c008210ad900002026aac008208012370987d880120800a7b20c2bc8038429d3c0040417a2c007208006d33436b08030029e50008408004fd004728804408000831304c08018ae41f0004008009a90033f08092080118100d48c83301ef62c004601ef00005408012af0158e88060ad3a18014c083248500010082c408073bd004358800a080107b00396c80124959c0002c06db3800dc086a0ff000090806c08001eb0152e88066027f3c00207f85bc0018915dcc00043f45540032,
  0x80718700c3e081060275dc02e878acd4000c08004eb051dec80440813ed30025f4800c0800c7300f53c8030404e040010603bac00260903ab900004080c40802ae3003888819204d88c000c1fa5d4003e076400004208b984001e080472f0008c0808208323c300021c811008023bf0066dc80a0873edc002608d228900005081ce4e704c00f60558f8006008006d309fa288028080a6ab000318803608001af08003f502597500500802669000a848016072240002c2b9e5800f4080130d3eb080817c0803161009488810e01d08c00527b9eb8008a0800fa11b6d8c804217e3b0000808002570a606080520801147002e5c801e1bcb4000cc080f95f00076882000522880078080024b427e088022080abf500aa1c806c08003730052148048055f5c00ce08002d700ea10814e0805f47002a3c8024a803cc00960801cc90880e08036178b540014134d64000a,
  0x81a5a50006b481522a19d0003604c55c00900807ef1000274820429944400281661f40030080006725949480081898cc002217dd680038317c98007c7665f0026a0802897006384823608024f5077870800a08036590501e4803e1ab8a000460800259bab88c80620800d87010430801008100c30035d080268d53e4001c08001d308005ab0100a5003c649f7400f20800dd3010d9083405d46b00008080b9e70028c080b2080215b05a564806c08000e5c9e4cc803e4910d8001c04fef0006e080006d09fae48130376dac014a08030fb0006008014080018d01b098802408fcd2b000010802a57358c0096129a30003cacadc800780800b110030e8809a2bbcfc000e01a378001607cc2c001402acc4000c08030c700aaec817e4a2e900074080064d445138807c080017b08002410205b1004208004c110c49480a22d75d8012e0800eb119b56c82a6,
  0x2cfd9000e0084d30005a0800bcf32d8e4800408001cf0bbb9c803873b29c002e080010fcad05880422777ac02f606291800060567940102037c18007e08374f30005a480100885657000024801e0810999001470819e0800cb3002514816229e3b00002112624000a0800cf7002688801a080035f08005d500529500181ae5d40018087217500011c80a6921048010808008cb00db18800204586c001c080752500d91481dc5a34dc007c0da1e4006e0801bc5006820805a08038570011148052080b1e5002c88801e10000bf99e72481b81229ec000c08005656ef5f480a208003ad22ee00805a0802615000d6c804e08002e326ea9080c015299000d01cff5000a808002bd008ac08098027e3001f00d1e500054080f281001b4880480802351024708801445cc5000120342340010080c803000144807208013d5000b58804207104c0002080245f0055a08106,
  0x61788016808000e9989dd880120800337008d0c803e01ede80004099ba00012080b65900066c808c1ad104000c04e8840004a7ea4c002a08000a308001c902da51006804a96000a80800b470409908094081723900016881ee080a00100072481126bc3b80110088934d0000c8803c080001d3470b0800a091f57500003c805c0800745c3b09c801e08038b70038c8813c080004f080010105acf101b208006f710b0148052628db800240802ccf0007808062023f5c00ba0801ec5007f4881300801169004b48800608afe0d00009c804a0803a6d04b818801e080842300023c805207e79800c8020288001c026d60000c08007270eedb880a8360e2802d208056e7008d7c80fa1ed7a0010e080062f03edb48198b32ddc0098080065b0e68ac802221cba000da08007b5001ef480d24eb2a800308ab58800406de618005008004490800511007029009008173e30004288022080024b0256a4802a,
  0x8017d50162f8800608003fd09dccc8042082a1800405b0938003c04b6600050646600000603ad1400100801517002c4c80020526f0000a864d74001e080010775ac80803e113c54004e08002690136d8806026cb4800b4456ac0005408011e7007748803c1f7120001c30a458005408007091fd94080620f5984001008000f125b60c805c0dbd1c001601bd0800421377e40092080259d09233081bc058b5802d608003550417ec80a81362ac0244151f5c01d6031738006408f6c4f000060809e01ed3400220853a4f00036080441c8b7800100800649006918801e08007cf00453c80140800cb500ac3c8066082e83b0002f88082030174000c080019934fe3c801208024b506e4d880080800a97001868800a0800c77004af480360213d8008a0a9d1c00c20801e1300a3a081ea1ac8d400420800a670089588078,
  0x800d8514b7d080420803b1b000dbc805608005db06d4c08046080005303f00c80140fa30c001e08017e1014230804e08003d7031a2c807c4f542c00560e3410004c0800c25003e8880424b1f2c002a05d8a001500800061080031d066181000208003d100850c800c0d884400420806f0d00b1208070080007f03c000800208030010133ac80280b1174003276db28000a594b64000211bf900030030a1001d449e3c8014a05689c0246affda800b2080017f065694805408000e9080011b0334a5009e080101f037540801008000c7075ea0816a10d7f400a008002bd29214c80e00b73675000004803c08025270528ec801c08f5269000054807a0b319c9000008805801c2d8003cad2800001e01d8ec00501a7dc4003a08001150101d0c036151b5400620800649023d8080600dc9c0006608979f300006480f4080097700627c859a093bb8011a0800517060324803e,
  0x20f8c00018080050b0201508030b2f61001060807b5f0008dc801408003fb006f1c800c1a3aac001e080033d52f9d880a0080026b032b3880081be54800160800a9909cd2c80300ee77c000ca1d6fc006c08f9340014354d9c0030080047f4a680c80780803be1012f348378668edc001602b9f80086c1fbdc006020d80c003aa9f9f8001a0808ce300118481da08051710003a082ca032e7c006608024cd007fc0802208112b1000864800c02ff1c0048081830b000b64800c17d4a4001e08001f701188080085f0110003c08003350e80e880ca602784000808005bf00310c800605a5680010080023b0800a1f006a09008c0b6bf0001c055098002073c9880010080103912bf88803008190250001c880020b0414007603544801fa0804cf100730480580800e3b0045fc842e29c8480256080aa8300605480aa2be878001c,
  0x80040f004bc4802e0803ad500052880804f6fb8001804aa98029479de6000c008031d50189e081500800259af12c08118081b5bd0000f080de05ef44006c0804c2100099c80360942300026a32e5c000a0f25b000bc63fa88000c083ae110000e0801c2869c80110043448000a080077900276c80389eb034003408008bf015b94803e080037708003c701be2100107e1d40002ab3b44c0084080284900066c82240800089076e9481021525280028080d343001a58823608099f10023ec80ba080167500abb880580807f150058f880e04860b8005a0afcb4015662d418017a029494001c0802f0504d724816a189298003a0957cc0036020b0800300800dfd002388804e080013d00c684804a081703500015880100800d0f0be578805008a30790000c8805208070e50019ec808a2fa21000ccbb7748036c080c905008340806626ebb4001a,
  0x3b93002041b87c80204080009d08000ad131c81002a080388f00d5dc8240080013707798c801005d1bc004208006d30039a8800c0863c89000150806008025f900e4f080064a70e4005a08017ff0009f0801e080060d6f2b8c801e02f4a8000e08002690c05ec802209132c700001880f608043330016a4801e08006071270b080500854d3300013080040d5ee800203976e80024075940000a08021e9060c84802a749958009c0d6da0003c080027708002a50203890564024ba000020800e3b02abfc8016080008b4d09d08044078208003008376800343b5560000e0800c6d2621fc800615759800120800283007cdc8034080092f09ab3c80d266e7480068080006d06df78800625a5e4006c0804fcf001ae480220800e75008d30806008019a31245f080145e2c880082019c14000e2395a80028089716b00001880c6080207d0006cc804a08009ad1f512881ae03edfc0014,
  0x80029315f98c800a03273000684ee960006a080023306ed84805408001073e71ec800e08402a3000038804808067c1005758801e080edf5003cdc80b40801feb02470c8028080b5fd0004ec8026080758b0003c8801602b5840068255df4001e0800e590068c0809a1b7ee4001a42d7a80012080443f003694802e0803707000408806e080016f080034703b045004804a4d400280809df100030c80440809805001e4c817808003df0182ac83e408009eb0ced24804430cd9c03ca0801a89118bc0804208c3fd90000248032a2a858000a0e5f14000808021c7069904806c08010a3177f64800a0800053080006b89f149000803a718002e08001750a1c948038030a340036085822b00020080129514f4008a080e027001fb8800a4c1454002a124fe00008080222b01a59080160800c4101a94c805c2289d401a208009493d8eb88008089dc73000028802808d798003222798c000c08006fd016fb4825e,
  0x80138b11b6c0806a05d8f4005c9b2144001c0801f9d004e84800c08005db00f96c808068db0c001608000ad04b978801e080285d002acc805c01a47c0256080411500fe28824c0801df5000f0080a2081c6d5000984803c1f893c0032b33ea0004e1c12f4000a1587900012028e3c000e0bc590003c088c2930000e8801c0800011080030111cc4102421dc5940070cfa5e4011a081d6f90007988008080010f026db880120800745047e8480420800f470d3b70800408002411bca688038080018501b388801c08015d7000fc080ce42e1bc000608007f700218881260474940066081da07000280801c080183706d548805408010c1074ca080200622600198077110001c131f280014b5bcb000220d281c000e3edd3000220f0bac01c208029d703c2e8811408001192509808306080003d08000a325c4f502be0808f590078a880141ad4f00004099ac80002,
  0x80e545003bd8804e080078d04725480520801693062e08806608007cd5ff13c800808001cd0e3314808408006f1006c4c80841a9c2c007c034d34015e0803079004af880d62bdcc4001408029030bf8dc802e082b225000108808c3d2560004008017b30073e080020805d4f00ed34804e083703d000380803008000653daae080a22c006c0264a061fc01c014bb0c016e05d2b800d8080017b01d898800e080ef9500019480160800d81198fc08066080188f1689fc8008085efe1000104805e080464301e198800608006fd076c8c800e0801445006d008046083fdc00120372f000380800c6d1b3760805208001af040164803008005150040d480320cb038007e89720c002250a1f80344126c10002e081396f000294805a2ce7a0006809be17d00001080068f113c001608037d5033a988104080d265001d30804e082e6e5000064800a0801e0b003a2080186a005000920800269005f3c8126,
  0x31117800367136f40048952fec00387513f400640801e49002e2c80c00808a3500270c809ea7a9680018087b619000038800a080199700f87c80320802923003a608064080265909d1288024080028103f9308012080240508913c800c1000011080006b7aa1d50044094a240070080011b080021d07f0bd047c0804b6d008014805e0883d9d00004880b00800419014f3881ce43b9bc010801be8c01a41f096c000a080038f005610804e080092b004b9c80420804253002c7080184b3000001a0802221001f1c8034080177b003f0c800e08001cd007c18800a0848ff100006c8038080043f02312c803a081023d0009f080240800af1008028801e15d83c001e08043eb00e910806025c290002663c18400720801da7014c208058915e10023ad8d70403ae0801f0f002d60802612811c001e085eb1100011880220652bc002608023590009b8801c0800a75028050802c08001eb08005e700989900a60361140032,
  0x8b156300003c8012974a90005a843b34002a080a355000ca8804469ddc003180812d9100019080cc080017b058738809619ddbc023a01afd8003a08056170011648026027f88002202868c00180801357014f4c803601f278001208005bf005a3c803c080015b080020b029b45004e080094905a300801e08040910006e4800c0825e1f0003fc806e080015d03d2708004080023319b198803c536850001a27241400180804a8f01187c803a05b9680048080ae2300046880aa080132701e0bc80f414f7b400143ed2840082080002f0800065a771814084085ae800bc086cb03000100821c5560a800ae08004090234bc80f00802ba500a27c80585f63c400c8081e5cb00071c82e2080b3c500297880542098a00010080008b08000c5029c4100600800de552ec0081d6ae40e400240842740028080223900693c8012149ce8003c082332d000120800238ef3c00ac0815a1f000a748006,
  0x29a5c00460f0810001a10f2d4000a085818005a080103f0e4ffc806c612f3c000e080011b08004c1030da1004e080293f000b2c801e0800b7b00bab8818007db2800960e6dec01d4080d2e900496c801c08000fb080013302b765000e080022d0177e08058086fe570000308008080298700082080220803929002d248018080017b09b5ec800e4b64100016080146f2ce9d480060800a9f0018d880da080953900262c808e100c98018608013eb02edc48020081ecb300111480280800c25005ebc804208075fb01456880ae04407c03200751c4000c925e340328080089b063714801a0800665067a50806408000bf08001af12b8990036080098903453c809c08001f3016014801a080018502c5d0807e080327500062c809a0ff360001a0800b93003ebc803c080013dcccfa4801c080398b001944800281b668001202555c007e0804c7900776880420800137056a0480a20800335014ed0800a6b0e4400c008427030003248024,
  0x80018d29f1c8808e01c044006e08000a32dfc40801e237b1400120800b2d060ca0802408002a10071f8802a08006a101dc5481721ea6e0003e0803d8504244c8052080092500774080180800071080008b0a98910038080491f002b608024080022d0114b880044da150006e08bd840112080010d049b9081d6921eb4004c080d9a500023480ba0800a31095178802c027340014e23001c008408031c701fc5c804a52508804320241dc0024081456f0005248006083272f000050808208005b300ed6c800808006f10deb6c8022080035b065a48806248358c00120800b2303ff5080101b627000080ce4e0001008074b10051c0801a12d5bc000a59821800320800377032e84807608bda37000018800608069010009b4800e080082128ac00804e08004cf01d894801c08207cd000a5c803e0811a950007d080822982cc01ce0abab003e002b730001208080410005e4802a08008ef00aa98801e,
  0x8019330056148046189d50001203f4bc004408145f900054480e802cb1400300b280c003605d10800120814e73000c6c801808038350016a4804408041cb00098c801e0800b11016f1080ac0989880036a48164062c05504c003615f0c800120884353000154805408015c5211054800408069a3012d44802408872c300005480e40d341c018e083be0d0005c880040801ff30012608014aba89800060811f7d00053c817e222f3001321c143c00060f4bc0001a95b6540054081bc3700010c80360802ce90070288018156608001c080159b000a50800e0800bfb00ac24801214e25000e408021dd0022d8801205aa040010080221b08f25c80322b2760000a0800515003d8c825e08023ef011c10812608000ef18e8bc818c080052f1a74bc8188080a740034080330700053480d80803d3f034b0c80680801c990542b4810208dd0ed000010803a08000e90625d48002,
  0x519bc0018d2c3f4005a0801ac9001aa88024080013d08001fd018461005a03732400180801ebb058ce480360a411001c80801843084a4080cc0804b31001228814808036ad000e88813404a7b001d808001250800151016801001e080042500c95480480df614004e08000958b2888802007dc1800a6080017f00dd34809c080068501bb0480500810aa5000754800408197b100027c801a0603080064080f17b0008d081200806e45004cb080ec08003f5005d88804808010a52b1fd8801c080003d17e770801e10d34c006608ae5800c20d0d74000408009557d8f8c814a0800b1502e7888072080580f001224802608002bd006298802a080041b080058f003fdd00120c8c8001f2080093501934c8342080a229001778807008007b505eff8802c1e0260000c025be8008a4debac001601c72800120800aed00d2548006084140d0000d8800e64b7540024080570100047c8132080e3ff005410807808004cd0078a080a2,
  0xfd758006e088eb710000a480e208009f5003708805608024b50982248012081ba0900080880a208093dd0029a4801e352988001c082bbdf00015080060803c97020874801408003590186ec804006c564003e08001bb2c9b6080ac07798800440cda00005e026f7c009c0429b4001e0d9cb001700812ed7000e9080dc08069c5000f188014044b3004b4071a18006e080391d049dfc80348026ec00140805563002b9c80b258f6080038108368000a19b54c000663e74800a808002e301cfc8804e7df94c00e6083c805000050800c0ae11800120800151b37f7c8030083fe0900007c8046080010d073908803608001610800347051d450014069eb4002a0805a0d000f80806a1f9884005c080038b01907c803042700c002a027f40001e2932940082080023b075f00801e0802a25039024806c327e7c00de6db930006008153490001b08092,
  0x80007f080035f06e8210020034060004208008db6170b480ac0266c401ca0804b590150b080244fe3280012128764007008002a1080055100c055001eabc498000808085ff002258800608041f3002704802408837dd00001c802e08006fd0c28f880d2080017f01b06c80de080526d000648809c0800115080026503393105960266d4004608004090074e880500800b890065f8802497dc50003c0ae388005e15aefc0038476e1c0012080035f045f588046035ff4001408002d708002e300b6ed00dc08027b9000aec80f2081224d0004188054abdcd0002e05961c0062080bef30001708016c2f94c00360802fed0056e8802c0a8d6000300a7800003a08018f500eebc805a03286800d80806ff10004f8805408000250dc380800e080555b0011848058080062b6e8b24810e375078030e0d58bc011a509ba801e60802dd300736480180807a690004cc80c4080006b02c40c805a08000f103ae30806c,
  0x7aaa14001a8cd1f0000c394c4800701000013490d2880bc081813d000280813e2044f4000c080062302371c85d008003ad6d5e4480160203a0006e08009a3025a6c809a01d430001809cf60004a08314db000094801c1cf9bc004a01ca80003a092a240026083eb79000140801c0800abd0266b88048764aa8000e144b6c0028cbf07c0036080011b04e7e080420800c5f00a7c48090c277ec003e080003b367400804026e68001c208235850010748024083ba4f0000b4804a0ae5200010080006b0c7b008008035a50002e2c48c400d808002e302b4948078089c9d300003c803c080039703b5ec817a0321480450615df8001428574000420e48140088080c9890004bc80260800d13553ea080280801d89001a70806209089cb000014803001bf5c00480c9f040048229834003a0a5ca8003608000c504f5848006,
  0x846e8f00018880046ed00004f80801da702acf08072080328d000d14802c2f104c003c10de6c0048080d567001604811e078a5001d408003c7072408800e3654a4007001f1dc000808001f701e9dc80600d49bc009a035aa8000204825c00f0081ac1d000e2c802e22a268001e080357b03adf4800808becff00005c804c08006a302652c8032080051705de20809608008590106b480240805d67001a2c8012080007f4d7ce88136cecd0c0414069b3400140812f3100037480520802239002bf8801a08009851ce2ec803602d1280082080092b91ffbc803804027c009a080100f0118e08014159d780012080024b0105748066068158006c0802479054950804208003a9184a8c80b40800883c192f48016080130714e8a8800e099424005a9d31a8007c081058f0020108032086dddb00002c80a2080460300e67880f4080004f041040801e0812ccb002a9c80060804a1d0053e8802a,
  0x801c990b6ae08006374fa4007c0800eb9063084803e080017f00a5a0802201d15400380800fd30ae07480160800d21096a80805a436e9c0008080008b08ef6c801604c890006e0807fed00241480840806c0501fc9c807c080038bd014b4804a080988700b7a0800601b16c00240c2abc005a457e080036356e040366a29b200420082ef750008e0803a080010f08520c801a08054df00035880420800cf1092b848006058c2800581c918800060db51c00780819d870001148006080052fae9ed0808a05d0b400020801b4f005528813008206170004f8801a7b0ee4001e2d0c58007008ea85100001880aa08000bf8c024c803a1478a0000801ceb0000408016ed019f6880660802e0d00087c8018020ab4001e08006110bb77080180b0fa000aa2e3ab4001e0be67000945e68480078080195b00ead8807a08efd4700001c8012058160006c,
  0x4a09e8000e9320d4005e080306709ed00820a080336b00a88480ea5855b8012c01b540009608015650013bc8008082db050000a48006080a7b9004288803c6e95000016d53c840026044068003c0800a8535c5108018081e60007e0d5a1c002a028870009605c8dc017208000e9080013d02e68100200805ced004540802826f5b000ba0806727000504822808040a9014b2c80da1ee888000621fe8c003a0844aef000198803c4a3b8000442f64f8002a08000a3080014b0b3c75001e080166f000c68820e080244d0082a480c807db84000402e9ec00022174300046082993b00009c8012080052908c400801401aa08000a080553d00096c83a4187ffc00220810cd3000138801408074e1002b30800a1296cc04dc0869bc5000034801c0800d0f055a64803208001af00a898801614622c001e0800ec304d640800808297d10005f0804608006d925cfec8062,
  0x806521004db08058080011b0d4b2080020800a6101f64c803a080060d008fe880082d39c800340865b0004e0807ca30004a48018080015b04190480060801fd302116880cc080033704ad008020081447f003a4080060854dbb00017c806c0815af1000b3c800a08121af0021a8808608060ad000d6c80241467c40040097b3c05f00805eb700677c815a0815fa3000660800e1b6d84000c2000007cfa5a4802804e954003203a618000a0e9874004a0802fc3001f3080348950f8006e083c1210002bc807c585114002c080051b00484c802a08003df34c2b8805411384000100382200018080049d03af50805a400b9c00420a2a0801560813c1500087c80060801ab100240080605d294000140806157000688802e08039e501be7c802608031b10080f0801e080009508005db01966d00420801849003410805a5e081400180809161001f2482160800923007e2082b008002b308007790074410030080013701d8e08084,
  0x87384f000188802e080157d01158c80060afdd0003205b30c0060036d1c0036081f7bf0007008198080663b00065080160801ba7000d2c801208000ef091080801a080307d00085480780800b51001514802eaf860001523597dc06ae080098faca600801e39d7ec00100a2a8c300000c800c065f7c000c0850dfb0000fc8002080730d001430800411e57800142152c0002e0803c29002b74801e700a8800a803cd6800480800a31022f688006080009508000c705df0d005402697c000e683e28008407de1000720601fc0150080153d031a248102039cc8001610e12c003608005570075f08236080015d02fecc83ca0801f490013b0801e765f8400901855a40054080050900410480cc080010f0a4a84801208043330075308002080a2bb00028c804c08000b302dc3c803608000e908005b302c119005c080625f00e1b080b2080016108003b3045b4d0060453a2c00021800005100001784c1a9000c,
  0x801181085b0c804a3fefc800180896155000038801c821f400062080444b0009bc8048576e440072080444502b528805e14f5d4005a080095f00ebf8807405d710001008001f338a630801213f104006002003401020808483004e7880a21cc22401e60800017115a5880c69ec0340434080a35100064c80780c077d100000480060871a85000028804e8ab21c0054081e77f00019c803a080006b069ff080080816c870000e0808e08000df01386c800e03d498003c37cf90004c043008005a01df4c00e606f298008408016e1002db08028080107b2f8ec0808a08063170012848030040c5c005608005d50a2b6080469679d4003008d384001a08004cd00cc80804c08000ef03f52880b40d1580004a6c0e0c034e0809b6f000dd081e608009e3060284801c2c2cec005408000e9036e1c80a203402000364884b400de080063d060f188020,
  0x80b567000160803a0814db50000fc8288042aa4006c15de240002032c80005406176800e408008ef002ff081f00800b7b017cd083ae0800aed00a9ec804808012b9004974801a0b07d0002408001df0179d88006080023300c83c80120f1da80016080788b000b7c801e0805a95011c10805c08075070014388042076f1c009a0803acd0276c0803e0804555000394806a139e300044d75ee8009c2b079000060650540174023414004c084aefd000204801a0800d875c5ff0801e8377f4003c08000c711992c801c149f9400560807a050002c8800c080138701e64080962f38fc004e0800107061fb8801604bc6c000e1519d00006080ceb7002954802249dfa000380808803000d70803008005c95278908028b8df4000860333a400460583080062086366100017c804602f7d80494447b300156080018501675480600820cd700058c8004,
  0x800ab5001d30806008004a30737908010080038b4acf708012020a240012085d69d00016880301b1f08001e0ed6e400480802921000fb4801808337e10000848008080368b01d804801008009eb003504804808069170004ec800c08157a5000b4c80b46f65f400420803cdd0011e8802a0812659000294808a0809739000180807e0daea400141d525c000402f5a4000c081205f000564805408003a13a8e3481640808da70001f48190080082301550480661a352000960bd804001e01a20800b60809133009afc83e8080195b1bc1bc801804260c00203c9de4005ecbb1100042080f94f004d948002082a5e70008f8800aac5504004809a974000608024bb0007f880020211ac004e0800d0f7562c8804601ea8c003c080021d08002ab01cdf5006c0804e17039c54801e08006a101e8a080560800107053dd480180801115009ba48006085fa8001808001510155a8802a01ebcc00ea,
  0x8063410099cc8312080001d15fb5880144d6b6003fa08000bf08004c7014d25005c18af9c00160847b1300019880060805f9902378480684a55f400482604ac00100800a810390e480300807cc001a0821839000088805427e00000423e40c4003008510b50000f4806a4594c8000e07db3c004602dea0001a080988300325c805e080177b00b670801a037e7c00fa26f5f8003e0f0dac001e0660d000cc080d08100021880460803e0500267c817c080246700182c801c178f4400aa01a49800f6080118d00284c83f61317700264d63a680024080078b00d340809a3d8d2c000e5869f00004400ae8002408000e907f0e08002080031302db548016080025108008a50065110042080003b05ce8c806608005ad0947a080840809d61000678802408048f70003f08066080028d2e58c4805c080028122cf6c801625476000500801fa50605808010080049d64dca08098,
  0x60ff74003a0800425050f7081520801d230318bc807808019fd19f65480120808189008068802e08024b500d86c800e0803d85014ae080182794f00118019ec0000c080752500ab7880620b9d74001008004c1004e6c803c01d2bc002a08000b550de588036080d483000354804a08088930104088060298ef80042039cc4000408011450118ec800826cd44001c080800f002bd4805a0802bbd09dcb08072080063d01e084835c19a7d4053216f770002c4c9b9800640820f05000270800208107fb000ba48022100006505ce088006081490f00021c800c01acdc002a0806b89015690801808005e700a3e08054080074f021468800808000430800773047a6900480d4668004601b2dc006e0a00d000280800443014ca0806274d394006608061cd006110801c08043f9053a4880180fa4e8006e045d0c004c0800eb900c2c4800ed20838001c166e60008ad64a840270,
  0x80aec013c100e240092083c9350002f8812a080783d00318c800c0338c4003e01e2b0001008015d7019a708036080023b0340d4800c08036af00e67c800e0811b6700059080240822391000148801208e69c006c080d3eb0018ec80720a6408002e01a874016a08003012499b880b203d82402fa15dbc001a0080020b320600806608002e71ea6f48144076594001c20156400320d64f0002e0827cbb00051c804a0810799000220804c18aff8000c0801d7500f870805a0801ead010284803212f278003c08010f34c4e60801c08003b3004638805608013813cd5c4800408036610065dc807e06c6a80008080083f122d08802a081dbbb00028480120800095025570803004b3700012081767100086c807ea54fd00178074400051e082190b00035c808a4e0b90001e080cab5000b8480340d08cc001e08539470000f0805a8f415c000208014b70548c8802a,
  0x8001e708001fd0097f50078080043f00736480040801c55012054827e08005fb01067081a20ca56c0018080116937131c80060808bd9005190803008593d70000308050329d700028080001708004810c0001012e3f8edc001ccd21a4006839ab04000682afb001a40801159003c588006028484001046314c005cc3e47400703c5f4c02421baf00020808072fd000db0801208160f1002724802c6af7240024080103d216b8c808e50f31000d4080c8a1000e78802808002ef0068588198023148001e0818049000624809c07ceb40086081268b000508803a3cfb04004a080058f765220804e0801367003f1c8034080395b00957c803c67dba4001a2f3e1000720207a400d801a05400a008001510f3da480aa084e4ff00011883e80804e91000ca880f8cad138003607318c00760802eb702e770800ca0c038000c080207d0027c0806240607c0024,
  0x800e750021f8803c42e170004008017e90c813080600800a390061b0806808117f70004c08052081a21900020480080854f3700020c803c080033708005a70057d50006291ab8001608003a10049d480020801b9d029f088010085e987000048801814d7f80044480000275e75cc0665252a40334080003d0a470c812e0801ead00a310801e26b9f4004e1000029cfc938803462a6900038169540008214f67c00360800167080041b0271b1003c05f1a8003808030290011f883340801f51003c0080480802333000810802a0ab7c8700000c804421d55c00ee663f78014a08892fd0000b4800c08001cf13ee64800208054410069e8800a078324002c080707900aebc809c0805c2900405481449277fc00182d8794000a0800161013ed880387317b80174080159701f040800c0800f5300300881c20801cb70d0d3c80dc0800a85012d5c821e0800ce510b59080583c9c000024080020b8c9478805a50022c0020,
  0x801da509076480a09dee4c000c080036d00531c801e0810e6500033080b40209e800680800eef002f388040082f8f90000d880260803565001874804006f21c00ae028e90005a61656c001e080004f1864e0809608016d90b486480205781a400c611b58801da08012d100716c803c08096a1001b4c803004cff400a008002ab00dfd48054c7a2ec00ce0e2ec8019808212950002d880d209ea7c00280804cfd0096e4800c0800ad993948c802a0a2708000808022f70d2de8800a052224009008003fb3c0b4c800802a8d4002e423a080048080008b080018d0c4f69004e080152906f44481880802b4b027394800c08002f905b28c80160800ffd00619880d80807e610017e880200829dfd000188807606bf1c00e40802485004af480bab5b8400030080006d0800089566fa100ec080a3af00425884de0bc42400320800647020668801e2c995400040800083080015101b96d003e080047f0800829003db90030,
  0x8002412a176880221a54f400380b782dd000004803611df8800a23264d4003008026f500344c807826431c00241d74540028080169f00243c8036080a34900102080aa080d68500126480460800cb5003d8081160804e2b007abc800407125c006c08d11400ba0800fef074a0080c008000b511418083740802acd001ee880600800a39050e88800c080008b17f2408006080481301960c80344f22ac001e1a9190002c01f708008208009ad00180c820652cf18014a05f2c4001008b812700006c8038038654000605fc0802e608000351c347cc00602fe20000205a1cc00340800dff0018e4807a08007cd063bc0804008008bf001ec08038080028d0224508022080016f04577480480800757008b74802a157428006c080d3150004b0802a0a8684002a0f553800062bc4c4006c0827be700042c801a080015181e9508358080015b01cf208008080008301cdb08126,
  0xda8d800b80b71f801100801c4b00b7e8804615dfec000cda469c00380ecb6400220731a0002acb814c00081c11a40012080018d08004d500b8d9006c080612d002380800408051070040f8807404d33000600803ed70014b0802808000134e6180c01a08006cd1d2dec80160808245014a6081c408358210000e8804c080005308001e715f90102a098d6c000200802c0f01d780801c024bb800e4032280000e01fdd40006521bd800cc0cc1c0011ea4eb9c03c808dc64004808e1b5300001480041417440018080020900a89c800e08092710025108028080143300414080083055700048080006b08007090261e10030084d0650001408028032910003008076b7000990802c8e674800c6080172701b83c80900863c65000034813008024c5000c24803cb5740c041613ba48001e080a22300155c8190080153700104480300948b8f00000c800c08433c10000fc800e,
  0x28883c005a0803ee70133708064099c75d000018808c09b470004c080011500dd888098080246700e7b8811a0801391001ec4801c08137cf00012c800208006ad01070880160800d1300fa5c80a847865c0012080067f0d00988014080260f0005f08018030c200036646c64002a08003d1014e6080640800359a5f07880861b9d3c0004031044001ad6ff9001a808006071cdd0081b0080050b035160823a09cc84016808003550071ac841a080004903b5388014080017b08003b900dc0100160c009c001e693828003e08007ed00281c8010080003508002cf09405d000809a694b00001c800c0630ec0078080565f00fab4801202efc00006080c83900121c801c2fd14400600800c83514f448020428204001e0800751001f40805a03c44c001c08022e1001b9c803e080003d08000df0b07e90018087c4170000388018080d5ef0049188072082f023000614808208003fb0417f082e404a7f803400ae1f80140,
  0xaeac38003870bef8002a02593c0076080002f0614b880680800713006cf880781e9518001c0847a5300012080500805a110006808048089b9000060800059080033d06fe8d00ac080017508a72c8044080334100ba04809a02f3d0002c08027350073b882f2080108502112c80d80ef5a4005a17f3d000a208002ef024b1c85045b4184000e080351d006628800c1b64d0000c0b0069d000008801e6cc13c005a07fb38002808037c9004ff88020173a980036028324001e08078bf00079080600297d0001008002390878708014776ed8003a084d921000054803622b048001a08015970011cc80040c081c001a0804fff007858801e0800ec35b954c804808285e50000648028080247f002f94803e0801915002480808402b7a800300800f17000fb880060841f330000d4802e0284700056047144001e093698006c08003d700f1f08304080078d0047b88002,
  0x8008c395ab78801c08003b30ef130809808429770000a080340801025005c88800608244210000e4805463c54c0024080002b09eea480200807f6100134c801608007370034508032c78dfc03305d7e4401e6080143b0bcf0080222cd17400362333d000f60800cc71dff7c808c1ca55400c4080b56f000c548060080519701f89c803c0800ffb0ac38c810408025130027ec803c8ad84c000c083514100011c8010080013308160c80320801c3d000c10801621636c002a1d91f000740836dd9000388805e08038ff0037a48006028740001a089ed2f00005c8042b229380046080011b080016113536d005c52e9a40096080f20f001e98801213b94c006408000950a6914806e08001f36f6ad0811a282f2c01b408075bb0005ac812c03252c02c0843be40322084fd1b000048806c04bcc000020bc9f3b000004801e48578000240800d13138d288028080634300dcc880842a79e0000c,
  0x1d192c006408000ef02b9a481800a1d46b00000c802c0807b2b000304805208a1a7d0000608038080d48d00019080780802285004240803a9a788c015e72a210009025fff0004608038470012e4802a080033d008790801e01c2e4000645e958005037fd9800fa08001671213bc803e4a02a800ca18d73400f006621c0038b6d17c000c080023b038894800a09d818003808000b50557c88034080f0d90000f0805008003c7390710807812ee4002760887d4010208126890006708004080f781004938802408003d1040080803ca9f4b80056924ae4004018ddac001808032c900b1b4804e7e2610005403d128009c1844d00134081ffff00069882340800a49005b60814a080284901b8e480100801f750775bc8018030edc0006d50bd00006082f1eb0004bc8032cd9000000a080062b4afa5480545f54f4002a08009a3003b108014,
  0x8faac005e08000bf2963d0813408002513ea6f88028042438001a0801edd0d6c0c80244fede400c60809113005a108028080002512276080381e4d9000d808c840032408029750097d8800c08000a308006070173e1000c0802f45003028802e0800335146bd4800c3f0e1c00b482ef240032266b2800f47352a003f809277000040800f6700f0a880060800b29001a7c806208814d30000b88004080267b000b708044080a03f0004d88022080762100057c809c080000d12b8bc8012051df800b40800035d4ba4080560808d5f001114801802963c007008007b501fdc4808a5fbfb0007e264e4c015e0e327800b801c1580054b80e60001a04cc94004201f7d8005a06499400120808ff9003df0801008008e10fe1308032035f6c01b40800337035b5c81b804783400940808c39000594802a08000fb080024b08c6590044080443b03b4b0805808006f705eb00800e,
  0x802ee700574c808803d194005008005810df55c85761747a0004608015c1000e1c800c080059902e9148008081f9d9000ebc800687ac60001c097f38004808005bfb2ec48804408889a3000130801e08878d50000c480060809b8d0091d880ca169914001e3c3a980048080245f01b34880b45b038001100732e0011e084d82b00012c808431809c00a808000490800053220b3d00020800aed018ba8809408000a705e56080ae0aba44006e1edcb800720e8e74001803cdb404c6209f58010e08002bd0106a4801e08049e5000b108014312bc8006c08cee750000708006294b74000c2cf2f4004e1fe3100016081841500021c805c09c4ec300001c803a080013318c5b88050080614b0030e88082a92cfc00e4080a3870008c48020080074502902c81c64f78e0000e08415cf0001ac801608007730f63d880300800bcb0079f880561f8a0c00d001ff140080,
  0x806d2b001a14801e0800a8102b1808072080de4d0001948042189f28003c39956000122ef87c0034319914001a080b609000460803a080139f0130bc802408007ed4aac6c8074080008b28ae24802809bfdc000e06ea70003a084146d00039c80ce08037df000ac0805a08012d100638c848033bfbc01e05edfbc001808076c30053bc800a08d7f80096080069d3d50248092080026b0508e880180819b250002d8800a0800443337314801208019c7049170801a050d44002e08021f50084c0805608003fb00772480b2158730003c0800047080013d9879d9001e080011900da7c80b62891f0004e0801e2f0042648022455c70000608091bd0006b4802a06ecd0001e05d00c00a40a26640010dc2e7c00c60800cbb0d37a0802c0803c890006e8811a4b1d2c000a0b7180002c0a7cd1900000880400952f80066090bdbb0000548038084a36f00008c800a080079fa2ea18800e,
  0x80a8c7005ed4802008005cb9fe3a4800a08018df205698804408013eb00c28080ca08506ab0000b4800808a3b7700002c8040080079d002dfc80780804b0d00cf0c80a808002bd1483a4800e08000e33fe000805e0805b0f00053480f2081bc9b00046080280801b2503c87080ae0801bd70c66cc8078089600d00006c819e080017f13753880e608012bf000ed4808408009fd00571c801e0946291000028804e08b0a9700001c8142080025f0a6ba8802a7706040164080b69f000c3482e63fea30006c3456d8008608000e50174ac804203c6e8000a021d8c000208010c9428ab0801e2923cc00180972bc00f6080023b017ea8804608006f100585c8032063e480048873398013c0e8ce0000608004d52977448030029d3c00141faa74000604390000b80268b000120801ddb001284829408a584700003c81ec0804109000b9483b438c5d4002a07d3d000320802ff9047fec8034bd10d40014,
  0x3b0a8007c02e8f000740c5d8801de080ae8b004e3c8042ac7208001e080074f6b21ac802003d57c00940807e7900041480020829159000460803aa0f284005c0917dc3000014827a0806fb500054080304ce720001a045c1c016cd390bc01d605db78003a0800355007e548044a9d38401864476a0002208006fb016fec8020044adc00404dd0cc001808006473f0fcc801208101bd00106881d008030e50036c88036083aae100032c8010080d0330001d48026080332b020930802e080613900fd14800c01cd04000e0800dfd0055c0800a080348b000b348014080178d01174480940b88fc007e0821ad5000360804a08016750071a481920803b8900cc98838e0a485c026c048c14002e1878d8000e0824ac10002cc802208018d90e54888002993af4003c082b4b90000dc800a08024c5045a388032081fb9100152c801c08000830de444805a3e2de8001e,
  0xf6e8c0058080031d4ecbc4805c09a5ec01360813ceb0001e0840a36ec9c016c021774002a1d0a60000c08077a70002e8803805faf80016080161b1b669c802c081a0e70006d4801c0802d71003c24803e5e6ae0000a0801085444ccc803808001e7080025700fd35006407272c00b408004c11476848054080141b118fa4800e08550c100003880a0386d1800182a09780032a7fe6c001e080033b010118800c5baa80012a0493bc0066080392f00dc20804e083a3a300011480380f51740054081e38f00007c802a083b78008a2283bc003c383c4400ee0812d550013b083ec0aa00800cc2a7280007e2eed7c00180804e950025f4807008009776064a4806c2bfa7c000e085d797000080807619ff14000c084aac50000548020134d1c0030038f3c0006080016f080062300b391000a081833d00180c803e112c40008e096f35d00000c803e,
  0x81d4cb00015c8014276d7c00240a092400280800449080046300b16d004a7c21a0000a1261d4002c0572cc00d29777b002820808c3b0020e4808e08004555b9110804408019510cfff8808a0801a69033cf480663572a8000acc1c44000e0800e4b001a0880727243b4002e6debb800ba08005fb00b25c805c05f6b4004c04664401d0080120d06ffec816601a92800bc080060700db508052080127d0389dc80260765400022080132701256480140801127337ec480d803a2a40016890f58002a1a117400b40800aab01781483e00509a400361b5f50001008101230028b080260801db700c13c80ac0827bab0006e480420800c9105269880320772cc005e38ad08001809565800560285440006080007f0206c0802a08062d700d42c801e529850011e08000b50b622c800e0822e7d0008a88012080f2ff00058c80b4127474012c,
  0x4405fc016208001c97d574880120808f69007754800c4205b4006a23c148003607f3d4002c52da3400a022161c00141533740040a41f840044080038f01de0c801203bb100028080009d137fa0809c0312d800060801eef01101c800c0272ac0006c7d7a800aa01d674008221c2a001e60802ba9005b5c81aa080006508000c1081241013e0eb734003e03ad18002a080d4930006bc81840802b6d02f88c80cc080085931be7c8038080210d00b824801c08016bd002a8481f8080541900131480480802f8300446480080800185427aec800608009c7006cd0802808053870216c080481a8bf00134080004703b9388060080016708001a50a059900062c284c00660804c01003ad0803008051230007d0800c080052f0056f88006082b931000074800c08007090b5874802a080052727dfc0800c08c5d8003604c90402400801ba7002bf4809409f5ac300000c81a408009ef10ab5c800c,
  0x8012df005ba4803e0ca53800463d331400960802ea3000a20802402ab28007e080010f049a4c800e081a22d001c00803c0888f800220801e1300df2c802002bf640028d6143c002408008bf44ada480960800f5b005dc080f008000bf54c3608156080022304358481740842ad90002c48114080008308001d30211ed00a806cf5403380800eb7062b54801eb97a180012080058f051004800a08001b1019d7080de0800b9308b6a48098082664b00011c8006b2fa9800660855e6b00002c802a08384310000f8801c0800d4f05fca0801a0be12c900000480c408032ed003d7480e6082784d0000b880900801837003b48c07cbbea8000b4ba430800020b56dc001208024d9076a3080461aa444004208ab96100006080200809a4f0013608094c2a1380050080069d28c498800a05ef140066042018009e0820f230000f4815a080019900b0588062025424013e16fbe8011a0cc56fb000004833c,
  0x8008cb01bc248030080aced00057c8072080006b0444c0800203812c009002c17400ae080051708005db0050c100fc0804ffd0056c8832809bc2800f20801367009a3480283bfe8c001208072d70052e0800c31cb48001e080c6910039cc80388c37dc006408003df012a5c84923293d0001e0ace5400020e24900016080103d0300e48056030e08001c0407a000ce08112b1003914801211bc60004c23317800061d7dbc005a080197911cb68803808c85a300002880220830dc30002ac804a0801e6d0151c0802a081bb5d00143c80300804f1900a7b480460805fb30129008050bddea0006608004c10040248004084000300015c803c03060c014613733806360800b890684348052080152b00b2688012c6ca8c007205df9000120803b89000bac80060855e050000c080320800fa70051dc805a34c468000608cb1910000948078045a94001c033ec40030,
  0x800241035380802e080653900edb486000800e95004a4c805006cafc001208008833217a0800c706ef8002a0806193000614800a2f71e000300808e790007808008019e50009c9fe7b8002e080058100e484804e08005ab004440807a08001c9009efc80580801af3016554812c0800c3100176480ec080e8eb000dcc80780b58bc004e080031d006160800a5b97dc0012081ee80008461c38002a01c8a4003cc315f4000a080001f08002e3547ab9008408f6c47000030809202175402dc0e90d402da60d1a000f8563cb00004090b401000018808c080352d00a9d08024a9de880036161f6c003a024c48000204583c00640827ed700042c801e069420001a098f9c0004dba2e4001208048b9000780803030d560002c0800b1b0037e880e20800d030d2774812e080002b1a2b38813822e93800ca4575840122d6e920002e,
  0x1a0b4013e087db390000a080b8080063d14f6d080b408089ef0006788030a39128001404094000c604d5e4000c080a0b700019481de05a5a001b8082b2a700073080780800133a07300800c12d628001659d054002c08032a700b3cc803408002ef35f304800e238ae000d66765fc01ee080051b015238811a0837f81000044801c024aec00480800fa1019d1c80a8080024b011e748012866f28005c08008e11a093080640803d750014588096086dee500002480480c5d54002c080244d000b4480524af010002008001f70a54f0808e08895c006e08000df03d6b880040800c83004e308050cc56b001240c37080014080015b080028d02a3a1000401b0d800180803f7d000378801808049630010f8804e080041b04239c801e080005308000650a9561005a0806fbf0008ac80300803fcd01f404800e0fa85000846344c801cc080015d0d6590801212821400060803d910028e08050,
  0x7c4a000065c127c0006080035908007f7006109003e01a90c002808058f900b574800c0a2a14300000c801408007570035bc80b40800b2900f68c80243f4db400300ba7869000004809670f54001b00802e5701df60806c4d6a5800d843b2a800586c5cb8017008018770457188040084a6450000a88054080150b0e0ee080f0024840000c100006b8eed38803608038b70013d480322b4b280058080193112a428801e0cdecc0030080035503348c8156080020b8a3d2084040800edb32903880181740b800cc32ae5000040801c8d03511880260bcd04005a080235301e11880640801c55001a40802c0800c6d001d08816203b29c0006106948005a07210c0018080179f039014809a08001bb08003a9019981016a047a440090080429d00eb8480340855fc001e0804ea1004b78804808004a90563e880240804df90058b0807208016d303e9ac8006080052902976080962e242c002c,
  0x8008f500268880140801ebb087ef0806450bea8002408005770033008038080bc7700a1908148081bd6f001200818024a500003e08001e7c0115480420e9200000c09ff94f000008802408047bf0049a0800a022ecc003e074bd0000c05a18800301fb8c80058066948000e0800fd1007984801215fa180274080018501974082ee6a4a9c00660800fd304c158800c0801885069c00801a04b82c00540801f67104f24800608007ed1e909880360802b3d000efc80129245c800180804e2b00050880101bd0c800440807e61004750804236bef4002e080015b00be50802017c0b0001008001d364f3b0800c08003fb012b88806230da84002204a07000d281b754002607ada0003c0800db7065338804e101efc0156081cb250006e08390080368f02d38084de4565c4003c802eb4002408f0a0d000024804e0800a610668b88006080013302550c801e,
  0x60bf8008e0800493008c4c82c604145003900802593000a30807c1aa858003c991e60001808000a7080011b2151f1003808000290dbbc0801008025bd000ae080244b0618009e0800a310818fc804ca3e3cc00920807ef7001ae0803a08015971791e48006080002f080061f0765610006080648d0017ac803eb2ac18001e2ffdec000c0803fe9007f04801008001b1080026901f5550062080006b080120809a08068d7008ba480121000035233a48806c364410003e08017b31aa25c804e0cec38002a081603300247c8004080652f0057cc801e8a54c0005603efe4007617479807e008000c708007bb01e1f901620755c4005601cad800106acea8000256d0dc002a08000bf205a00802801cf500030088822b000090802045db1000300800f250046d080120d6dbc007808027af09856c80040ed2dc001408c3f3100004c801c39bbd400260803bb7005938801208002d7900b2c8046,
  0x157e840038083a6fd000194823a08013df087e18802832974800b0081b9b9000088840009b85df0000188158084fbe900003881d411c8d00018084864700034080040806b75000228802a14a924000c0837ee500032480060800371006fc080060800727007e6c8008081f73f0003748048080103f0200b480040800de54606d4806e28af90002e17ace4001a08574b70000a0804e07dac4003408002a1937e8480660800b9b0646b080302d4dd0000c08000ad12d578826cd7ab00047402300802b00a5528003c080125300a140800208509a5000044800c16b8bc001c08001fd61a22c8024080179b00d95c801e08002e717cd18806608007db007c748012080744100577880061eb574008608028d900c8208006b3c434002208cdc69000090800c0801f0d04f3f880660801349000edc803e08030a300dcd08064080005908cb98800627f63c004a0822a27000068801e12a924009c0803e7700bb94801e,
  0x800841003f9c806c0801bf70a96ec80600805f3b000a2c801a03e098001008008a50e08f8802c080010f700fa0818408000fb028cc880c60812d9d003624802c36a61c003a085759500030080261a2f0c000a080286100d3e080aeb794bc0086080127d001ee8804c082aa430004e08026084915f0001e4808e05a5b800ce0805f5d00100480f002f65c00700591fc00300800cf10ec0f4812014381400b408018550e942482704ac0ac005010a63c02100800a6f008e94802a038da0007880f21000a21d0b240072080f82d000ff8805e9beb840024081d8a90007a4809c080c01900026480180800b9911703c81582fd34400340801fff001b9c800808006550cc6348034080aa3b00249c80148dc8e40054063904001ed86d400052363abc0020097e04003c08009ad333f64804203d460006008009554d2160803a08041bd002cdc80a8080642b001af480c0,
  0x801a11097800801e097715d00000c808409bab400620835adf0006f8804c08006470e4c6082d808005110040d08052893ae4004403b8c400122eefa0000c080019100a328803a0ba054006208002c50066b08064c4bf18013808104b30007f880680eca9800cc029050034c080247d0381188002080d28b00025c816608033ad0779b88030080220f005e3880080800fd122bb08801809db58000608008f59865248060039a4c005e0875c430000608018080157f000f30807a9c0e54002e08001eb009ba08048081507f0025508042ad5a94005ad7bde8005c0800577003020813833aed001320b72feb00000480f60890ef3000020802217574c0018081460f0030b4804e0800305008bb0800c048c48003008014e7001ab88078080401b000ac882760b8e840050cc284c0324080040900cc8c802408011fb006bbc800c052e14005225bbd0005608007cf002e548040,
  0x817b85000200801004cda0000659dbac005a094f20000e0802f0505b97c802808de7ed000054800e07026800220813aed0037d4805a08009d903ea6080440ce2e8022808043e100083883ea1aa53c004c01ce6c0032080014b4f5a8880400811c03001788806c102ba00050080202d063800802e08006d32eaea480184db4f4002408000ef080013312c81d007ed2141000301dccd000081250c000520a146e100000c808a406ed800201e4f28000614137c000426ccac007402ba6c01c202d0b801aa0a9f3c00f6099368000a0800059080023b047c3500267c5238000c043c10005e7370c400181190ac00502bb0bc00460804c93002ce880722a62c40140022bd400660770680442080076d181134801208008157291e080b408057a102362880440800b03299690801c08013d50055f88020080276b000c58801c,
  0x804771001b588064080003505d750800e60356c006a6d48e00192b8aafc00e4039a4400f80806f1700f6d480280b1f540150024774013208001390284108026670a7400460807c67007158800c080a3e5004b00804ac1cb1400120835017000478801608057470086948008080451100df24802a7b16a80018083c90700009880360807d03010204800608458450000d0802a5eee440030080121f400e8c802211989800441b0df0004e0801cb700dc3480cc03e92406962bc9d00010080f6cb00021080740800bdd100f188004ad16600036080df99002154805c0803d03000f8c815c22bf440070080038b018f9c800808021f10009448064625314002a0800c9500bdd8805a0802fcf0295a4804883439c0002a87270008234b93c00060804aed00ea60804a0805f990071cc80400800971005ebc8048094b9c001210000f10eb338803808000c751aa488054,
  0x41e45c01da0800a99358c9082ec080e3d10057d881280800751031d3880600800425024cf880180800607002b18800c080059f1598208022080554f0003248006548670005459d1c8000e23ef7c00100c24cc0024360ccc002a08040bd00057080cebccc2c003608036d104347881fc080008b058c5080500800815010450808a0800527015b8c800612c65000d008012af02b35080200740b00006082160500058c8082081cc1b00096080260817ae5002a148028158514010405b79c01f60800241941b5080721d63c40008041b4c001c080344503d2fc8030a0c9ec01c208005a700b1c0819a031c3c0118cb9b74020c07102c000c7f8d2400060809199007c6080220801319064554801208011a506c9788024080032b09cab0805609309a3000034801c080795d0002c4800805f794000cadc25400060c971800481f0fb8009a0812a3700150c839e,
  0x43a760002608093ef000524801801c6f400163843780014080022300f8b0801c080c86b000468807e0800923047364802a08001a546066881100830b050007488016532d940006019b90003c0ccee8002608005b30a5fec80100806343001bcc8042080e37d0016f8805a08000a30380f48014080033b0eb58c804808bc9b900001c80580804fd90006cc802a091a51100001881dc08f054d00002081ae0806d5d00cdbc820c01cf4c0016080033b010140805608007eb03f494803a059d60000208119a7003c1480280801471002364801e0800067dc2f30805a2bdb4400f01afcac007a0447980012080024108003fb0126c5001c080069d079a1c80420800c5b00d128802647492c00a208490a3000188811408011832a4270805a0801fff00233c80a83c96f400b408164e70006748022080025100a740800c053448006008014b104b8e88018676d88004e0800e35075894802a14e54800d88dcd6800aa,
  0x21534001208031b102d49880140811a1d0015b080ac4dafa800e6b5a02c0180082c7a30000bc802e08000950478b081580c3ec0000a080146f05d024804e08000d30ccff08038085061b0000e0823a0291a40006087ab8d0000208342080064111296c80040a212c000606ac080098090babb000028801c0808a23009120801808012df000e70800271554c00a608002653d4460803c081d12f000168806e0dd5f40036a505e00088080017b05c2b0801208030c700fc5480060ae4e000185387d0002aba59dc000e01ba00001e21955400280800c31002b8c804204ab5000722d16740056080010708001a3166ca1001c133338007210d8d400b616d288000a205254005a08047e1001530801209a4e9b00000c8050080004f0800083cea3a5008a080149f002788839c119300028e0800dc906649482d0080267b0007248004084a9ff0000cc80420807af9002088800c,
  0x4743c000c9d02cc001e08000890ddfa0801413e2d8003408cb189000090804408014e703ae28801c08001d3015bd08012046ecc000c080081501b8dc80aa254cc002e60816f13000b9480c6080017f08001df00ab19002608030d1033e84809a2aaba8013e2bc2e4021c08000171b509480689ef3d400820800cb90115e08080080125f1aa02080241fe808000c08032b700b680800401f218003c8b8f00000616e414000806419c00640342fc00861b46f00030029db00054cb73f8027a03126c01f801ef9c00bc78b7ac00282c54340002084c3db0000f88042080dfc30002a4800c08002f9cebef4805829507400142ad5c4005408016a90b3cec80421d02e800360800c914f9fe482c2bab77800c20804ac300a39c80e80e4dbc00144101340010080019100ff3c80200dc52c000a080062f039f78804e,
  0x345a640010289a9400300fd59c0012082dca7000348803003cdc80050080944f000778807801afc8003c023e7000ac08000a71214e8801e0800359004704800e08003b9d28a80829e0804eb302bf8c82e802586c001a08007e100afc080409615c000980bd290001808020ab0695608096080139f002144809c267a3c004e0801d09001120831008000bf014f40802a34049400084da41c00160802b6f01b51080069d78bc00300800f430054cc803e08002ab02726880300800dfd0651688054045d400064080ea890001388006081e5950003b4801416813c005e01c5a800b07f3c180316080215b002a8482720805aef0054b8801e65f14c0096021470002212075c00b608014590048808028344c70009808007cdc776008060083439f0001c08066078e7400a008709730000b480180802e9d030a8c81a011812c001211d5600016,
  0x854fc001e080067f0027c880180802b3f01fe588034080014b047400802c0804b13014cc8803c08009c70f6850801208144c10005448016080030501f560805a021a440042083418700007880ccd48ad00006169cd400ea081dd5f0001b0801240d1e400240ddeec004208003730042c0803c0873bdd00004880da081d9330001e4803a08004bd031560803c0847bab000078823a08d6ead00003c80fc3565a402d003d7940300322a9400080fea9400e86c249c000e0802a9d07726080600800e8f0e57e080180803367012950801204cf1c00240799fc00183b66bc0060080050b003b3c8024082522f0000ac800608099cd00028080043851b8008608b1a400040802831005e2c801e177f48005023d878000608187d9000224800c084a9400b8080091d0ec22c80ce080025706c5988054080011545f350807e080300d0010f48046080021d01a748823a080035b02097c80bc,
  0x802329003994800406314400185b1e44000c080047fae03e4808001b11c0048660f44016005d51c00420801a2d048d0880aa08001f7011d0480220813d8d000cc0809e0688e40036140ae800e208001c10800443022c2d01bc0801945068034827c8c2bfc023a080011508003f50384f100020dbf5c00101c0bcc001e08010791a43308036436a94003808001e7b65ce480600805123001cc4803a08054b3005580800c192d0800380800bb906f158800c08041930026e08078080030102b010801634a46c001408001910ff16c800a0803f650004c880080b0cf8001c0918c0008c83a608005e164d840222080154300c73880207330b80024635a20001e03413c056415576401d2080031d05fc288054080015108003c700cc310006080654d00390c80147459240024080175d041b7c803001d50c004016758c0078092c68f00000c80802f13f40018,
  0x8086f500728880f07d52f800ac0800a6701bbd0800cc3c2b8009008083290029888066080022d1284b48018116a9c003602c4f0001e01bfb4005a0803a79001140801a080191b0ecd1c8460080056516e834800e080015d08002e3031cf1004c0802a83001128803208c83c000a080613901d3a0801408019cf01dea880400800101020bf88024080f5b70003f080620800af3519314800a083febf00004880b608008ef039f0480100800199011b5c808a08009a9030e88800e0656fc0010909324007815432c00ce1b6cd00018089da5100004080900832a0003a08209a50000b480086dca9c003602b8b008702a5ef0006001bbb000100800191741ed0802c080207d02c7e88004086ed8f0000308012080009708001850e022d00ae98d270001a477f5c0034afaf4c004208001f3017850800c039af80008a5af5800220885ce500006c802608000a70f3f98801c08011fb002a008002,
  0x8039fb001ec880400526c80168452238003217ef4c005a624ca0004e03a93c002896ad1c0062529450004e080a175003a3c802a08029e3001040800a08024d900cb3480620802b130031b880dc150ab0005c0820a550000c880180c2f78007202855c0024080e1610002548040080f7510041ac804a31ecf8003c080033b021ef0800676aa6400a00801cb500fc0c802a0397b0003c027df800800802f51000a5882761ca93c0262dc2f78004a02174c03340801b7301a49c801e08006850586508002080de4100016c8058080232f0f7be48032081d13d00029880660800bf50b6714807c0801b47035964800c8bc2fc00087b16e4000608002a5061e808010021a20002c080e6bd00639881ae08448f100048c807808724c0024d76a54000e0219e8002e08002f5080065b0088a50026080006d080024b041d110142618f3c01880801fbb012dc4808a,
  0x80539f001cc4800c0804255003cac801e02ba080076a1604c00f208003fd6151b8801c0801f0d015c9080c618e7b4008a08001fd13ee7080200800125ac53508066080e6810001ac800a0800a85005a908014c84bd8004c081c8c10005d08078191c40001a08001cd53e84c803008000ad08002a103319d002408000b301876c843c0800503094a0481040800469084cbc8010dc2f8400140803fd30062cc801e078ce00006080065300674c80420800409045d30803408007130358c88254b13a4000600800517a4f180800a0f612c0080080749b003de4804e08001511e6e50803008005a70051508054080281b018188804608002ab015c9c8012080041914abb8804a080184300a6348004102c9c00200c3a64005e6ec880008c613a080010c18a680054080315d0073208056471e54006408042dd008a84816843eb94004e080a0df005040826408003b915bb9883840242700002080b07d006e848012,
  0x817d2b0001e880ca0a395c001408068d100de04800a08085a900352880420801231002b5c82d817303c001e9960c800061898840042084ec0b000118800a093c69700003c809e073a68006665ed5c0078080d211000424801e0f8d40002a34220c007008000c50bdf6c800608012fd2ae40081fe080096b008124830008000ad080017f03866500505b7aa40016080018d2a00a8800c080031d048f608020b2e920010c0800989050748800c23589000260326fc000c08685fd00019c80061066c000a801bb90000a84bf64003808029750009d4804e01b470003c023128001c081ffa50005a08080027620000c0478d8002a2ece6400660844a670000388108073948004802e6a80070080060d002fe8807e24111c017ccdcbbc001808004cd00ad7480703a062c00d808097d30016bc844a1f27e0003c95a888000e,
  0x800b6f051d8880160c93b4003c0800eb7021144806c029acc00021b3748001202c024007801da4c000aa90650015c08009253cc228807e0268bc01340b2d0c011808a30c00aa02501000061f226c003c054ebc00280804ed70014048474080058f133b3c81ce0803d6f00a93880267f3f340052080042501f60880980821157000608801e24ef24002a2ef2c800180803b8100c478800a100a94008c1a62fc004008002cf4e945c803e1edab0000658604c0004039bf40042080003b048fa8815e0818e4b000244802208097b10011e88008080524b034ca880ac0819cff0008d0801a080002b080003b05a105002a23279800520800223080037100a14d003c0abd4403fc08002e701d19c801e026ce8004a08003cb965c24802a04c130002808021e5000f008008149db00046088f015000084803c0801229016ca4802a0856bbd0000788020,
  0x33777c003203e488006c0837d810006408036089dac90000a480ee080055d539c5880bc042e00032e91461c004a09163a70000108052080101f0029048020081cde900019c800c0812a0f0002fc807c03243c009033d6a4007e0801b91011700800608000a308001c91daaa5005a08125a10000c08018035010020405e27800261041140058080010710566c8020032c8c00664400000006080043f4dc3bc803a08003cb6fdf80802004b140019001da6000c6b357c40002080079faf2df0800c080038b2d3d78806408ae10005a080030500dbb4804e080006108003730475e101c4081a30500008883c608072a300316c814408fb92900002c80700805fcf0124a480180800611003294801a08006ad002d8080a0080ece9001bc0800808002dd00cef0813e047cd4000402244c007e08000c5d1b7d08036346ecc00121a4ae00042080235300a8cc806608007f702fdf08050080521f0275b0803c,
  0x8043a50004c880b008065710006c881960800a750060cc825a05f948010008000a708000e9046b790024019e9000540801e6d10a6b8803eca0c4c000a20000078e49288066025e6c001a0800e3503b798800c08000f1287c60800a08009a30f5f64803e04b9d0001e081466b000464801c6d437c00a204f2d801be0804bbf028c9c82da08002570893b8800e0809953001f348048080018501126c8010081d9dd000a14806c08043cf00075c80909103ec006208001391c53e0803c028618000c080009d275e1080300800f5b2af0d0821a080fdf30001bc80f20800b47001f188046080b8d500594c802a0f0ee8002609dea4000a3c81d800321d2acc005a0800827044d4080521f6f5c0024b93cac000e813ae8003008d3b9b0000288084080299b09e7b080240803bad001d0880400800907014d1880480801e0709b2c8802657901c00820805e57001368804408000b5040060801e4ca0a40034,
  0x1c0bc01020b6e80006e3bce6c000c08025b10034dc807e2f30f0004008001c917aa50803808000a708002dd0df8e1005a080020b080022d006d9d0004037bb400ce080788b008ea88046080af0900657c80120800c2500640880360801bd9000a2c8080088264b000154800a197328023c01976000a00803df3002d608098197810025c08016bd00724880aadb38e40150355504002408012b51e88048004081d27b000fe4804208005c9002c1080cc089acaf00004881b21571bc00de0ac4680052080028d177054801208066950002d080a23a3a6400422a8088002008000651452f8801e0801693000b2c801e0802a8b0007d080a00843c4b0000f080500800c735f4f1080400806be100309080bc0800ffd001288807616e144002c503bdc00a808000530b456c81ea0808cab000e70801a940e14016e9d17e0000a0801d9f00c504801803693c0066080026514e830800e9153a4005e,
  0x8038410089a48102080047f023ed880167b497400800e342c00520469f800b0080b867000b78816c86ff4000082d6ef000dc022128002c08bf8bd0000208076029e440024834abc0014028864000c0800e3b2c2f7c800a0800f1700ff78803c03246000c00800a6301b2a080f694bcb40272061a9001e60800e2f0583cc811a2330900030545bf0002808005d108f520808c08002e702ea68800a1bef7c00260ce0f800ac7512f0000c396a38000c08006cd4e8fa08030027e4000da1af644004868f84c000c0ba58650000048064081306900089480d80800305013d1c80b41fcd7c002c08024dd0094248024081ff19000d84803608ce50d000088807612c504007e0800a490097508048080c71b00870080bc1eedc801361345bc000c09755400bc0ddf44011208033a3001f3880e60805e27000c4c828c,
  0x8034a5000614804063ae6c0038bff4940024080201b00385480120802113013a08802a08019510ac24c801608000bf080037108308900485822880054100001d080004917cf410068080015100f130800c080046900cf8881780801a930bfce88152080035b080067f005c5d00d8081903d0000d4803c01a924002e3591c0000c080254f00307880748c07400028080121d0ef67080380800bcb005600830c08000b3016fb8818c080010d358f908016080050b0c0e94802a0801c4f030150801e080082901302c8006080186707bf48800e109da4004018000079fb034800ea0ea9000f02b8f1000102c65b000cc1bac6800560800a1303c29c8066084dc03000140811808009e3091050808a080004308f16c8086080169f0079708076118d3400b420ce5c007a019b58004608017cb00168c80380baf34004c2ad13402e8107c4c002c095ddc00b4080993100468480e208007c9001d408074081ce05000a5880c6,
  0x80a3510008948012080158f0a4010800c021c180074091b1270000108018080002b0632608046080033b0977dc809c0805003031cec804a0805e21000878802a0483d400182cc60c000c5779fc0028474ec4007202fdd800440800e9538ed3080160ebdf4001208080c90020a0802a08035410104c48024d2b34c002a9249300024058e78000c08008a5006450800208013670739e4801002c85c002c080958900019c803a080003d0621608054148c08001a0fa2bc008208002a102ea4080149661a8003a020f4c004208023ad001b60829a6b0a6c03f008276ad0007148270080097100ec6480bc08201fd000154802a06f560003008000530b54008012096a4c002a0801b91122bb880460800a9904ccd4800c080e995004b6c80140801021020764806003f31c0054080a5dd0035e48012080cb71001f90800c042908006c080060d020440801c8c3ad8001a,
  0x3285000d8098ee0007a0821a2b00028c808408027c5001f6c8018db742400420800a1300b33081184407c001580800aa9800c3080d208066f500793c800623ea2000220803ff1000ef4807802dc2400380800a6700842c81800822e850008bc816c0b3ba4002a0802527001230801a0801d41004aec80c00579c4000a08004c105d5b88042098736700000c803cb68674005a08013f31b148880020f26fc000c03f56c008e08002dd1223a080540800115107088802c5f236002fe08050770004bc825e5b1988000809d108007008d258004a2419dc00180800c95040534802403d7cc0006080016103206080580de0f0001a703ed400228540e8004e5be474002a0800e3512091880a808000c1b7112880b6080052fbc7934809c08df97f00001c801019c3ec008c67310c0672080087105ffd8810c080022d080062f00ada1000c0804393032298808a,
  0x1d56dc000c0808867001b748066080240b000680803a2f6b4400de08002590d7670802c083dfb70005d8800408004271226108056080283d0e6074800c080005303a5ac80300800b930016fc8072096538001e08004fd01135480a20800139017488804605ba640006080028d08bbf0801208056ad00960c80020876939000028801e08059f50002bc808410decc00c00801271000c7481f205ce00003a080364d0043bc80d40800137029c2c802805fc4c001a01c4e000b80804dcf0005d08128168020031208366dd00005c81000801a03000dd4800806095c0042240218000a341f0400180803c85011a548036080021d00b868813e0808acb000564819208ff503000018802a0899a6700002480ea0b8ad000860801c4500945480f0252494003c297314006408001bb0b073c800c08033cb0528cc806c2c6db400200eabbc008a0b4400000c4d3c38009c080010132a9b08130,
  0xd17a600012080e1bb0019b4802a1d2ef8006c081022300091080e819ff80003e08000ef0533848046080bd590004f881c80803c89004c6884bc08107c300507080840800f2500451880a401e7600006080d99f00018480060c70d8002a080496301a1f4801e7f6378000a082f1cb00009c8062080bf8d000e608070081405d0000c080e4071d18024c08065930002a08068add5b0001202ecfc00340a8c1c300000c807a08011a101115080400800287077670802a08000c54a4c3c8012080303b009b88802c042ec0003c1a35280030043f58006608029210020d48012080ba61001478805499f910004c0c4c9801040801cb7006ef080ac0801279002dd8834e0818215001ecc807a0800815012908802a1456dc0024dae6b4011401df8c005e080002f0598c88038080094f001af8804c08064750021c0800c081717700022880080800f0d2613088018082c89700071880240b5d60001e,
  0x27e22400ca0b74f8000809ae6800ba083cb6b00032c803081f29c00a244c650029208ad88700005480060800b7b0f5580805c080075500f1b880180808425003428802e0803a6d01a5a4800c0ac7fe300000c800c0801147118b2480900800283011c7c823c05f10401da02aec0003a09e25ed00000c8048519624005a080210d0019f880260d571c01ce262a20002eb2b5c4002608012af3c5df8803c08007b536d90080a60800fa71df28c83f2099823b000010800608110f50010cc80220800071857b808018081f4770003f0800c02c5380008080296f00bc08804c0800233302670801a080541300175c801608001fd009750801e080045d01c11c84d60987a93000028802a8c3eb4000c02066c002e08003f1131280805408006b972d8a88038080064701a978801c0850df1000150800608000a70d5ce4803208000350f43c081260801b310093c48022091933f000030800c0801e7100361880b4100001f0df5308008,
  0x8055b700175080160800ffd4dbfd4804a0801837278c9080cc08004930d6b98804c0b514000180801af3001350809641847c022ad2abb00582125c8400240b54bc00060819f21000ae8801293fdcc00461af0e8001e020dcc0006549e400014025c28005a0b7604006a0510f0001e0456cc003c08687c10000cc805003bb7c007608002c5007ef080f008001df068f70804e080087199366c802608c58b5000058801814a128001614c0040006585a20002031a8a0067e0aa95c02ec08002ab50ea1c806608000c13b96408026080222b0008b480247ac674001608000b3080011535520100440800fb303e2b8800c029ae0003c6ed098001c0336f00006080242900b12480127009800050080033d011320802a083018b0001fc80040800c5b0032f4801e080010110dc588006080560b01f5fc8006021cf0004e081028f000fe48014,
  0x89d00002008034ff000d40804208837770000c4806408050ef001584806e08001f300aa68804608001f729d30c8140081bae7000454803c05c14c001008049e1024ccc80bc08002bd2be6948120084e1c100026c81d808001331797cc8212084a7cd00033881f008014cb01f938801e148074004a0800b23025b588012228b8400540800d21001cc48004093d73b00000c801a080950900c1f0806a1228d40018080bdeb000dec806c447d8c004e0800e7503f9a880ea0807d090007ec8026080238f01170880dc37cf200038080086901a4b0802e90a55401dc0315ec0028080018d013614808c9cebcc037e0800455074b2880e40592f0011a0817f09000184807e2cfd8000280add9000a4087468300008880040800329006a20805085f9400004080a715001cf8809c51e4000054080006511725880300652980048080055705deb8803c508b30007808001b708001d303210100fc08000b5080010f11e309002c,
  0x149a840330080232f0a434c80d408008cb2f0134803408012df32bf8c80da030e8000520801bbf00746481c23468d8014c0859887000040804649739400320807a05015b50806a080cd5b0067d48002074bb8000c3472a0004e4a1784006001bf7c00242a8c5c00420802cad000578806408000ef041eb08206080273503f06480fc30cfdc0078570bd4002205c118007e0801e4900326480024a69c800100fe2380006084e383000324809208027ef00110881ec0800dfd059cb0802408003b968fc4880820aaf7c014c08265eb00008c826e06bc7000200a40085000010805a2904ec000a080101f293bf8802c0800d8d49e970800608b5b6d00004c804068160c006e0806341000238804008000a7080015101daa901f20800053b10a44802a1424d000121d6d0c00020805a01001138801c080179f0c5df08078,
]

theorem S0 : RSFrame.seg 52065481000000 52065481997782 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010510404414110500114104114514114414410014410104114400504114114411105515540505155500114554114544505455554014511104154514541554505054154154155514555454054515514555514155555105515554415515515155544555515104155154115555505504554145551514514504554555515545150454515505554554015555105555554555554505515554115510504515514155554504554554515555514554554555555545555514555554514555514155555555455554555555515555555155555555555555155555515555515555555555155554555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065480991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065481000000 52065482000000 52065481997782 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010510404414110500114104114514114414410014410104114400504114114411105515540505155500114554114544505455554014511104154514541554505054154154155514555454054515514555514155555105515554415515515155544555515104155154115555505504554145551514514504554555515545150454515505554554015555105555554555554505515554115510504515514155554504554554515555514554554555555545555514555554514555514155555555455554555555515555555155555555555555155555515555515555555555155554555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065481 * 1000000 ≤ n → n < 52065482 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065481000000 52065480991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065481 <= b) (hhi : b < 52065482) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065481 52065482 RSData.cov b hb hlo hhi
