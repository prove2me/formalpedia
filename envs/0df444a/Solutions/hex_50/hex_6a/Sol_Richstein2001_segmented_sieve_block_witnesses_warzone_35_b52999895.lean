-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999895
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:59.217787+00:00
-- url     : https://prove2.me/submissions/3b8e2e29-e7fd-4a82-9890-33637d8b8abc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999895. Every even n in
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
  0x804ac50135cc80123de2d0000e05ca2c0012080299b001d508042080033b02c49480060805437001600803a14325c007805bcec003e0800301061160800a0802d4d000c24806229004800300665f800400c808801b208005ab0042d480d8080080f0169e4801207a3b0009408013873edca8800e0800db75d62e4800a048798004408141f50031d0801228d80401a208000250800043381619001a080bf870002a484ea322aa0009208007c300b08480ac0c74ac000802531c000a0800685187ec080240800dbd014958805008008db003ad88028080e61d0041e88008081306d001bb8802e080d08500167480022c42c80012080158f001ea480400812f91000ffc8002720490007c07f66800140800647049270802e0800f4f1154dc80060800503051888802c080189b005b70801808015830043a080a008003dfd267e0800c080165530c528804a3c406c001e080051100357880f408091670001b095ac,
  0x11bc6c00126c8c00001208086a700e09c803a01c8780020b785b800041cc9e0003008005cb02004080aa7b9af400583424d400d20802239028758801e0d46ac004e0800aed0bea40803c080051101d3288002046474005409a30c01120809ce30011b8814c062020031608010e703492c83560800ffb0514b88040c35fb8003208035170432ac80062782b80018088198002a08019990158ec8054a5a51c0012048e4800240800977003d008006082697d000afc8012023cb00010080039708003b900c69100fe064b64008e08001190f8808801a08022e500076c80460801591003228800e0803ab7001dcc800a0800ac100b5c880420806a670017ac8048081eb2900075c803008041bd00594c805a325c80006c022a580090225ca802220dc76405dc0308c4003808319f100061c804c080057701863c8002022480001608072b3003abc8030,
  0x803d75000fe4800284e4e800880800607002aa880660f531c000c086d97300014480fe0800185027a18801608000dfc064bc8012080217d006c188078635d18001e08019c700e8ec8006080038b083cd080060808df500029480140800aab0e5204800c82969400302c0254000a0874e9f0000f08050080f8ff00019081240801f4b000948805a080468d02fb7480d4080a3af0017ec83e808ae8390000cc81345073d401ba01ecc0001a08006410065a4804e8a41300004445068000627bff4003808009d90022348036080d7a100098080722cb144000a0801ebb06d9c880f017ec9800140800943009580804808001070cbe10802402b86800280800133177bb88036359034004a0803ba704031880400806f53002bf8833c08000e9072ba0809e08020ed004954800601ac6800c67fe6640088080011b036d8c8308080d957000184813c0800e6b047f04801401b6d400360e3020001e,
  0x55be2400300800a99001e7c8006080276b0cbcf8802e08040a30095dc802608183a90006b0808e3cd08c0014a8c284004c0800fa1024b94802c08032150140cc81367dc01004020800419471c24803e020bf0004c080007f053b0880b4bb92f00036c91bcc001a85b3b0004605c7fc00de0801c27178ab882e203bcdc001a080cf190006d080246822e8001c080029339a11080b0544eb0001205b38400307eb51c001810a74c0004080015d1bc1bc804a3ac9c000240800709006698801808050fb000928800a9242340038083c76300007c8006363c28001c4b738000607d25c00050141da0004001a160013408001e719340881b0aa45f8025008002ef0172688018071e98022a0718ac023808139db000b7c801e08003f100598880620802eb1086cd4802854aaf4005005de1400d20800923003af08022,
  0x19c3300010080065500723080060c69cc005a05583000aa0820e3300036480585e944c00a808000c10c2fc48198d85dfc0050082494d00007c80363c5200000c0aea91d00000880d00b908802000812983000b78807c6a98f0002a0238d4009e029b40003c0801e710027c880cc0edf70011808002d706df80800233911c0006085f5670000508028080079f0187e0803e08020ab0b350c80660822e130000688006080195101f39c802a08227a5000e0880a05fc598000c1246e00072080a94300d3bc81ce08004fd589da0824c08d8e6f00001880180816dbd0001f8806e0812f77000544800c08002ef005674810e5bf37800360506fc002a08217d90002a880700607f800a248336c000e085412100006880160800de7031bb4803690bf1000c80ffca000280874f35000150807e2068a403c80216dc0054069e3c000a08009ef88c0688002,
  0x80060d0d04a882ca469dd404c20804223000770802e0801c4f09ba54805a2b8de00006548f4c001a0800b9b0898a08064080015d00f258809636a2cc006208006fb002de880221b153c0014083ac9d00009480103f75fc001e0807d39009ae080060947040012080008b3e829080082ff620000a4276ec00c8080013304f4d4805e1c96800060183e40000863eab0000408000ad0325688080080388f0051b88028a8991800c60800af303917480020802db5001298805e2eaa84006c08011390054848008080010d1578a480300802395001484800c083270100044c8316080ecd70007808398074db000042b8eb80012080178d0cbd3c806e08000e508000ef5e6a99002408028030c2c008028080022d0800295013231006e70d5f40004080107300237c80200801003104eb48004080002b18609c807e0800e9b0398b8800608001b11b0a4480500802b1303ada480462d6450026c0559d80084,
  0x5344c00220802e3f002ce880180804fcf021b28805c039980004e03fe5c001e0fb528000c19d5d0006008008150bb030807c80c2c801340800a9300fe30802e21ecf40078473b5c000208000ad1b4220805a0815a5b00080c8004028e6c005a47b950008c0325b80010032c580030080d73f005da8805c3606a0002a08007cf0d8f648052080102502563882340800b6f025e008552322ecc001401a194000c081875d000b44802a291778003605f62402040801b9d028e04800a0802ff5085a4080060f7a9400840801df504362c80020810b55001da8802402c060005a0801d230908e4800480ccac0012080115900a800804425802800360800599221e04804c08060bb02574c800826f98c00d2489ec0003c0851f8000a08010f10018cc802a080010f08001671660210032133274009a08038990013f881044813c0009c,
  0x804a7d0008c4803008018fd027eac800208bed0000c0bb498001c04fb600096cf2544011023fc5c00040800a8501d60480144ee4ec006008019ab01b334801e28cd68003a08031270036e48002040250004046803000564dd0ec013e1db5e8008a080055d02254c84440a980402b81240f400e808000f1015054802003fd6c00160801a69001bc0801e080033b0068ac800608001fd01fab8800c19dd6000423285b4000c096ec4001404342c00160801ab9000990800c080071f089b38802c08001b1267680804c6f0078008c0850fad000110801c08072fd016248802a5b8174001e08780c70001388030084ff4300022880e408000650800139151da100c80802a2f04a33080dc0809ba1004e488008080116f2677d88024c343c0004608048ef015b048054ce900400560801ebb086de08664080a349000438811a080be25000324804208004cf0d01a0801a,
  0x8023c9009b20802a080285b008674807c512cc400560547180018379558001203286c0030099387f000014859a080cd1f002f008018080275f003170802e18945c0042080002b0da9d0803e8c6594000c0ce51e5000004801c0803143000b64800c08015bb003a4480120801faf016ab8806c0800935368fd0806c09af1f5000018803e08010c100100480640800083080046904e2650120089d7b900005482ac080010700f59480120809af7000528803c280000308000258a0fc10008056fb0005208a624002a08004e1ad9ce880620585d4000c13b39400840800ce305dbbc800a083fcb50000c080360859bed0000cc80200800949039634807c087258700006c81ac084692b00005c81065ae47801944671500036080080f0194d480e408000d30130c4801808028d50d237c801e0800101080028d01c85100b80846bfd00018080a20801ca30040ec83500814dc70010ac813c0cf2dc0036840ee8004a08004090716a4801c080454103186c800c,
  0x8133bd000a208086082b08500021480100803dcf000d44804208006c50196b0801208f2ec001aacb51800280801e490c16c8807e429d14001e0800e35007f5080560800035074b6c806601ba48005227d98c0050cd401400280801567000fe48006082aa2d000078802a19868400062818c800143db59000900870700078080023b1386e0804207ca6c05748528c402180808d0d00d7b480180801597002d94806ac5cc40008009aac000400800eed0276c080780801181022d1080482949c0000608002f50a7e2c801e080098500241880a4085f28d000130801e080857b0050bc8022041d90002408001fd08aa38801a2865040078080465d00dbc48072287860002204224c0032020c7800160801e171827848084080149f00cc84801208000b5114ea080260e47fc00d60c93a801b608007cf01b60c80800825c3900070480d20388e8003c,
  0x3b20f40046080028d0065b88084080d2fb000240815c08000890443b8802a1925040002080bb9d000490807657c9e4003e05b2b800dc01e450032001db10009611050c001c41bc44000254726800a60800bf52a7fec805c080036d03e3cc8012081cb7100154080a009588000da080f2bf000c64804c3450b4000e080e17f000688801018b3b80062080124102128480be123ca801b008000350800095101c5901282264d8001e0807703002e7c80460800f670954c0807a08003b908004e10078d5001c080111501377c803e08a848003a08008bd00936c80a20800c5b009de08014050d88007838571800240802605001e808070080162510c02084b2080275502c8f48024084ebc000c080336b000e9c801609e6d0003eb3cc54000a080094d1046a0800e0801c1300176c804c03f3e400e437e74401e6082793d0000d881e208001c10111ac800c080a80b003874802e,
  0xb52870003c082090b000d0881be220e64000a0802b330006d8804808021a1002f58803e0239a4001e13a960003008023b1002a8080a80802737000c50866096a91000163d5c540002080a49b0007408004080004330dae8800c08028810009608036861da400540802b3d004104800e49f810002e08180e500168c808403eb5c00080806c2b01d75c80165363d0003014a63000660800089032d84829608057b5000ce8806c2ec2a0001c0800ffb0150788072080d1e3000b4c80060d4a4800b00803419057f28801c0f92a000621b75c400820800cbb00aa28800e0832341000314806406d5fc006c5e7fac001e100920001a08006d337780c80840c9cd401da0807879001eb08006d2661c004e080504500299880060800aed02d46c8010080002905e4348072a9390801281e345800fc08207000e80800493357060807e08006852312ac80c8,
  0x2097880046082cf7b000264800201c3b800580869a610000d88014084d70012c080268103c3f8817808002b3067a588050081e3a90015e88094080146f04908080028f4d0401000767dc008428b03c0012081f2bf0002d0800ec0b16400060ad318003c08016cf272f908028080033b488be08048622e9002240f7d78042608000c17d9e9c80789db6ac001c099354006c03dbcc0036080b705004b3080b408002a5016c68802a0a447e300000c8012020790004e14c88c00c20800737064130824a01c05c00120b07d8003eb4094c000a03ff4800440805209001c00800a080cb9f0061ec8054061fec00120801777197b2080120801aff000cfc8006080263b025c508026080258100c22c80243684940042080184d0059c880cc6f58c000be080078d0412ec802a0f4bf000800b6930012cd4ef5800340800aed08fbb080c0,
  0x757a800420802d890067cc838ebffc88005a209ea4005c08003b9409f84805a0810ccd0015b8803008019ab013b088016297d2c003202a968000408023d50007b080864c68c40016081cb3b000e8881ac0801327000c408126080008902fe64816e0a3dad3000008800a0396e4005c056e64004009065400e623f480001c080a41d009138809e0fc56c003c826a2c0028942b040086081411100078880a801b89800dc06cc90026a04a0c400ea8ca678007e08000112f3d0c81560800313b2f9e0806008098fb001da0808c08003cb008ff880166a656c000804106c00cc080094300b6548132080352d002b10816c084d1cb0001388002080602f00f4ac802e08001070641b8809805d208003a080013d29da748032023410006605342c008a547bd0001e0a0ba4000c0800f07003fc4810c0801f911650e480200861b8500007c8006,
  0x80055d002f88800c0801675027510804408de6ef000038803cbe7ab0005e0800841002664802a080006d608d008014076d38002edd106c0054080141b0030b480560807597000b68805a085d83500006480640804b85002db480360813f61002ac0803008003df2b85a080240481c800364d16b4008c080cae500046c804e08020a110448880160c363c006040e054006605514000200a4780004c0748f80054679a400062080298700123480cc0800083091edc80760816a950012d8805c881d4002e00800061025f8080480800fbb003c308008b71e200048038c5001d8083d06f00006080901f998003d408027d10036b880a60c04d400541800007080006b714aa500540804c550023c480442c752c0004080195b01df7c80320805fb3002848804c081b1490004b080020ea4b40046676da000025d48ec001c01fd04003201a780002e08014cb00c2dc800e,
  0x25d4000142f1538005208001252b266c812001c6d4005c382fe4005a034048009a08042f1002fdc82360805b0f00104882b20804135003a1c82920ea4e000081830d000181a88200010200000572024080027aa1240012080057730d888802809dd280066082820500066c80bac7249800682e49c8004668fba4001208003a9080040f007e19000c080068313fd1080620eb1540078023f14018a0e5ba8014001dd9800640828aa70002a0858a9cf7e400d815d504001608003b90800493008d91005a080166d02169c801808017630e96f48038083df2d0001048052646a28001a72b8e4000c08013d90010f4802a0800b5d8459f8802e0801ec703867c80240800e59160a7c805a0fc78000505a30a0002e0801f7502a33c8048a5c1ec003008005bf010be4801e5ca828007a054e2c018c080050b14e5dc82a069c56c0472,
  0x8019310c3e94800e10e1a0004608003133cc174803008013072f8d3480360800f250020e8802408162c5000b40802a0800da3004d64800c02715c0014082f9e90003c4800a0800e5d00e1a88024080008b152f708036083dbd70001148054080793f0019d4801a98eda8002408002391a0cc080340800827080083f0021d9000c08000e502574080425b890c0020080275308d40c803a0800293040c688014716560008206fcfc004e084df2f0000c080380800db7007bb0800a094e40b00000c803c089485b0000cc8164dba3e40550080040705c6ac81520dd73800780804e91024ed8800603b24c000a359c580024080013308002330122a140c80800089029b30800ab97ef40012080011b1e99a8801e0828667000084801a080089b909c9880220803d6f000534800c0cecac0068025a1400100804f7b00614480d4beb1ac000ad663e000020769f4004008002ab01a55c80740f9e8c00100800c4100b004802a,
  0x8005ab75d208804808558df000188806c5e9ed0000a0806c8f003714804a08028810007888012080ff8b000d3c800a2abd300014066598001c030ed0002c0802e930005a8801c0800a7b354000803808002e7007ab08036438e2c0052080050b05358080aa084e28d000194816e180000508000e98ec2d1018a08072d90043a482720805777012c2881c20800f2900314c821a054360008c39d508001608011453c99fc804808009c702e7f4804e1bc330004a07fb9400180918f9300001c8004080564d001a348024080109d00321c8024098e90b00000c800808080770013cc80a008010e70a37c480c80c4d5c0016ce5698003240997c0010771b0400680801505013174808208a37d1000090800e0276940070021f8400200803bff006a6c81aa4a3ba007bc08006fd01df788046080cdfd00866480060807a9b00123080680800ed533d400802409b218004008001eb0c9498800608029ab0805ec8018,
  0x8042cb0183b4804208004eb044d908120a37fd0010e03987c005609d8a150000088046038cf40710081dcc500086c80300272a4009a0383280006081fdf90003fc802008004ff1323dc800a0800c9103274880d208201b3000864801a080074f01057080040800047080013d1b4b190044080a20700ba40801639c12c004e0808231000348800c080217d00bbe080060814ccf000204801e08001151eae7880420ac62db00000c802608003d7037768804c0807303002eb0800e0a75ac003049f99400720800c0732d910805a0801c3300118c8042049c28002201a7cc00ce02852808321c476c000c08005d100a6a48072159108003877af3800045bfe60000637e9840008041a94002a3d17b0001c0800f4706a218803e080385f0004248004097884002608008410421e880e208027c50018fc800628c7b8002c0803139044bc0800c08005952cd968800c08038530020b0806c,
  0x8011ef114f488092023a9400ee08004191a4c488110082d20b000868803608365b70001dc80529a2f180044084380016c0800167383328855808002f508005f300dea9000e058abc00120815e510002c8805808368e7000348803c08001f347be90813ea847dc000c0801a7b0a4d6c8012207c48001a35b8ec00600803fd30409fc8016083a2e9000048802629296c003c08004070751fc800c18786400a0080394100041480a80800151013ac4800821746c00a208001f71973c8802a1e2f0c029e08058bd0006d880020800e7104cea4803008002c5039e6c862a0832ee10002308022083468b000234801a2b69e8002a01d144000a135570003c102a38003e9fdcfc003004cbd40012080030173eda880520800ffd15042c80262809880028866b6800125644a400021e799000c6080269b0007dc802e05ffe8001208008dd00c3e4802608014bd0165088022,
  0x78500001c080038f0be068802c0800fe9006bb0800a317e5c001a01ce680004120420005a083653f0004d4802401bf3c013808001a5771654801e035688001252d2140002080405d0081b0804e187e04002a080046901aea0800409574800ce0808bfd003674803c08000a304e41c80540c9f4c0022081d2ed0002b8800c080083f57e0408018081cf000a4262bf8007e6a1e84000a08005db3192188446080404504600c81d8c7b03c001404f57400660800a751d2a08800a043fec004208101870049508066bcf64c00261800013565898826401ddd000120807d3f00058480181df734001008031210347048038080064d03d684804c06a4640020080156521351480641eb31c006e080364f0023b0802e0806b5900044480600805d3d000264800801f3e4003402e9440036adb7700018080014b600d808006c6d08c001e,
  0x803b2100936c805ccd6a5c005a5dede8003c0a19a25000010803a03da7c0008d425dc00600babb09000004803008053630004dc81cc080028308002ef01302d01520801613001090816c08038c9039d98804210000170800065a74055006e08003730099e880820823de90004ec81ca08f9fcd00004081aa3ebd84004e0806c9b0002b080162b19f40038c60aac000c08000c54911c480120807a27007f58801c68b44001760dbc64004202ad700010080001d08000296dc89100300ceaf0003e081aed3000394802e080109d04af8880080800e5d037d08801618c7d4002c0238e4004c3064d401a6131600000c080013908003290109d900760d178400425e9308000c0807d330001e080120806ae7018fb4803c08009f7008ea4803601c698010a08060f5000a6c86100800af300542480a40808e910023a48028080ca0900069c80120803a2b0040f88062080008b1e959c801c08020290c4d0480983c63ec001e,
  0x8097b100041c823811af9c01ac9f1f6400340f777c000601df280068b00c0800060800af360619c8010080047f005d5480422068680120aabe4800860800869069a94802813ef24005628ac90002203aecc001e8c67900032ce585c00240803e5702a8a480060912b800280815515001968800e08003052192d4808808003291ea86c83a20804717030fa8801453335000720800655002c8480100808edb01133480ce04a6f0001205a044009a1f16880186443b1402a6cce8e000e408005c905eba8804a080006103457c80300959c8900001480180800a310044bc809a082682b0000c0801e174a7400020803cd100cd0080300801d3500a4e0803c022558003408117050047408012d9ce24000e088c921000080801208004491bc86c800c397a0c01480816ee30000b4804a2b7060002e1ad81c002c08085a9000db4804c,
  0x800e3b01c2c883fa080033d004dc4807e5982480006080134f0ba66c80865c1800005e0800ce58e1094808608070cf000ad8802a08002cf00884c80180808e510100b480420800b2301a5f0802e82dbec008008ca5bb00002c8040a8f504002008011831727248006084d78000a080076d00ef4c804a0802a5f00c92082884c255000e80819489002280800e0742c4010608000a3cc4bd8823c1e5ce0021a25fc740048c907ec007a080771b000518807c387150001ec5154c009608017cb00df388056ab155c004c61f3140036081048002c02d5c00040080004708001331cc5c1001e08018071d6fac801a104d5000480800a97011440805208002dd6f702c80ba5432580014082a331000100800608093ef01117480368a434800342536e0001407b3b801607f342800240947a9d000030801408008e9a0d3c8804208038e3000bec817a07309002be,
  0x2faae801243b81d0006c124488005007b51800820802a650359ac800c1f224c009208a639d000028808e256524001e080016f0db3008066559cd4000e09bea9d00000880280800551162f48802a080059300b9dc80020c51d000420eb06c00c0051f2c01180820cdb00012c813e0800c9107a7c0801a0801ab100aad48018667864000a07b64800565dc52c025273d8480232059a240018b2c4ac01be08124070021e88046080141b001be4803e0800e21005ba0802e7c6ca40002111e80009a800fc400da0801feb003a8880120fe8e400a21eb510000a1ff3d4001261c4e8001403ee9001303ec310025e0848029000294800e94f298000a08012b50b382c8068086d4150000bc807208036bb0004d08012102c8c002202a528000e08000470420dc800a08000e50800175074d79007a08001bb080059f00e8e5001e,
  0x3359c008412dc0400d606f1e0034408009ef0022b88012096ca4001e0800ddb00fdb8807e5bf94c0016080004f0da250800808016e1005600804008006df03d0808080080062f03f98080b20990777000024805c5b769c00341c5114001a779e2800040804f63000840800626967c007e080006b08000c10292f90032080863f002a5c80a6081490f0025f8807208004b104fe3c80f002505c03625a758000361033ac00b4080089f01bf04800429fcf402b806be4400145dab1400460800293080052701548100c808000c708005db0250f1007e0ee2dc00340846e8b00008480120800c11037de8801e0a49ac008008005fb42eb4c80c009617c001c081d18f00183c8078080f563000114802cdb5794001208020e70125988004080001d532e00805008008cb0b6860803c0800cb9195bd88072059734008e080123700d45880b4080005908001eb20f58101e0080049d91a64080500801f490046a08264,
  0x836cc10004bc800e3dbb68000c0801c4b056c2080a20d5014008450c44c0024163384001c095249500000c800e08006470075688006080006508003b304116500100802f0b0230948008086befd00004c802a0802c0f035bb882eea4cd1c018c08005db035c14800cad8a8c003c6954d4001c1af43c004e0820267000bd0800608003df475ca480540803e87000fe481f40803277000b8482e00ff45c00a807761c001e08001c9030a08800c23f4f0000e0801af31ec34c80242ca2fc007c0251dc0056054248002406298000ae053f6c0018080a12900502c802a991ba0001803aaf00004de10f801440809acf0040e0803c75ac68002a08beeb300008481620800107062c10817c080030500c30880e808051cb00eda88008a7027800187772c8000a080195b04943480740800d13003ea480e80cfc240032080009708001075befc90090080051b184d388012,
  0x212d840018d9d964015ed50028003008005b36944d88120026458003408003a90051f080120802e390021fc808465ab4c001e0803b39000b5880080fb8d8001c0806a91003b40801a08038c5002fec80f010963c0270a0a9fc00526a6698038c020a700018126320002e080629f002d6c803812dcf4002e08006b90027d88086080007f159f9480a009e70c003692b50000c011058001169ab7c400d80e1e8c004c027b64000805399c004896b75c00186f9f4c0010c54b94003608006111ae1108008920920002e45477c010808592c1000234805a1b3d8002ae394624006a59685000080c49c000a60808d9b00c90c806806ab34008e0800ad907fa28814408005b300dc80821e09e31af000014800408000490709bc805408000353f6f3c802a0800455973ec08002081f8fd00020c8034,
  0x9dbf74001e2e15a0000c080010d0131c8801c0d65f0000e2c692c004805b0c40172342e4004fe080319f0014f48042081fdad0000c08020125480005408044bd00261880f6624ae4004601ad60009810f930007808034bb0013c0803008000d32c1fa080340454c8003206eeb4000a08005e7015c0080080c17f00022181d94002608069290030e0804808292330004d080360800cb500505481540806f53001224802a041e380096080017b402cfc805c080071302c30c837c01e09c00360c01e000480801e95018e70800c08097eb0050b8802002ee08004208837d300008c8048080a5cb001e5c804208013ff089020811a05837c008a08002a501afc8823208011f500120c80262c6428005e080128f01686c80300808ac700623480d4080ed5b0004b48070080011508004e100e4b5001a08196390009b080301cfc90007008000a30c50d0802a070e24006c,
  0x80373f006c08810808003df40fb0880460801181001bb482f043bc2c005808042850247ec80200d2b7400040808c5300483c8068080013d0c0e9c805208000a302a54080387a5f30002808062d5000780805408601cd00004880720802fa50017f4805008001ebaf790c800451caa4001a1cd0a80004080114503117080380200e000280279f0008408006792d6a68800808002cf021128816e08016d9162b9c82800800515018d748062080abfd0007888094080038b02805080081a986000220802309136e3c801a08030290053d880ca15de0c02b4080076100515c8190197b2c00120805ed9001d88801405a280005a1a8a9c00b408002776ad59c800a031fb0003c080016708002dd0128b9003008003132fb878800e0810e17000764802e0bd900005c08001a5116048809008363b9000068820226f7fc01be0dfa78004605f3dc000608012df0bf4f0806c08001b70ac398806601b24c0008,
  0x82619b00050c801e08000e508003fd054f21002808017ff02fbb0801408006ad009d18800a097da5b00000c804e0802f09058e1880aa682fb40082ccbe2000622290ac000408010b104359c802608005cf04b63880ca06a14c0044051304004eae58d000160800a490024848038091abc00fa0d0800044c096ff80016080058f0065f480b40801ac90012fc804e080139f0144a8805602fe6c00184cb6bc00040855b070000cc805009fd9c011809236400480801b4f00bd0c805a08019510a8b408080080179b001b40801065cfa000b6081c0790003d4800c08015410015ac800c080097700492480181b5bb4000c51359c00340800a7b0041f4801e08f19c90000188062080003515c8cc8082080009d08000a705c2b100960801ead17de6480180801e8900ddc4801e08020c3001ed8807234a75400d40809ebf00139c81064a54a002961a5f0c0024080032b5fd76480d2080475d0004d88030,
  0x800dab010220800a733c8c009037860c00120819945000198802a22c14c00321b93d0004008006ad0443d080ce080359904f56481ae0801a0504e5588198080009708001fd188e39017a0837f810004ec816801d22c021c2c417400ae08001a30095d08008080b417000ec0806c0802185003c2880180803e870023f88042098935f000014805a019f00000c09e8671000008801e1082fc00c408008290d2bac80b0075f04000a080023b327b10800e05b2ec000c1b0ae4000c08064a300122c802807d96400ba08077810118e0804a08887f500004c804c08a59df0000e480c803be3c01060801aff00142880c0080046301387881b608822dd00003c808412fd1400560858301000178800635077c001c4426d4000206fd3000725c089401920774e8039645094c00162cdf300036081276d000b4c801e080430f00109880aa0800257058cac802208b4ac9000030801a,
  0x80083f08008ad0026ed00122f50d0006c2e2f68000a0f7494001408002cf02fa5c818abb345802b43a7fc002400800737131b4080c0080028700e44080c608033a3007ae4801e98442800280219a8002a080034701641c801e0801b7f0f4d2880cecb273c002e080038f1223a0807e08002dd04ea5c80c6155ad800740a0d9190000108028025560004208024f500cd1480209ef6e4000a029b6800060800295179b2c800c080032b05b464802c1a1664013c0800b15002c4c80ae0b2518029c0801093022a80861e080019900b45c800c0578b4001208086990004e88024081c9f7000d408004bd9108001a0806661000ddc805403187c001008008f500231c805407c4c4002aa8ad40000c04b318002007ca48001808010e71dcf98808e080028d009204803008001d37e5eec800606d1d0003c080094d251928809c08000e3036600804e2691540002,
  0x80622101594880a202fcc4022a087e271000070827a080065b5296a4814c08006d33c2774803a080567100105080f26ad3bc000a08000c51a9d4880b609294400a8080bdeb0014b480160559500050080561500e410802801bae00050080003d292000800c080c0d7008108801008003c702c178824e06980c000c0f8f8c000a08000710b1f00800875ebd000280637e0005c0804a89000998800a0604bc006e08008e1abebe8802431bc7000360f6d1c0076080008b02983880cc07b3c0006c7ddc1801a0080229f00201880fc0809a1b0005f0821408002ab0197e880260803f5900193c80220b6628001e08010fd01cd1c8008cf4d84000628e3200078080044f0152308046077f3400ae080016708001eb0d4779005a080016f0800293011335003891555c0010093d7400962f3dd8001208f8119000054815678cd3801500801ba71240f8803e1da34c003c,
  0x130454003a080022d00c6a880060800067080041b03f06d000e775de0000c0721d800588ad5a80020080090701d0c8801c0802911006de0803e074aac007e13986803422ee83c021606cf680036c42d84003403d3bc000608000bf2ad5788012b99afc002a08005cb044ca08050988780007c0375a8002c0804e1900049082f808001bb42ef40801808001f30f7bf080b0080134f002a50805e0802629003aa48020242b5400581d15940012080013701e5a080186ebfb000b0080214106a0908018080458f00062080460800d3f0cd0ec8044989a8c003a080107b0158888018080139100d39880500822a2f00009880ba0800f07001d9c8126d945a800be314d840062080470f0009e8806c080340f000f5080307d9450011e089c35f000024801e3986e8000e08002e30135a480520829b3d000ca8802c08052b1005b0080060800dcd0b4fdc8046080005908000e32ff7d90030,
  0x41ff4000e6f035003ac08006790198a8808a080083372af74801e08009430eddc8800221d354003c0226c40070153b0400e6501580001808047e10010f08004063e88009e080006d0a783c805a080056544b4488034080189d003f908024080dca90010088020464b780036138b54008a0c0818008e0806a3700ce34804a02100803f408017b902a21080840800949662f58800633a944005408024b500531c801a050de000540802b3d006998800c01c9a000229d49f4001808017f5052464806c122424019409dc04007e063790040e0802e3907d914807287ad90000a08a858f00002480300cfb34000e08002dd1c56e081142278880022080119b21498c80b404be34007208078d30020e8801e081e60d0003e4803608012d10015c0805c1c17380082082208100018c8012080013902a66080780802b4b065cd0806e0818a91001304800c,
  0x80e7f1000178802808000e901ad18802406dbf0000c09e1123000018801208104090001a4806829efcc00060ed7d800642fc1f00012080159103fb648036080040f048000801e080d60f003c2481ce0832b7f0007c882e2080092302841c84b8092b94005208051490037b080268d1c9c001e08005d50361288028260d18000c0d8420001208005b3c2ba64800eb62ae0008a0b8676d00000480060801ec1086e00808e0800511023f6480260955a8009c0260e0001808418f9000310800a7a33dc0092254f7800900800bfb0db77880ac08001010b0b80805062f3e0014808007bb008b5080f6080006102c604824c04d6f4001a02a718003608258d90000bc80520800151268ea88018050478005c02f8a00022ca22340008080443f000cac801e08007b500c6508052c27f240062081b0a10011d88096069bb4003408006d30468b4804a08000e5046a80800a,
  0x9d2f000900d4730004a0809145000284803002e43c00700801127518c34800c06f09c0018180000b08000b31828d5003c0800409251544800c8ba0c4007aa9e230000c080026b014b88802e73116c01e20a841802ec03ad400008080096b03113080420e0df400465f26e00008085bae30000d080100809829000210809802c24000a01fba8000fe02ae4400180834e410008a480660800529011ff8806408000f1080017f02bd4100e458f2a800ce670ed4005808006fd5fdd448528086f9130000fc806649617000322ad904004608002ab5281208006084bd2700003c806e07a46800660801cf90062e48006080a54300016080060b60a4001ec5ab08011408002570a6270803601f2dc000608000bf08001a5198ef900120801bef0e3554800a0b58c000c2180000b3c3d24803a0801f51005028800e0834eb5000644802868dfb400684e77540042,
  0x80006b08000ef028ca5003874273c005a0800eb70543d0803c08009f5001e2880ca0a085400b60803b9f000568828e0800a9f00d184818008a07400dc08015290087848048202044001a08003372255608022404544003808029d7003ebc803408002590849e4805609d5b80130d65c48000c085a7a500006080060803d73045e3480080eb36c00b8c346d400ce02664802dc08016c32d2f8080dcd74d080018210b28003201eafc000608001af00a89880f40805ced00084080aa0991040058db73d40042080010701eb888068081bf2f0000e8812a080002b080009d09c235002a08006ad042fc0807e08886c003e0475180004080ede50006c0801a0823a9d0002e4804608000290800059086101004832c97001e21390e401d422ba6c029a01f73000e8080013d19aa00803001dca0003e082d3d700026c80720862ba50000408078b0d3b0004691d85c005a,
  0x8001f70bd418800a60c6e4009208027c50168b0802e54cdec04fe08098f5001b7880540800f47006330804408b54950000288052080061f04f02c80020806e89001600803608f53ef000034807208094090001f0804208177dd001c1c801808008cb011fcc802417640400a2333b500004141288001a08016cf00350c8034081bd99000114803e1eca100004763b1800fc65e9b00026bca4fc0060080021d006d7c8030b3e09c00c41807bc007a45503800720800089023164800a080dbad001b9080620579dc001c080127105b5cc801e080059f01b91881760874dad00005c82700802ba500145c8034d602cc01ec18fc6c00420803b7b0477d8801a080b8210017a4801029f52c0026069dd8000608003cba590448078b833e4006c038164000c08098c004c080042d6770dc801e1351c8015c08f6e1d00003081c83e2500006e080095f01669c8028,
  0x2eaac00320a1aa0000cd0ff58001c085e969000030805c08017bf000e9880300800af3001d088060080857b011e78802a0a7c74001608017d5000a38804e0815c19002ea48008080051527b20480ac57275400482039ac018e0838e6d00048882ec11649000aa7353040040082e02b000174800802e66c001608026dd0007e08038080038f0800955003e91005e0800d13055494802008000d3610ed4802e080f21b000ac8804808b12a70000188032080059503266c82b80df30c015408025930182dc801e0800ed500243080740801c4b003068806a08042b501226480140800a810104b48022d83eb800080800a6f011068801c08003717b066080124038540014081ee110008b4802a0800eb10066808012432224002a08024d7004a3881f2080521b00509c802a08090c10002308004086254f0000d8824c133d100002081929d000164801c08095bd0019a480da0215c0002208000a702eb5480360801319000f908014,
  0x83067300065c810208009d9001808801c34c56000200806187003920801c0807fc3011418801808001cf018108804404b010000c43e8980040075a680036116acc03c808004c101255c80660824d6300013080160818e1d0018fc80360801f1b019458803c083100005aaa8ecc0020085131900026c805808014d5002d84807a0802ae3000c58808a1a05b403e201f17000ec019f8800460c0a8c00381ffebc001c080080501a4e4803e08000b5066d48801008030a9094bd8800c08034a5049dd08032083ccb90003ec8010080065303caec800e0800dbd0181708010047b50001805a8a0002402fce8006008024f50c08888026ba8744002a0800a49b63a68802270581c003e08211800460c1d040086080135d0022a0821c3c5bd800dc02397000f0081dc1b0007b080900800e71022050807a0bb3dc01a20804dc900d9c88390080013d024888802a,
  0x20d26803cc0800071097ed081f803bbc0002a08011a7005a14803c082c34500006480226729f00056040984000a0802e370096f080300801f9700441080360808bfd00612c8026080006108000b31af2490004080a7e3000b708078080033700522080323260d400ee080085901506080d808c876d000090801430cbf800460800623305fdc801e01b18000140802e2d00254880040470d0000c1cd628006008010b1005b68804808023e3002178807e080008908005c9051655000e080085d006890812a056bbc0050080326f03c884823a08399110002a881ce0808fb700019c8120087386d0000dc808a48876803ca0a0da5b00000c80540854f4003c37a274001e5813280002080463901b2fc801089853c001208002b3335dc080322f4efc00061e7a90000a080083f00996c80600d8aa4004a080029500fe18803a6831b4006e1f1068003408139d500015080d246890c0398,
  0x903813000018811a03ba6c024043130400e00bfbf2d000004821c190394009a0843f4b0001f8800c6db690004804b240007403cf38003603970c00100660840002067688003001c328007208005a70156048076080008b37da4880440d481000460800d2d003b94800c020a6c002a4532e800620803d19000514800a080f02f0003c0800c0275b8006c0801529002490803e08089570003bc809c0800e8f0063dc8384080170900162484b60b930801000806fe30049988066080004308000c111e44d006608002090705f08050080062f0150708018080202d07d840802a080015b171efc8022080338305257880386eb5680034130e30001e35727c001a080010139eda080100800805027b4080301f1160003e118cfc003a0800abd045270803c08148d50007c8802608000d308002d701cbed002a24d148000a0806ffd0007a480a2080015b062d0080243d2c780278,
  0x801ce1001e308036383d3c00567b681800880328980032080c45500691483ea080f9fd0002f081ba086650f00014481400807c190004648054080c5470084ec80280800fd90015b480ce16457800120800bfb021fbc803a0800d550366f080620881a400468dff60002c1fbfb80012080006d08001850373fd008e080384100175880fc048e1000244202e80044080d4dd000200800a08000bf090edc802a0802c8000c0800a9f3d7580810a092d8c03fc0802a13001a6c8138082518300094c8052080a9430008a08008083bfed000190800c0824d550005d880164e794400120801b3b0023b88024b24820003808003771ad4d0805e5a3b64008607520800ac035190001a34f51c006c08400ff00011c8036099748006c080018d00d3408192064b4c0016215df0005a080078d02fcac80121ba2a800380813b3d0001788024080003b0b3de0806c2ae39800a0,
  0x80aee50063e8833403d9b000e408001510106f8801408418cd0000a08012ae523400d2080060d00a678819c8080e0016808001f7010ef080629e11e4002a0801e250bdcb8800c08016d9002920806416db9800de0802d430047dc801802892c004ad4c098002a08020c5001a5c804208000650292c0803a9680f4003834e044000402766c001a617860006c0807603000338802a0801b6500b95480060827f1100084880b20805107016e9c801ab14550019e0802b3d00cf7483d62cb2a801b0083b753000048800c08004273b7c30800808befb7000020801212ba74001e0803f3d000a00806608000610800119096ae500ba0802dc5056440801608002593285fc8014082c1fb000244808e08010fd0017108006c2aa5c00600802485001e9c80260806bbd0028d88070080215b006cd880ae561f24000c08000ad03519c803c0cfe040032366b18012c08021c10009b0800a080160f0014dc8036,
  0x419ca00048080013300ddd0801ea9290c0060547c5c003e06df28004c080007159310080660dc80c0002951a300010ca2750001a0801bd9000b14800a03b598009602778c000809241e900002c8016339c6000f008026d5005e80801a9ecbcc001c94dab4000e08001995e3318c0821a86a4004808020ff00374482a2080191500092080a046326006320817d7300010c807808148e7000c4c801c0801fff0063cc802a080016f07860080320b1b8c002409acbdf00001480220801021002af080362c190c0060082a21d0000fc80180ab90c0074471004000a0807f79000f48801e0803ee1010c74800e08019510104e0802e711cfc000e08123410036f88054d80740000a0801d53001d7c8014080254b0012c4802a09acd000b410b178001008002a11fdbc8800e03e92400460e8c800060080038b010a40801e2e11fc01a6,
  0x8003c70169f8801e0800883051f6c8002099db80012080f1af000e0c802e0804a87002e98812c080d70b000630800608006fb1bab0c80140e98f4000a08000110800083142ff9004808009ad00271880560800335080059f006d6d01c20800dbd05ee2883361f94ec024c08000e501f15c8052160bc0007a080503f000b24802e1868d0003c080fa130038e8801e850e0c003808054fd000c7c800a05c4a8005408009c74bd5f0801e080422f00582c80720801b9d003c90801a0804d5100d324807c58233c007808925c000808008230194ec804608002ef068bc88026083635b0000c4802e0ae3900036365fdc00020804bb303eda0802a3b48e40034080006502aec4801a08005dbb83990810e1834cc030608189c1000338811e080016187bbbc81340800dcd39295481742880ac0022080305b0024a8806008003f5003f4880800828cc9000bf88124bd57900014afa8e8000461140000260800139452d7c800a,
  0x800161080051700f78503760800595004ce0800c0806d3100058880803000e8001602f91c003817cfe40004122e44004e08015410091c880780fbce8002c08025970b7c8080360800ddb002084801e036ce8004c208a40003c08044db0068b880780800239011208808608028bb0026b4800a080066509b148800e080011b071f2c800a055788007a080083f00b56c801c0808dd3004674809e08001c900bae08210080183b071b00806a0800481098844809008010af0039848054da277c006008043e7003114801a98d0d0000a08af2406c80800829352c6c8012047848000a01cc44000208008bd04db7080903815f0001008003ad03fcf0805a0dae4400260805d65023dd080543783c800280c02e800380817113000aa8807c08000e50e823080f208778cd0000948036080033d1863a080460803a870032948002052df0005486fa080030299408007e08013bb01c93c8082,
  0x80da71000444801216e528003e0bdcd6900000480108dd1dc0032a82ac800a21c99ac00700b19e4000e080052f0d3f4880420802ac509c74c8042081ff3900055080400dc6b0000608009c706507c8012082e93100024080d8080024b22d5508012080d2a70003cc80620ead58010808059f3005b2880ae085f4c0190cdc0a404c80800065080091d027e4d002008bb20700001c807627492001220808ecf00022c802e081a9570006c08068631d50004c100008304c7b8800c08049690003c08048080f821000b108042080004f08000b31a4ccd00200802b330184ac809a7ae2780050047df80006080065300510480580807a5f0015e4803c03d2cc01400f346400220520200044080d6d900165880cc701e00000408006a3a0ba38800c080018d4fae20804a07180c00646d2024002c0804b1303a114802a7ba8b800300801163111e788052bd74dc002c0842ecb0000448438,
  0x47db0000120803cc700464c8004080042d08004930038c5003c03c54c00140805903009cac800a084d49700006080241644d8007a0802e930041b481420801237001e60833e025a8c00120800a61006a40807c0800359130398800e080055d074fb4801808042b5009034801c081ccc00e0080aa81001a6c80a00801537001bb480240800061080015103ee2d00440817d4d00205480a0099de7500000c821208388bb0005b081cc11a078000608000df05403c80080814ebb000b8c802a220af8002e08060df000fb4802a081241b001e48800c080013705c34080140ca2e800420ccf7400ea07394000120b0c44001c1c3644004e080e963003ac8803e08034af00085c80de08020770011f080883aff8000500801a7d0b0020808290161400b0086aa402520802113009968800a06447c000c26703c004802add4001237930801440ad91003da080801500e54c81260800a1f002bf0800a,
  0xc06e00030127f00003a7cbf6c0140c77bc4024a03b658017a41ed6400260807be9002b4880900555980040080082314fce88078080082100316881be415084001e08645e9000110801e0937fc0046080085d008a78801e0803e330072e480567e2fc0001c1030f8019208000b5080010d20cb1500480acb3c009e08014cb000b18806608236c0012080e77f0001188048187c8801781204c80308042178000a08001f30227dc8026080178d142f48800606761c00ca087d9800020abb1400942a509402600318640084080020b46006480482fd3bc000627a1f800040b9d00004e080fa970008ac808c0800b0300535c8030087d8b500013c8016021fc0003c0a65180012a7cf7c00b4741d5c01920800c5b2ef608830e499f540006080170f00a9d0802a080016fb65904808e08056230090008080,
  0xa93e2c003c082975f0000dc80280800d1f0013ec808608009e35bac1880040203d0005aabdd34000e0f8a4000a0914580004808744bb00015080060e4ffc003e5e4ee8004601bbdc00301f872c00c6090cf0003e0955c400be0800f4d022e4882fa0802e0300d38c80200700b4002e080124700c288800c080abf1000210808a05cf1c00da080358d035128808492d380000444c748008617b43c016072405c022e0801a890cb310805440fb48003e08000fb46e28c802408008e100ff6480120809bbd000bc080100238e000384f8a30002226868c008a6aa86800b62e9f7c00a8080cf19006134805a080076d003b7880420800a1f0020d480540459f4000c08003479f5cbc80d21c4380002e08000710800097032c1d004402f704001008025b1001164809c0800a5740df9480806c3ecc005e9dfea80014,
  0x9ce0c0058082b021000384800e0800fbb00ce30805408143c9001b3880a624b214010a095511f000028826408047830004a080060b2db4001020dda40024081a0ad0008348048039024004208008150609d8800e080448305022480281f72d400920800b296f822880a6053a6c0068ab490c036008003a108003ad00655d00a208066e301274880180804f3f00f218806a080015d0a733480120827f2b0000c0800c051588002c0803841004d5080283aa880003c5574a80020d006d8003450fca0005a080689900e124814a37f4b8006c080047f05c940805408002f9038d4881e808017a516c738808a086d8d70001cc8372080127d1134d0801c0808f1d0007f8805408062ad005f10803c080c487000408806003d51800840805441001dd08134928f880022080189d00158480243910d400c2061b38008a088dd40028080099b0abe04800208004fd00fe5080640800dfd007de880ce,
  0xcd91dc00480807357000fcc8030080224b07ec84800838242c000601f808000a08004fd00d2fc8014086a18300014c80be0800593094650802c07043800d2080135d10676c831008016d92970b483540800b291577c480380800fe936cbe480281911e4000222c678001208007552337648034459b7c01326424f801620801bef0196d480320802afb0047b080240803ec30033f8800609230ad000034800a080999b000d08804e05241c000c080047f81ab9c8008d965f4000c08006ad00f524800608000df07a300810e83f3ec004804daec001608bc563000018802602744c00a80930b1f00001480120844e8003c08009490147b080c008008a5023ff080400802d6503cf908054042408045838547801ba08075a7000234806c08cc94001808012af058c44807408044db00698c8022c1d730000808004690072a0801c080040f0ace18801e380bbc0002220e080096,
  0x218b800a208020c50118ec802a082c11f0000c08042085803d0001a4811001ac24051602b3d001d419b6280012ae07cc000c08233290000c4801c04185c000c080380b001b84808008176f5000a6480300802f7501e0c480ac0829e130000b4801208000e53ca1a080961674240054306774003808002e702af8c81c8080114500e1d480102b0a34003cd53b94006608006d9280608801e03d5fc001e080039700d4708024089991f0000188002beb874003c08002ef308dc4815c080358100575c833a0832d7d0000c080b00375a00208080254f00b6d0800c080002f86fe38802408007f71d5530801808005d1014ac0802a192b6400960802441002040803c08007d301294880140800cb903122080240803b59001928805a0804253023d5c807053223c016a1e69100022083c49d000114803c0af7c4005a387d80002a08000e501523480320bbeb80004080194500f5408006,
  0x7cb4f0001e6f2b3c00060ab5b11000008845a08043cf0003cc80d808002f5073ac48074080069d0162ec801c082c3cf0000fc8002080065301a6808036041fcc006c024c040084081503500052c800a08045050034e08024080624b00b568804e080d181007a64801e08000c50800347051001000e080315d00313c801e0818fad0001788016023c0400ba059bc8003c082244b0000f0807a0802ff900532c801e0bb06000c619bdc4000c0801a7d0009ac8010d68414002a08000a301e9d880300801ff302e0c8816e7ac18403f256c1c800cc080017b42a5b0825c0800bc3003b28801a0e36e4001e08037f106ac188082080066500570c80200800239088fcc803408006c504ffbc80560800503045c50801865be20005808055630004b0802a06dadc0008080020b608fec800402ee54000e390578000a89526c001e0804307003fa8808c080006d080048b022e4100103bc1600008080373f000c70801c,
  0x80327b00089080a80acba00024080b587004fa8803469e5b0001e14eb3c001808001b7cc272480060800409007c3880840800061bab07080060803a630020c4800e080edfb001af8815c0ea790000408004cd23b0088006080611b00830480789e21f401f208005a7004608803208000ad01f76c801801bf4c006a08009593b190082468ffcdc034a0802e3700a36080240801f75011d08800a08002cf03489c802a080120d2a4ef0805a08020270157d48032029c98002a08135c5000b8c801c080bd1700099c80660800161029ac08056080191b0015ec8016d98ac800200809af70003b8800a080622100243c809e238f480096195ba4001e080033d129fd0807285b4cc001007a3dc00080f0e5c00043d5ef400501de8340046081b00b0006d8802a1625dc00382b300400340944cdd000024803e09cd000166b9f3940242080420702a670801c080179f000ee88014,
  0x800125080014b26b1dd00080f0c5c00040800097080017f0d8e7d0024080059301e0cc801e093ae000200800305107a20806608003cb00f74c80280801ea1007794809c0569040042080157f015c18801224627c0080080011908001b7041d35005402d19c007e080413b058e8080820e1dd406c207d9380046157d04000c08183a100216c80320885bcb0000b0802a107d9401f807997c00460801c99002d608074328028002403b0b0004e6dc69c007c100000d080006d6c888d0002080083f188408802e228abc0044080268100fcc4802e080101f03f67880b408019ab020610800e083a2a70006ec80100805855006bc480a8242c4c00244dce4400380801a1707d0ec80760804cf300e280814c0800a310056d887382ff018004207672c00162de1780036193e0c004a031b08003c09922170000108040088ad0005a1621d400060800b470196b0805602d4cc005a,
  0x8010e7000dc4801008001510ee674802c0800ae50f9f3480280800a390ac7dc8014399a3c0184099324008a080b417007ff8801408004e1007210800c0a72e79000008800c100008344f26080460830d43000174812608052a5002ce8802c081857d000890816e56ab9c00c008002e73f7f64816808001390370dc83fc08070ab00e1148012062c08005408017d502db8080284c4fd0000cd6add80008026eb800460800f6b000eac803808fe915000034801e0801e6d017d70808209ab9c004206ccd8001410a1e000040800115080033700e2c9002c086d40003402c6b8009608000b5219c3c800e08002a5031a3080048fa3a800420801583001bb4802a08023bf0577b080c01a15700174080060d02eb7883840804e190216c0835616504c0106b33328004408027b9071a80806008149b7000a4080060265fc000408066f5010fec801408016092f5e948036043258001808001e70101c88076,
  0x254be40022235ae8001a08066c500382c80220fe700004e0800259006594805a080139d01b9f08014086aa75000058800a0ad2c9f00000c80140809a250003dc81185207f40008041ec4019809133c016e080025902590080dc9fd7b8000809b7b8002808001cf01d478801e080017b024654804e080109d0096f080a808001b1080020900d74100360804091027b1c80020d0d300004274038000e1bd7fc0046080b11f0053a0800c08175e500019880aa080629b006754808a08007e10027a08064080003508d5888014297f100034083f2e300055880120801327004aac800802a1fc00520d407003481240e003fc0800be9004e18807e080153d00dadc80563595c0001827bd500010080097108f4f0806808010a501396080d6089b6cb000024806208279e5000190806c08010c103537880c40c71100026064cdc001e0802225003e3880240800737043a0080520802159008c64802c,
  0x801e6d00f6cc800208075bb00bf80804e0804c930006f480ee080ada1006438801408000830b88a080160cfbac002a08042dd0004208024080147100d7e880020a3cb4006c6092a4001e2c8400007c54cb2800e6814b1c00d22e06e800de0800b030029ec80100a2d8c00963be890000c0256f8004408006fb008c50812a08005653bba4c815e0801dc5001b2081c60800bf501266c806087e364002a081df270003c0803008004e170a2e0801e08064db00042c801a0800727032510802402942800fa080001308000e521fd2d0012057930004a02e2dc004e0800e570181a081127e84b4035c08016cf005a4c801e080576100365880240800199154280805a10aedc009408007e10079bc8006080018504d598802408008cb0168f080020811461000ebc80527a3bf8015e08015490cab1480180809f0500c34c835e08000c108001a32e680100a2151bcc003c6039cc00080800971008854803c,
  0x6e5fe80040080443f0004988020080064109fc08803a1c60a4001a080440b0099b080280800269044100800e0801f39000d9c81144b0814001008000df0147cc800608002c5133ad0802a0c9abc00a208070c700367880c2b01d9c0142a6fef0002c01d5a8001c08010c1006ba0801a031fcc002804cb3c005605e43001da08005d51a70bc847808c6ebf00009c8044cdad34000a080002f4afb50800c08008593cfe5880060fdfa400020808b1300d59880b213bf9c00020ac760001e080139d25b50c803c08007e100f7e48090169dfc00900aa6e400160f7440001e08a1ec0036da00b8003603ff9c000208009e300caa8805408004ff018e80811e0803d3700ca44813a0802b4b0350b080180805a2f016160800408f5f8003008003cb214788804e0800773041cac812e0800853130c40828e01b10401780803901005d0c820c0248b4004c,
  0x1daf7800c814fbe800e808002650800269030e890126080032b42bf7c808c084dd4900011c819c08035810059c480323eab9800640800f07046d70803208004d56903d4809a0803b21000738806c180000d13afa08026463e94008a039c4000fa56ab6400201a3614001c1eac7400680802ec300451480489169e4007c08038d7005904800c08003b902a1d4814cafbf1c01560801aab05a1a082041d80a80004081741d0003f080260ce4087000004806605e058004c054060005a0800a1f66ca74801208005d103763880540803761000420817a080972b000c6c81d00ce086b00000481963c50a000324b58ac00521baa8800082b5d18000c0275300010088ab6b0000308068080036d00a400810008000bf080a0080c80a33100018a2f64000520800611002d5480bc0801c1300494c820e0802db50346f8810a08006f1005074803c01a7dc002804f974013a,
  0x88baa500004080b80c1f50003c02f598003809c32df00000880a808000f100ef9880fc32af20003a08011a700b934802a0801b9102d4f8816802c958000e080011558417c8126080014b0d30a0812c084684100005881cc0804ab1000b70801a085943b00007c803408013eb07301480360800a992f7e28810a0801f75029a048264080172700100c800a3c2b0800242314b000ce09eb3c01da72206000f608b8a6300002c80100800557818d3c800c0809ac7000174800c45fc0c0030080ed41004ddc80206f5a5c005809453c004820bcec006e080042d42e4588088080c5510001688104081af030002308144940d78006c0829b5b0002b08010031cb000680804eb300044080060843ecb00038c80160fc64800668cf8a4002a08b88f700001880721df1e4000e080645d000728816604cb6c00201853cc00881082c400c008002ab02fcc480fe2897b0010c,
  0x8018b90078388016080d8a10018fc8044082cccb0003c481b6080083f27887884863923a401aa8588a800100800469a2145880a4336fe0000a0991b9300002480120800a8102ea288006080ac1b00561c80061e6e70003008198bf000c90800c08001cd0302588042080006bd476b4802aab924000780236d000a823c580005c501ea800060889240034086cf4007a08006652a55a080a008000890257a0800c88c2180054080007f3bd4208020080121d2156608028cabcf0003e05ad64001c0800a6f0a01f4808601c2d001a2203e8c003808062d700a10c81a8021d5c01400800ffb07d09c80a032054402060800c776601c08034020ad800080569c80012080152914383c800a080004717b3b0804a080759d000c8c8102080298f03c2a8803a0809f6d000cb4800c08005772c78c4806841a34c021c0840e77000584800a0802c2f04725080242ee61800a4,
  0x862a0d0000dc814201ae3802127012e4004c080d591003d7480726549a80006077dcc0032630c88006a14b0d4001a0800137080013919ebf100b20810523003d5c804208335e30001088026080176312c274800c081247900241c801e06bd880054048fe0005208002091e4524802a07f9c8001408003f1031ac080460b550c002008015cd0044cc810c0800c310020c4810a403d9800dc07f950042601d664021c25b69c00bc42237400045064fc001e080357d00fcf080440805897000578805408038c90010a0800408079a3000288801408000c108000c7023651007209037fb00002c80b44774fc00b2080a18d0003c080300801e13023a608020053a20001e3427040054080220f00172480060253f0001813580000060800185175f0c804608001b7010f6880020803daf0016dc8010080022300825cc042080090502ab4080140b52759000008802430f2500084,
  0xa0561500000c802008026d500143c80180821df30000a4801c08001df00bb74803e0800f5305c93883ca58c2240026080787900ba0880ac0801837009f3080241457580054080cb290063c0802608038330025b4806c08001910161fc803419892400560e1d2800069b6d8c00720816727000cc8804c2c85000042080042707533c80840a605c0020033134007804747c012c06f4240150083fd1f0002448166080001308002872abb8100a4080c9bf002c688100048f48027c08013f91f29c0807e0207240032626ce00190080377f0639c080c2081d81f000814802e08018c101ffe080140800577cb6fd88036086b8d900010c800608007cf83edc0801627d50c0024946b6c00140545b400ca080033da2fb70813840b6600038c0a450004c3f4278000e01d1bc000a0800bc30013f8800e084d56100022c8058aa4e34003e07712002ce08000d308005c90301ed026c,
  0x7d4424000a081895f0013808080080046300e1808016080103900561c80f608028d50007f880c80802a01001bf88054080018d01cdb08004039618000e1124e400100801f4b00e43c8042771e58002c1142500066080028708002f900f26d00b802e77c00b00e7c5c0052020010044c01ed580034080109303b370804283f874004ab7dcb8006c10d1200012080102507966c8034080023312a5cc80381588fc004838476c00340c903c003e08013450dd2d0819e08008cb1ccea4801608085a50019c8803608005b319e744803c02cbec0044081e9bb00007c827c080189d144e74800a053e5000180800239042ba08060080058f0214e08056080063d002a74801008007e1006cfc8110036bd403fa497dc0003e0802aeb00ae44800c08027b900f1b4801c0bc2bc002a08056ff0025e081220809e8f00037c802edb51000080b90600004009288000ba,
  0x80050b1b549080081000017954ce080368fb28c004e080ebd50016588016080020b08002ef01077d00480ac614300000c802c0811435000634807c0cf4ec0002041e4800420802f110102ac80580806439001524803605e5480032057ebc007601afb800b60d4be400ba12533801540800af3089f1080384a636000544c97480064080285103105080de8f43b400d4080035954b67481a231b52800300805d4100fc7881dc08002f90c16d0803c22c6b8004008002a50ce988805067fd0800108e5fd800e0d026c800160802b690023dc800801d12c001e2a0b00003602a2840006080047f00ca1880d601b5f40008036d9400fc080bc8f000d7c802808016a906276c804e8ba088005a080cd9300201c822408011ef001bd480340807a270015548278080a47500154c83d009529c500002480363f86b8003c082006300015080260800d1300125c8018,
  0x81dd97000780803e022ef400b40809a9100740c801c03edb40012083611f0000c0801a29662c00107e1fbc003003713400322b89080022048dec0024323db4000c08004eb124c7480aa0f1a9001ba01fac400da4cb968019c0831f1300045085240800d03057e388004080164f030a8080561e0214002808187d900165c80740cc8cc000608039dd00041080b4081ccd90003988004022f20000608001af20538c800808008bdd995bc805208000e9080028100f5a10078080258d01b99080120800137233f7c80a2080022308003050199390030080234509343880180808c3b00055880320814ffb00016c801ed1bb58001e434e0c001c080050906cf8480b608001c100beb880c419377001560806ef901c8cc80080eec54000c33232c00961f81f000540522c801ea0801763000b6484f208fd900050100001d0cfad0802808003352fb3e0804408029050066e88034,
  0x800fa7080930806608005cb01abfc80580800125028a648078442f8c004808004cd70aa848050080487900d3248030080562f0008d481cc3f0444005014ed44020816874403323414e800160267b4003008024d708d95480361fcf50010a0842ef30000d4814a09f4d8001e0b90c230000048060080025f00815c802208003d13ca4b8805401ad0000120f648c0036032d9000727872b4001a08019b100bde880100827df900007880201880180046b85054009e63eed000de082761700007c8010080055d02d57c802004d33c0022080048b0058b0801403ca480004176b20005409926a1000018805c08215470001c080ee08055ed0055a4814c092503b00002c8604d8096c0074040d6c000a0807e01000ca8802008000a708000ad02ccd9000c0800ce501a6f0802e080007f080008305a7bd0008b8364c006a080024b04ec30803202f1a4000443e30c00a2,
  0x47cbc000608230cf0003b0800402755800aa080017f08007e100e05d006a0800503004b6080240317b800800800427146fc880c0027c6801ce23630c003408010fd524c7c826c0804b4900221c847a0802273002cd8800a01c6ec0002080096b057f50807608004a91f8dbc8002080008b0800097026c8100280373b000384b40c0000ab5c5b4001e09ec7000200e19b000300e6ef00040107970000c08005650894d880b471db10006051da1000f008043b5000c308138080399b001d408006af4cdc00323c97f0005208011c526f4e48104d8c03402bc25e93c0446080007f08001af2cb421001c02f3580012080068502126480021bb740003008077a7000820801603dc8c000888fb4400047a165400080c0882f0000048052080010f3d423880560800d7928c4a4809a0802a4f0301088006080285b003da480680a949c004e14f3f00030,
  0xa1ccd8004c080003d180600804e1fa604022a790510031821cfe0019e080099b0ea1548070080015b080028d0a9b3d000e03c1d8000a1483ec0030766cbc000219b5300040026550000e04e4cc00100237fc00480800653245874800201aaa0000c2ffd08002808007e10150a8801208003df36fc24801e50f5f8001264a7e4002a0801c13003960800208026dd0005ec803a0802ff5004248801e0aff74000808001eb72257c80481b6e5400ee0803ba5000ff080681038e003ee080008b080017b03d465004e0c06a800720887035000024801208000e30535208384080189b0b605880ea1fe054006043388400980801d21006f1c80100e5224001a080142103830080061d081c00362ca6f80042080074b021a0c800c15b39c00480802309061afc803a7335d8000208024af00a6c4806a183f30004808003fd5b75808092,
  0xbfd0750000048064060f8400ae080416b02fad8800c080094f07098080503d58e0004e527a1c0028080009502c634801408aa24002a081646b000a88800404a9100068080122b006e6080580801bd9097d10807808015bb000f0081ac0800abd00afd88010080026502ee1880560803f5f058bc480520c7c9802900800e750010888444080055764dc5080220800df30096cc800ec312b0005ea3d5ec006016a70c002c080464300127c8034080245f002a0c80383c40c4003a08004cfc17a9080540800fa7001ea88014080013705eb40801c05bf68005c080046900367081b6080040f09804480ea08007cf04cc90803a082ce01000a2c806608016450207308132080049303b31c80661097a0007a060a6c007e080684b00311080480801d3f034ea0813609318c00e6082bf210000b880644a0b2000bc080023933eb18805a0b8fc400040580bc00245b1a6c005412fbf40032,
  0x95d030005c0554a8000c12644000461d067c00080807b3b004bf4803a4184d0000808003290077e08018080019100ea50800a08014b100114c80420a7a780072080023900f2dc803e0802b8d011b88804eccd174081418000078e6ee4800c02ace4001e080048b0dc020803c08003fb005bc8804408007d30123e0803c08da83f000028806603ca0400581865dc00980806c590017ec80241b3b6c005e0801b6b076b18800c08019cf06246080060803ee10245f48030095f04006e0aa1ee5000008801886d778004c080114700fc90800258d6e400580801079184a048002080d4830001b8808a0800959042cf4804c0802ce109285c80ae367290005c080030101da38801c0bfa60024e8595ac050208005cf4581c080300ec0a00006087cb400507ed28c002828ca64002c08005ad00354480ae083f7ab0000b080240805a4d0006c88070080f9610003488026,
  0x83814002a08000b502afa8807a069c2c008a08011f5000f508058080013306114080d4080305b0010b8801208090c501286c80347e0414002018af3400580800e9b05e074801204c5a8005c774d4000be080aef50003fc80500d2bcc00fa08000f1080065b00f2d1011c084cd9b0000588526a060d4003208000bf0e034880280801fe700f6788056047ef400060ac54000280519900026080150b008cfc801e0867bbb00023880960800f9502216c80a60800be9010cb0802008000b503cd70800c23c5b8001201ef8c0034080010d07fd94811a0800067080006b1fa2c90006224c64010208006c56941b8802008035e7002d288004080017f19d280801a0800be1013bdc8034081b7c10004448066080020914e75880a804d6280120080046356821882120cf38c034271ed20015a0805d95000b7c806808188ab00027480420800f31308338800a03c384002a0801f4b0023d0800c044d480024,
  0x800e7d00536880cc495550001c1e25f8000e985d2400880204cc000e08003d7010370800a03cf24001801b5ac000e0800ce36c6590802403f118008eb7b40c004a74904802a692032c0070081898b00048c80140800de5007edc80100810a830002948032080045d2443c0803a0a1e26300000c800c0800577005d8480aa510d6001cc04f5d8000e08017ff000b4480223f0a38002a6eb20c0030083632500015c802c0802501000674802808010f10037a48012080460103298880480807ead002e3881100800527049f18804c080001d08007730af321008a080089b0409ec800e08004cf0a2b908030080232f004330807c09e2d7f0000188018080003b0d288880d808007cd00ce28813a11e08401d278ff60024808000a3030530802e0eba1c00505d556400220800ab5492150802a08027b3000d5c804e08002510aae20802c13442800101b11e8002002e0b800ee,
  0x8000bf86dd0c820408006110109dc801c08007eb00a38c8020917e0400460bbda000660800a49001b5480080804c7f000d0c8036050768000acd1c4c003608d0e770000188168152568002a19df34001808005290090fc80321446e00024080052f15ebb88028cb761800660801d99003eac803808007db070b7c807008002c57fcbb480b6080007f20360080583bcc70000c080069d2e8168804208007cf00312c82780800fb507d56481fe7a1db8009a05e6ec0164047eb400520806b05007e788020110318000a08003a9005094805408004c70356f4802a0801813009ee8806c080a82900090080780b6310002c08029bf009e68801c0800035080014b057a81000e0cc94db00000480ee08000fb032238802002b8e80022080aa5d00027c8024104364007e080023301824080860801f9d0071a4814e57d698001e87531c00920b762800120800e750015748070080a32b00183c8356,
  0x276d80018e107e4c01500f7ce4001808001a3362b24809408196b700029480120a76b8000e080116920d20c803a081ad71000ac8802c08011a700ae2080280810ba9001170804a0800115056764806408098b1000cb48002020d50004e09b767900001c802a0804e35013240800a1f9f14001808001d308005a7011b8d0038bd3ae40184965b74000e08025d91033d880c001edd8006408001df2844608176039e3c030408010af239f4c8012254508003c0841500212080580d0002d480f00c5df4003c08010c10028c48018247e04000a080232702d63080420a4904000c6c60240032b58650001803b1e0002815e2b0006214683c000c0800e9b001fc480300802a6d0da6b4801e0801231000e4880100803e1d030a38800c02ce20006e08009ef9665cc811a1aa9d00088080038f007e008006055a3400e60a2158049c06ce700122,
  0x806689001ddc8020dde42400a25e8128004e9223cc00407b53dc001417f26c004e0b93d8000c0aa9c00004066a6800aa080023908002ab010535000c369e440040050454001e0800fa1030e108036020de40006b162e8000e474dc4001e0fbec0005a8c21540160080006d080015d092a55033229a23800d8081d185000178808808007ed07d3e880504d1db8004008008e10de8e880c6080006b04b50483120800377080040f00e3b90090d227a800620802dc700067c80a008006fb0974dc800866a07c0060080068318a4e4801c08008ad045d5c8032084e32f000128806c080038f0800623006771006c4bb458000408024d70008d0800c08004a90056e8804408006110de130802a079864006a080279d04ed6884c8084f83d000048804a08151a9000c2c800a323af0002c08006d3154eb880165f294400320ae84f30000088006080129700440c8066081640f0003b080e8,
  0x8008bf49a16880180800c5b3673b88016042234005a0807357012b88803008002390e1648801e58667400420eea880024020df0001808063c10022208026081d06b000394802403b84c004c02dd2c00083369c4001030000039aa52c803e080007f9d3a7880582b0a28007808009d901e6d880240b86e00026d9fe4c0046080098924ffa8804808001eb870e58801203a11c006002cab4001e08004fd00ac68802031c5b8002203921c004a250cc0003408010f10156a8801e0800e4b022e84803027d20c002c53ae2c003c16fa2400942406e4017408056330040bc800c080504702a7bc80605cd474005a15b0d00086131e6c0148b6aaec006c5836bc010e08076db0003c084820f6a9c036a04f0c8000c065e5000020803079000a6c801608003e5dcc02080140800a99009368804215f554001c,
  0x8005b302938880f804232801ce08002d7016274821c1fcb4c0126080b0bf0034e8802201f10400501eec9c00540800b990f4e74800608005d502264080404b3b40000608348d10002ac8072080026596b250815e08fefff00001c80ba6441e00048080006706d79080820f335400541a79b4000e61fc280010080f5630001088012391614001e01cba80042112f2c004208301d50000c0804208006b939e8ec81880801ea109984484d425571c000a081f72d0003908036413dfc0084080443b00087c80540808b5700fe7c8074080e1d1000bb4801c13f0a4001a08010fd051500801003b3a0004a02d134002408d9cff000034804e01bb38002a080031300b8ac800408014e300152480540803983000e048030080003ba216ec805402292c0042131208001e0800509012c3c803008008e903164480781845b400746cc32c047a080d32b0064f08414,
  0x2dd23c008c4c6a6c004e55dad0001008000c108000df198c3100564532740012080727f011ae0802a0266ec000a258d98000e0815b57002fec8150078424008e06a3e000f6080963b00507c80f6080c1cd000a98802405550000260cd2c25000004802a080013908003c70350210066406c54001c08019150fdc8c81ee080055128ce80806408025e1001bd88008080155f01224880524e5814001a08933df000050805a09282400a21eb3f803a0080927d0109c88068085c9150001d880060818d1f0019648016080135d04203080060a2ce4001407a714000c037744008a080066500245080dc08005cf01180880e608107c002e0845fd1000390800e7c25bc00c008002f50108748064080013904824c821eb7df10017e08059ff0017c4801eb243b800260cd1c3d000004800c08016d9009194803a082a64f0007208032057664001c01bbac005a02841000b4,
  0x801cb704cf8c826a080017f5326208006080122b019c8c80980800fd11287d480340800a6f00318c80020800ae7085a388024085c875000050800a03f2dc000c080085d00273c802a0678f000181ab8c0008cc10a78007201cdd400de08008bd098ac880f001ef580060080020905c5a88018080b051000298804e08010af08bdfc80dc08019810093fc81380801ae30009b482d008002f9865fd481620802fb300f5708020101210003a080013d8a4704800e2410c000060fb4ac009a08005c90a2f008056482b4c00180800097080018501a1d5003a0801633025350802002ab90009c17c22800648566b000321807940096080178d056a20804c080586d00ef5881e6082eb41000384808c101864003a080010d073e9080742659e8009602dcec003011f2b40024081f76f0004b482680b5f740266068a28002a04144c001608179290002b88008080010101d0d88082,
  0x2049400d6039bb800de080206300128480660802359008be0810a0800e4b00a6dc80ae081b92b0002b0805211f07c0164dac2e40288080046900749c8090080049d2ebcbc804203ffb000340827b59000078801210698c00504885fc00240800f5305c7a4809407f8cc00c00800a3107b99c805a08000ad0800185075901000608027d100990c803c022a4c006e08019fd0030208012087165300004481c209ad48002244aef400f209cf93100001080960800aa90059fc8004038a3c02a20848671000098827611008400520813e0d0002b88024080954b000780807890e4300068080030108004630056c1007e0800d8b09bf8c80400802717005274806c0800ddb02d4d48014080558500a964802408013070014e48022080045d005868802408034130009308002080377500d7b4803458d04c000208047a5014200801c08001f704f728806e080008905bcc48142086488300022882c008023f300b9188078080099b009fb880e2,
  0x26d19400be0805d0b00034880020339bc01549ac6d40008081fb0100008c800a048be8002a4114bc007e0b1ac80074080421f0044b0808808148130012c08206080eabb001b64800624386800180810f190002788024b942f000ba90ba8c00040800a9f1549d480361674d800ba080038f080041b0185f50018029bec002c25e034001c080460901a5a4801867aa24009e028c18029e094b75300000c80da08000e501902880780a9df8000408025f7008c4080240803b9b028a28805a080031d04ceb480de080010108003e50113e9010a1e0ddc034c0800aed5c6b8c800c08038d5021d5c803809fa551000014802a081439f000400803a1a985c0014080057701ebcc8028080045d08005d100828d002c3c545c001008000b518f63c801e08681e50001e0804a11e0c40024c63e8c009a080011906039080620801fd30a561c80580806f9b00111c802c080043f24ce74802e08004456d9f98804a,
  0x8009fd05c238809e816cac00540800fd31c7f2480be08022bd0033d8800608005f3229af4800608199f90006f08038080013d080051700b86100a0050be0001e08018d708d8c4807802d03c00541036740026084f4003580800dd30030f0805a560454001a029678000a072b0400242758440548080030506733c807005b86c00e464e3540050080401b049b2c801208029d7000550805208010910046bc805c24760400044757c40014068cb4002446cc34000a50f47800240801b73051ea0805a08042910038f4802c0800a57682624803c0770d400b408009e300946c810e082a7c30007b88150080006705a488800a3301bc001408009251b658480461cf2f0005a081114004a0819c8d0006f8806c103b70002e08011812e08b4809c08108110023f48050b117d4041e0800347b39d6080989dad50002808001d309ff60807208011fb003b048074,
  0x8c50d0004e0c59e40012081b1c3000230802a766d8c003a6eb0680036080064ddc6e9c802608001fd03f95080420812afd00281c805401ca3c007e46650800180fcf6800103fd4e8000239d3fc00a208cefad000070859e983d84012e5b36880268038d48000c08001c11448d0806e061fe4000408053db0003cc801a080038f13ebd880d6080013729dfcc800e03b57000540804c4b000bd8803408008bf0c0360801a08146cf0002bc8012a000580040c0caf8004408034f103fac080844077b8004608025f90ec67c806208005d104035880164b8acc00d881ad4c0024086814009202f2600028059010001e082adf1000a14800e080059f002978809a0804e0b00a82481b20800c7700dc60843e29c62c01120bcc40002408045490501788014047bf0000c0811b13004ad8800c0837ccf0000e0801208004e1124f1c80fa,
  0x70f40001608030e5001eb4808a6d7580009c08000e50800377010129009c080031d083c7080080ed20001600804ce70003c080f2080017500e74483720327b802e0080017fb07b88800c0e65e000020ab154003a0289c8004438afe0002a09d57c0012046168008ad48a84000c0801b3700166c80de08bec55000040802e0800397006a7480020800115080017507c2e1000a08752890001a4803e08019310f75b080160e3e740030709074008c080052f00328480160800259050b80805a0800cb9005c648032a1c4380082080ae9d0052d4801a080006105c21080b20813f6100042c82a00b57ac051c080d28b00015c80560800a4916de18805808002cf41daf8800808020110095388034080001f100002507ab8100140b25a1d000008804c0252c0001e4fe3b4001402c6cc00700804789011db48066249ed0001208007610060cc801401aa2c00a208009430126e0803418f2280014,
  0x80463900056880182e3af8001c080a6ff003a20802a53a72c001a06a6480040029ef8008c05d10000700800737015a2081fa06acfc03700879f8700003c800e6c355000ba0800dc9003bec81b04e317c01b060d7d4001208000c5063d78813e0800185025684803a082badb000738800215bd640046080425b000ac88020080741b019658801c100004fb7eee080120ac1dc0014222724004608a9dbf000048801a0804357015754801c0800f5901aa3c80120801f4b031a88800c080181d0134a0805c4ccac8003c08000b32d727080880802203000960806c08001850311e8803c08041b7000990825e080485900039c80c8020ffc00100c8244026c13e21401f208044170010a881aa51f9c400120825a2d00007080280805c6f02dba0800608168df000bac80362bcf6800963c27cc000c0ea4ec005003ad8c006c0808da700de7480100801525084ce480e6,
  0xa162c00600802b4b011594801608015910079b0802008006fd091630807208029d50070dc80f60803eb900902082ca627cac00820800c310a5408809c08009430d8e7080f604df940084081317b0002c4811a01afe800500802e03012c588114080184d0e65a08030080005908001072114014028081116d0003f080420800cb30ba6b4802c04f144000c01bfbc000a337818003c08002590800301034ad10018080587b001200801808005d5035c70803837ade0007802fd10000a99c09c00180801c81001d1c80724a1918002a08007270195cc8060552f6c0036155f2800300800d4f00871880080800c0701b8c8809a168eac00c814806c01aa08005c92605c085803dc8c000d2052f2c00368c04f0001a08914c002a0801999019e88800c2268b0001615738c007e080092f3298f8806c08073bd000ab080de08016f7010b6c80180b1504000801c52c0006,
  0x8015c1011e2c805ca5af1c001c1b213c00da080521300ebe8801811b32800c6080361107817c8298080044500bfac80063087c0004e0a0aac00240a65fc00140958f8900002c801c2a3c54001e0e28c00032057974000c02c224011208009c7055f2083620800c6d001454801808e334001608003a9beed80806ea9130c007008280c70000cc806e90663800640800fd90397e08102025b84012608004eb00ebb0800e084f3630000bc83160801307013ae880c8080854b0008f8805a0800ed10489bc800642b248002e08e8a3300003c802013a1ec004e8e300000a80811cdb001490800a93bbbc00d2080bd59000978813a2dd244017e104ce8006e080013701f1d480280287f40026080c731008350801e0800be911d454803c024fbc01740a5d3c0010cabd2c003693cc480012532374003c080030500f3548098,
  0x259820001c08001cf2a7ea88014ccf5000016081352b0002f4800602a91800120800df3075b94802a0806f11000ff080205c06f00084023b48007609846c003c080d4f900108c810408095ad00025c813ebdb3200034080013d0922c8806cb0d7e00002080687100d72480100475d4000c0800b0311f3648224348cac0046080280d0005d080a42ed52800101ef5880006080585d00045c8014037d24006008050350058ac802a080009502a6a0806608006650b0714805e0800a7f0017b8803c081cfdf0007e081fa080e9b9000df4803c174674001c203a5400060e02b0006e08075910001e480ac080775f00e75482d808095750007fc82200800e5700168c8212080161b05e7d8802a1bfc04001c08022b7004e548030081258d00012c804a0800ed517c4588024af532000461ff5cc00029b91d0001c080089f32de5880120837a950003e480060898ea50000188006,
  0x341e40016061350002c73f3a8007c08006830024c0802c1db6e80016081a90300014480fe11c8400006600fd400063bd05800340800377b2e54080060804a5d00222c800e0ae6df3000008802808062830098b88006080dc3f0002c48018080064d00597c80604c2c9c01b803f62c0276080132d00e59083120800b3f002764801008006070b0874814a085ea800b60f361400a0030294002a02e2a8000601a694000c582114007a080072700a60080a80800b8900bc50808a0800d01093ae480160800d5512b070801e080130d0221048044080637d00fa3c800492643c006e08443b700003880100800b4701e9d880183074b80012080cfb30035c4806c080f8cb000f3c802c02665c007608be85f000018806605ba34001e08001613d55108086080485502285c800a08002ab16863080180801bf7004f2080020806371003e3c808208bd6fd00001885240874dbb0000508018,
  0xe5b80001c021b58002a0a07c9700000c804e2e03980084080003d1b2e5081c80800d210030c0806808006850022f080361000047251b1c80280806c2b0003b4810e08019b500e8c8801e08e9bc057008db1c01560506d0004e080019106e2bc8014080279d05c29c8012080286700120880181027a8001e45b9cc00280808891000d2c804206feb8000e08074e7000ed48016033420006e2f96ec001811c1bc002a75a580003408002ab1908a8809e080015101c8a4801e0adf20009a080007178995480600800fad35640c80260574600024083471700008880400802c81000df8803e14012c00d208023b1032c088282287ccc006c08022a30021ac85080802405015e4c8068080ba250023748076080029389ad508008b5a140000a08031db00078c80540800f0705d54c801e1570680032070f6400422efa200022080006108006b9054aa5003c0800b2d00183c8074,
  0x22aeb0063608043e10009cc816e080015b41b938802499b2e0002604c8f400520803229011a3080266d35dc0016080002f11aeb8800e080b0fb000b2480b208001fd08004190091090140081d093000458800c01f5a000040801849002e9880426e0904000ec0fad8008405bc700018080024108003cb01b381004039de00002a0803dcf0175d4806802839c000608003b912d6d0801c080187f05bbd8806e1494140036080047f0097d080480842c310002c08054080410902025880de203884028e098b40001cadb668056608efac000a080189b00dc9880780800665190cc880ba136cbc000204b2c0003a0b5f2c004819be94008402b3bc00120800259007b30800803778000120809c2f0001dc802a62bda8003001b608000a08001a3080037302e4ad000e08048590010a8801e0865bf900010c801c0803c0100c594806c9f43d40054290b8c0002,
  0x1d0f14001c08008dd080bec801e0810763001950800219c8ac00060802c170983c080164224e4002002c03c000a0800a57333fc08020061b800010080083f095a60802a2c8f14004481ac54008a0802345006530809c0b4da8019005e0080038330fb8001604d694001a0819c8001e080220f000e148016080055d08c460802a20877c004408000e90151e480220800ffd477240802c08043c703747880340d110000de080032b0062c480663f8cb8015008001750800283010f69011604e2bc045a080183b00efb880b6076ea4002e08000a705ebf080960800c73001eb4808c1eabf4009a08005bf0028f880920838bf10001f48070082382100134480320800125080021d056e3100120801f1b01b724803c048cec001e1d6ac800220800371144ef4800e080151f0399c8803652481c0016080094d0a5d80800e0ed824004008001af2421548002080085dcf5f2080b8,
  0xcfd58000625af8c00060805deb013fa0805808002a10061508014080019900989880660800ad9001c3c802408000d3b9198c80b208001df00b79080ce3bce7c002e71a7c800320800b47011e04803a01bcc00054081c4db0001c88048b0c3e800f032e4b80086080010f0251cc8028089f9c100009c800c08043390015cc80081e2ce4005e08001671fafe8806008010c9013fc8800e0b9b5eb0000048012081aa530000c8804608000a3085df480c00a15d40066517590002c0800a6f05862882040800107085e50837e0822391000214805e08016ed0932e880060803ae100b5bc80660292200014080064d1f178880580800c9d2731088104080366d01a6c080180811a1d00293080ca080319f0617ac80140a8bfc008857db5401080802ae3000b94804eaf27080008024fb80022807c540062080094f002500803c0820e97000338806c08005bf007fd080a0080006d0f2fd08630080010d2835f08026,
  0x809b450023688024086f137000130803c7ae7a80066180000bbbd974803a08e174f000018800c08001cf19d700800e0803e330007fc803a0800d87334ef0802408002f50702a8800208005cf02eaa4850e08047fb001bd880240adac0002008019a900b380803a08005d13c693c8018cd458c00f008106930004bc8258080007102d57c809e28b8300006526654001608001370a4358805403eaf00018488400002c0800c3110e1e8801c04c3b0017008b8100006365654001e9a8458002e60651c000e0800713141fb080244473980016080253d00090c813e08003ad3c5be08122081ec070000dc807c0806779001f148006080014b0800199134d19001e080011b017dcc800808001c125933c80f401e50400a20827a5500012080a809c87000de0b7f3c00306bc58c006e01f6e8008a0800b231af9b482080801039000ec4804808000d3080079f019b0d00f2124840044808010af003390805c,
  0x4c53bc001e312200001202c4d400221662a80054080023309f810803204ebbc0066082eb6d000140805e173064002408000e506741c80260800a9f0be850803c08399bf0005088010124e78007201cc74006e168878004208005d100ce14801202663000120a7fbc003603e7e000220800577004944805a0802f4b0042a88128080de83005c38801c0650a000240818be300268880147b7510007e04294c0064080d1d700042c801a02f0f800220803565006dd480740800a6707579c801802039c004219c5f8007808337db000578803408029d7064440834e06db6c00321936c00006080626500253c8072023030000a7d5d940138083cbf5000294840e0826b6d000090814c120278000c080244108a080801c080004f044b38800e080300100182c80061cd0e00028033810003606e394001a984770000c,
  0xb66820003e5ef04c001c0e12c400ba080ca250066d88090135618009008002332c7c78804450389000c6416f3c0040080009d01b84c8006086962f000108800ea3471c000a4bf2b80012057e7c0008085d34100003480820aebd000180800fb5001c80801ed05cfc007e080083f0069a8807e2c210401b6080001f080025f0d8d21032a0801f9902d6b4800c0807039008394801e1de6c80024080008310a4f0801e0d3374000204e8f000a811846000a8080254f0008508138080341300776083100d5180004208011ab00989480020217e800100803167040bd8802c08001bbca498080060807c3700480480166781f8006614a3e400300967bc008c034b340054083157300065c80121311f8000c0801877000da0806a068664004e0801c8b0260d0802047bfd0001c0802afb00d06885ac0800dff011b20804e0804255000ad48284,
  0x8002cf018e1c847008010c100dbd48094080062b0174548044696be400303d4bac0004080611b0010bc8030080e81900012c804a039eb0001808040eb0005608018022990022e0806c8f000c94816c0adb8c0014088c94000a10890000cc0801c550024a880ba060684000608000b301984880ae080011b9b1bdc802408530d70000b4800e02d808002e40d4cc003287b1f80064080013708003b9051ae1001465c2280094080cbff003f90808408000d30b47f8803209f13c500001480c0080016f02ec1c810e40b8d8027c3378b001f8080045d01406083c6080b7a900056c8010080208901d0f4802c106294002808013d9000f6c802a057288000c0979e000440c02d800403794880054964890000c0800bdd0daef8806e080cff70002bc800a08040df029b088014805ac00016039d74001e0ac8a800741ae570000c0803c5b001928801c,
  0x9114580004cb937000d4102598003a5ac75c007a08051b9001180801867f5b0006c01f348002a56e9fc008808c5d8900003c80020867c8d000170801e0806b8900022c8030080107900161c801e0481e8028008007c900c0a8802c1177a0001208009550fbb3c80109afa7c007a080003b070508810cd1f130002408003df00b9588014095631700002080ba40b9ec051c0801b6b1464f480220880f8700009080260800d3d1b6d54800aafa19000480800be1063e408048078810002c2c2ef8002e0347dc00420800dbd0542b8803c15ae0000b619079c00e451bd8c027a08015110026b8801808066cd004f088066080010d01a5a4800e77a2c0001e99ffec0036b2b598004243d074001c2dc8340002031528003a0800823222ccc800c0568a4003208289190000b8805408000f108ac40802205b9ec0060,
  0x90346800323331dc003a08687e30000308056042fdc00180c233c00a62c2cf8001e08003550071dc80440804f4902f50c82ce663348009008003ad07c54880b4160c20014a080045d00615c81c81482b4002a0824fdd0000d8815c2d069000502a26f00090081f741000670801804e500007e0801a4d00dbf480100e6ab4000c0b79b40002080098f001c8880f608001cd036cf480fc08000d304cebc801e6406480012080006d04711c801c080486b0145bc803c08007d3003984807408080a500025481d208006230037c88198080038f0212b881a40821d0100081082d608008cb4838dc801403b99c001c46fee4000618000138af52880560804bf1025514806401c464000e38d478003408000e55283c080980802351002b108006b09d4400180f1c04000c080ad0500072480061670b00004038718004a080beb100109480062a54980078,
  0xb8c4400260964bc900002880160800abd0c0a2c801a7f70c80064080a993000570805a086095b0000e4802a1f9cf80084365760003201a1f40244082d45500009c83aa080006108000830a6361001c5d319800380811cc5000f58801e0bbba4002408000b5160e7c800a08006cd0ce9a080d408a4af70000e8801cd6998000440b0ad35000008805e080011501d09480741b6b4400220805fe7002d9080668482a400740808eaf00067c802a052c280058abe4d80110080007faa7608802e08250d9000264802a080698900052880120866340272080085122b3808396080013d08001d3012615001c426954001408001eb01f6e4800a08001cd080037302c2e100c80800dd35104f08066080084105a3dc8070d68a8c0060080110b0024548014a3f1740166080227f0e1b70801e080293f00063c80560381e80010080232f099b88803e4a0b540016074340001a080215b0b228c804008002f50124748042,
  0x8007270243d882e408548e10000a0823a053f8400160805345016500807e072d2c00b40801a2f02e44c812c0800827024e0480020e4ac000220801c330009e480149b3e540054a87da40048a72844002805a47400a40808cad00032c806006a25c0048080dbcb0001dc800a08045c7039ae0809208014d5000ff4804060639c003c515d0c006608013eb000c18800e5c740400162384d00012082c5a50001d4803c0fed840060025704001e062bf800a40811501000970804055e030003c0804a3900ff48804208001c101bb1c80560800c9d002df880580802e030005b880f60838389000684806608000710800257189c0102f048e960017258604400b62c869000b4080a9070029c8802e223b0c020008072f500020c804c03a4ac0032084d1170000b0802a0800d0f005a14801c630e940002db8080005a0800755092554800c0984d40028,
  0x80357b01cb90800608008e109a9d480aa0802d610571708058b81b200056082cecd00029c8120096f75300001c8064042bc4002621aa2000640a85e8009e35a514001002d1ec00121f159800142902f0000a0545040006044e500086080049d0176cc804e080c780034080006d0a5a8083500813267000e6084c60801e070008dc80060287e8000c2ae6d000809aebf000c4153348003608078070027848002cdc37800580801cf9002b08800e04006c0006080394d0511608066909214005809369c001e0930d800568905fc003a08002dd02a048803208020c508db8c802e08a0e7d0000a8800206dbdc001208001a5126820800a05286c001a024bc80004080061f08007e10030f1000e0800cfb00ac548028080298300057c807808001e709d6ec8006080041b008508800e0803eb90004e480166e92200038080095f008ed08064,
  0x837e1300025880300b9fb80038ab6d580022411984004a0c27b000962280dc0048c969dc001c0803afd003a2c803208000c708003a101b179005a1aaa1c00600800e350882c48052064e60003c0800d3d0084a8800208207ef0003f48012080020900a780802209b90400ec0800355004aec805e09ade8007e08004253ff69c80020801b470019a8812a081c77100012c86e00b1b0c0016080079f0ac158805c08063b30226d0809a080032b2f2b54803c082d35f0000e4806801f33c000a6681600044417148000a1348a400260800f07004058803c08385ab0001c0800a08012470073bc8024084ea090001d48044080204d00cc5c808e0804025002c40802408216f5000e88811a08001d300935480140c21d4001208bd701000028802233888c001a080058101b580801203092c028e080118d05534080ca02da2c032a2ac10802480800259080075500c359000c1261f00040,
  0x6dae2400040800cb300d2548018688b540026086506f000028803c7cd5d0003002f6b001c80803b2101e5e080040801d4b0475388018080069d10d3e8803e0c99c400540816df300136c806a07e510004e02dcfc001e0802209003fd8804e01c67400d208005932d7d2886b608005b332075c803c0800b6f003bd4800a1169a00002080086962cf14807808022ed01cb4c80a208000d306def8808e08018712164bc8042080ee7b0053e8806e09027a3000014801608aa8000321d9b04004c08076db0024fc8006080028100aa5880e4574170002a080008909eb5c8006080001708003d73a3591003c08004e101d4488008de11980042080135d01682c8028a7b8b4006208182cf000110804808004cf2973208018061a90010ed335a4002e2fbcf80164080098f00c17085500800bf5004650800e0461bc002e081068d0040388018cd1688007803e718005a2cda8c0006,
  0x7606800500802e39053bb8801c031dd0000e06bb24002e082017700007881a40800af3001ef0809e06cc5c0016080059901a7488012080097181696c8072084a20007408065110015c8811e0803a5b005e44806c0f52ec004e08036350123188014041aa001a8080cee3000270806c080121f02afd8805c0d51c0003c0819bfb001da8803015c33800a2080008b080025f0af91d03be0805d4f00e1d880aaaaa10c000cbc54ec00404702ec00746e3c2c0028037c74002c06ce74009c372fec0024080170f0c9af480400ead1400300dacac0024108abc005ccabd5400f00803379000c9481bc0314bc0196101238006c08014b12caff0802408c508006e0800f29007a8c802408042e30015f4800c084a537000184801001dc4c00cc08019a9075bc4815008000c154d25481a60596c801540802089000960803e08001155c6524800c,
  0xbca7d0005431584800f608004cd00c28480ee0ded2001100ab34000a608173d7002094803e0867cbd0000b880e80801db3000d688012462f24001a0800eb923a3d0801e0800dcd005224802e080b4c7000198806e073b1c0036080031d0058d080040805b3d003f7880485cc6e80146120bec001808000e508002950990ed00220810d27000288801a0f9c44017208000c708000d30f63c1008608008bd011614805a073d8000dc13360801b808007733053388208083c629000048805095bb88000c0800011256250800c082a4a30000988052036324019a080028100c6a0822e08044a500056c801608005110563288018080033d08007c9004a59003623d8ac003c0800955001bb480060da508002c0804a0f008720801e080085d37787c805203ce40003c14aaf80012080085901a3f48026080002b08000a306e1b9003a0c20f4000c16f1ac006c081c2a30011c480c2026690010c080040f0f8d188138,
  0x8007f7002b2c803008000ef05865c807e08016d31ba98080746139e8004c080135713920080fc03c13803b608052130011fc8034081aa9100069c800e08070e50006e88096026b1c003408002ef08003ad01172500bc037504000a08020fb003528805608002e3004f1c80580802a6d00213c8030083743500012c802c1625e4006c080ee0f005164804e08015cd0228d0819e080775f0007ac80041308b400380800eb102a84480544050340052080007f386c1080ae08323330000cc8036080022d0d0ed885c0080099b0d928880a8203f4800160804cf3000b7c80c608022ed006de08018080026b00dbf0800c376488000891e0e800dc81441000060801ef7003954802a080013315dfb0800808000d308000f1089361001ec4b6a400e2aad960001e08002f504a88c80920800a7f6e9740804608b6aa700003c806637f608001a416a4c008e08000c1080023b0c8899002c026440004008010a50023408024db64f80014,
  0x804cf102365c80122d5138005808001510d64e8802a08018430cb7548002080ab71000b0080540acdf80028a2e808005404fe6000f02aa98001160800d2d1a3f74810c08250eb0000cc80fe08004550218c08030081434b0033e08018028850003602b1b400344dcb8c000e080283100a9c08528081de790000d0800608028df00152c800a038a9000140804db1006ce88082c1da54002c0802c8702543c8006306740005838b2f0002a033c8400623219f8004608183110000fc8006080139f00d1a0801208081050027e4809c9bf97c006e081b66d0003c88342080468d0008bc80100809bbd000864804a0801a930066708034105d980006080160700803480080811b15002a7481300494f4000c0800fb53c1e0c801851285c001e083f88008c06af7000162da08c005c08001070120a4800c0801ba70037f4802808016f7000e04807e11adc80126,
  0x808f990065d882340800089080018502ef3103040800d2d013b18802c3c4490004808024c500a0a080340bf9e8006024121800480891219000078800c0800293005a9080d2059ae401640b8f1c002a0800611039170801608006f702cba480120cb340000817cd50004c080b8c7000be8801a0807edf00024480185a7c3c004c0af53c00fe0b7d6002b881853001e4467ec800680416d800340800a9f36cf90801e021534002a0f49e0000608010790327fc802a08000df029f408054527688001a08938b3000064804ec30658011e08a8c4300006c8122080161900ba988006367b1c002a2c48f800240e02a0003605c5ac0010080176300564c8054022ecc008a857208017c080003508003d109362103d8079f7000100577b0000c4fc3c8000808028510385b8802208000835a903c813208441190003c08018262c500032,
  0x80069d0226c8806c6c8d0004640801597009c9881d2513a14000208005090800515002d510004095f80f0000188086253e140070455d6c000e0807835000b80806c0800ae700e318805285281c007e0bbc380032a9306c003601c28800a82bcd180064080ae59000c60801e390a8c001201af4000620c3921d000004807c08884030000248008081ec5500175c8022080091d005b5080440800a8b828808810c080028326499081f80800b570019e0824e08003b3011984805a080b27b00845080240800745052328803002a3980034080076105e740815e8463f4029e08008ef004218801e18719400360415e0000e08027730026cc8010080014b054a8c804a080010f09c3d080a0080098f09f690802c05945800a808015410ed418801e081c08b00017c80584dde34003ec3dc00001225ff3c000a020c28001e23d9b4019e01cb30001e0801d5300599480ce,
  0x802bf90219d880d211211c004214dc3000266714ec00520800a6f005520804e08012b9003e7c803ea4447800180800e270062188174062930029e456a8c000c080094f10ad8480502f762c0046080220f1048508020080085f0030b0801c08010e7035b98805661fed40010080557901bd448014031ce40076080006d1d3c58809c08011f5002220807408002698c7a188010080129711e9c8801408005ad003890803008000f1080023b027491006008000ad55fab0861e080009502941481da081087d000b20802e0801e890e4a5c80965467f8000805fb4800044f9ec0002407a0280006080370302a2ac801808007eb1ec1ec800c080115902c7cc80540803a5100138c803208003b94b6d78803a080202d01e54c80a80800295023c948012cbc3d00014080f21b000e1880820809a4f0066b480140853ac0028346fa4005c52ed9c0030081f8b90001e480242db654001e70c630004c,
  0x803b1100293080943bf7d8002a05dc5402ba08000c108001b72b17a100100315000032041e1c001e587ce000de08011a5000d3480d62af078007e5584bc0020080103f0032e480ba1dead80004080006708001f73912c10296080cfc500785c82c2023190002010a230000a08740d700014480141fd6d4000a068d000008086f13d00019080040800b03029d48806208412b5000274801010000972937e4807ea6dfb8017c827ff0007e080025f01e974801c0f18fc000e08013f9000c4080c426ebd800b603ec9c01600800fd100de3c805c0800da34481d4807e08053b902d3e8800481b4f000540896bed0000a8807a080d6af005974802a0be720002e1b0bc4001e171b8800240ca380006cd667e8000c1dc3d0001404013800be3cf0fc02a6373e600056080471700130c80400a5d1d300000c802603cfc80058,
  0x1096c8001208017b9007b84801e080005908000e554b2090012080429105565c802a0800cb305c0d080200a62d0064801fd6000180b4fd0001c080009d080025f08b54900021af05c0166182c88000872f5d8005e080628d023364801e18fde0001a433dfc000c0801a7d004b2c8066080004f08000830530a9003611a31c000c080007f08000d301c00d002808074b700182480665cc3b8001408030d1000ac080be08033f10088d48062080001d080091d07dc8100281378b0003608003f505262c8042080146b121ec080de06db0c00fc08119a70031d4802608be40001208014b700175c80ca080b963000798808001cfe800de0800dcd013ec480ba36243800c408006fb263610802cb16398003647a10c0028819384003e080531501d5c080fa0820ec900156c8150088b06700003c81d608029ab01720080ca6f4dc4001e043c500026aa030c0076189588003843c7d8003c,
  0x8000df0800611021dbd001e37efc0013e082040d00053480de0800a390808f8802ca86f7002f2088ec690000848008731d4c00180800c5b001394800408089b9000e0481a408004d5011bec80147bdeac00460806ee900190880540f7f20001e080474b0006b4800808021f10d2154804003dbfc001a0231e0000c0800d03017de880100805e750184088048080003d06a06880720801951003d8c812801b6ac00b2b7b580002c082b3eb000a188042080b215000314802a080413f0021708030081014b0001708222045f5c030c61805c00040821ab500053480140827ccb0008ec805e01ea98004e08000fb01c32c801e0801a2d0022b0802a12ac2c000c148e2400907714a4001e33e688002a08000c704f074806608002830070c8809e03dc34001e08005e717f9308016080274d031c748038080085d007c0c80ae08047a501403881d8125f28000801d91800d20851bc0046,
  0x16113800340800107163a7080300804d410004b08054080dfc3000318803c08006a30082b08014080028310e7d8802808060cd012df8802404a9700080153d1000183a5f80007808003f50bb45080420858529000274802a080018d0e643881540815841000ff080a8080058f556740816e685fa401c802001c0020c89644002e051558000e0804b59001bac8006085df79000110800c020648007808082b500039880640801675004ec0821e391d84003a08000890800301101c1100800801c2b000a108048080010d01478080b2d4b434001a080109d00a048800a0805f350007a48086080023908002e70149a9011a04fd6c01245a534c003808053ef0045ac80060ebb10001206db4c004208029ed0013b880887a3e08004208078d3000384802c080a2f7007c948046035910006001fb30006808062ff0059208094080f977004a588152080075780ff0c803a08c7bb300006080ec16f5980046,
  0x8000951359608060313ce0000608000b3080010f01926d01161e2a3800360804f87006fac801ca1fe14000c53ac9c005608007270055c0800a084690f00015c803e21a070001c2c6cb8003c0786000014081169500012880640804205001110807e0466740050080e4eb0021dc80be082ae806480800481004458802a08002dd080076d007e9d000e0809a8b0016488054098fc35000010800c0219e8003621fdac005a5ded980048a034a8000a081589f00308481200803bb70259bc800e3d49a8002e080022310b66c80360805e2b010dd080140801d7d0f08d8801c0800b47002fd08032080cc0d0003ac80780801307225ed4804601eff0000e19129c000608009eb0127288012080366b06cadc804208006b9005540807826d79000043507180176080061f03dd2c813c4e6ef40122081fee3000ce0802a01afcc005408022910006d4821003fadc02804911540116,
  0x727b9c00c630a350016a0807ce500ea9480040810999000a2c806614d9a8003e6f038c002a081d4cb0003c8803a0800b2905a08480240804fbb0007ec805a08180af000a08801408002f90694008118080043f0374d085d232014400701613040020080b5df002dd4805810926c002a08001f7023e988026082946b00008c80224871580012037614001208012fd02ffd0803008162370019b0800e07dccc000a0698a0004212b01c00141a42ec00ca081d4a30005a0806808052ab0044f0809608014590437e482701b48f40016080136d081d08809608005170035ac80180800443009294800e080652f0008608006084b03b000044803008118e500011c863cc82f7c001e08008230064408040080454103eac08006087b8d700009c800c0800a99001c5c800e2bfa0000180800dab0011f08022ae860400140800407b1d90c803c162044002e0800e9b048930806e080050b00908c800a,
  0x85b3d0003c0811a550002a880483fcb08015608151400a00859381000174810a074ba8018401ae800312347214001a0800071077b2880540803509006c80800aa9f194002c04625c007c024bdc0042080448300364880363b261400142fc4a400a2bec040001c065268000208003a1011b048058326ae4002055826c001e4a44480088081ae510008e8806e5594fc0298272b5c003202c288003c08004fd1ef160803a0800133080023907c2e5027808026650379e481aa2356b8009003c248012608de20900001c809a080044f089868801208087c7013434803e046c280030103808001c0ac890002a0800b999bb1948018080569b0069e480a80800c890037bc80440cbdf4003a0800685563a00804a081e61f0001b48028647964000c08000c502fdcc801e080014b014cb880560644ec000c0912fed00001c8034,
  0x22f2fc00140800611142fc4805e0892f8010a031064024c29948c001c08d09bb00003c800c24f4d4006e49a51000461bd59c00440800f2929f93c809a03a00800240819aef000f008002088726f00004c801c0800edb0157d48020080a2830042ec806a08ecb190000308038083676f0002c0817808003cb04eb108018080434f000360807e080bfdd002ae4803608063170004c88248122fd801cc080006708000b508faf102f40800e87007b78805609c30750000148004d1d804001808164e700075c8018d3e27c00320801cf3024c10805a01decc002e141f6000060800b2300f60c81020668700048297a80003808001c9172370801c3f85c800145696b0002808002bd0076e0808c08fa38004808000c13b913880543740f0000604793c003608001eb101218805e7a597400b6080626500d390800417a82800aa604204002425f864001e,
  0x80050b093d74819208081df006a6881ce080061101ca9480300802add0137048002075728001c080004753fbb0800e08008e91a79ac80cc39a78c0006d2e87000c601dfbc001c081450300236480500805c8700206c8052448cc8024208005d500292c806402cc7c00120803325080b088078080025f009a988018bf09b800c8066668000c23bcd0003a05763c028a083abbb00005880f608000e50191e4c2089a21ec0018545a84002002a3f40082080008908001190923b94068377ed8018602e6fc000a0806a3d011ce8800610e9e4001e0805cf9012c60801a08a8bcb0000dc801e0802ea30027b081060800053080014b4788fd01ca617a100004201648003cd3a3d0002c15ee7800042189d0002a1737e4000818634400480807993000b14800401ba5c016408137c9001c4c81c809b532100001481545347ec003008030bf00fcb48024,
  0x53340c001a03a1a8002e0800b9b16d82c803817dd24012a09f911b000018800e080025104556c800c059834000a080f42b00027080140d50f8000a080492b00545480d80cd53c002089fe240042074b000004080014b0ada788012080028103d374806e0861f310000c88064080179b047c70803c0807219000f788086081aa9b00020c8072083dd3f0002d8870c08085510027f0806208446d50002448036082b8000247b6448005e7340040030ce862c006e08121570020c0804c08024a1002f288024080769f01122080361538ac007208008052160f0803208a21a500003480a60782a0000e33b53400060802185007c48801e13fc4c008407dcbc002a08028750011e0802a03e6bc0022091a88004808006850164b8800e1f20dc007c05ff0400362d2d18000608087f7000aa48060041784014a080037108004090102a901160805ae50004948100,
  0x80011b022460806008008e9001a608024082925500006880640806c650034b08008080028707ec40800c0800d0f001198801e0c631c00042dad7c00ae081d3770000d8804e332afc00480bb9d4012cd727dc001e08006c5008a788038040ca800344c5630000ea55a7c0010080a5430014dc8020143924006a080051bd3812081920800e87015cfc869e4849400030096aae5000020803a3074c4000e080098f146c908054051b7800ae08049ab006afc803002470c0004080bd4f000e64803857ef54001ebfaba8008e080538f001df4802008f307300004c80102a876c003008011a100735c80140247e40034080af990016bc80320801763000e38802a1777dc00fa10000173f7020801e0801a031cd9c4806608002b301177880e60c06bc007621c120001a03ffdc02f202164802a802855801380800841002c7881ae0800fd900129c8030,
  0xa2b73000180a67a00002083d4c000c19df9c000c0804625006fbc800419cf7400560203f8003c08001251bec80802e3844ec000e816bc8003a04247400d2d4b7d000120de06c008c08028d900080c801208220850000d080880805273007980804e0808af100027c80a803555c021608007d3001d58847a02754c0384038e8c003c0bcafc00320568100052050cac00561b37c0002e07f85400360803341000dc880141d3f50000608014b700c61c801278c2e0000c08003df03516880040fcc00006808008f5002950800608985d90000348040080281300e6348008095e34006c0800a1327089c8048080254f0009c4801e27b4b000300800955002ab0802e080007f0319bc8044080d99100031c80780800a8b00791c822e080020901202085f27ca3dc00020804c5500a7988036051424001007b4140026,
  0x800a810089a0802a080051500f0b480e00604e400d008035ef0813cc80e608011c5020a208292020bd4002008009230051748012080f4c30003e880ac078c00000215d15c000a0800871005f58805a0eac3c0036080281f003eb8801e08000f1080018d022dc5000608002f505fe8080080801733002b10804849e46000061c58a4003c080035906ff2c80b44eea1c037808263b10000ac80de2162180070061ed80038021c3800064a50b4001c08009430b541c801208032c9003b10803c08008410061f8801e22afc400082bbf04000601f1c000280806b870027f0801a383d1c001c6e8d34002a17f9d0000e0b95225000004804028562401f40803c65003ae4867c08003739e9b2c8042080085904b5d080aa0845edb00019c801c08004e10218ac8006299cb8007e08001cf0c627c80308b0404004e08001f72671e080bc0800e5901c838804808008ad6fad388004,
  0x8004490b65cc804607c8600036c0023400140801e4d00250c800a0800061080418804a15ba3400f022019c00240b1d9c003c08002a508005290063150010080e575000c548018125e74000e080010d0158688012a4068c001c0804c4b0089ac803cc2558400c808009490059cc80b8427c74007e080443b033ca8805609e6e4004009cce4000208281870001188018020518000a080abaf0001d48158080077900a00485400818dc900040c8168057b74004e0803899005b18809408001850207f0800608017e103345c80720806f7d0003608024080046304da48805a72c7bc004202a4e0002013a860001c1ee8f8000e0817ae90015dc802808017b91f2ce4807e08002dd3b31c0802c3da458002e0805bd500864c801e08003fb4c4910808c03f2c800d20dae1c001608021350009a880442829e0005a06b92c032e0801a931f8b70813a131fa400be,
  0x2897c00100800fe9053e2c802a080035b0184208008126a7000340800dfd046848800c0808a77004ad080840997173000018802608002e300a4cc800a080f5210003a88024081eab5000c6080320802173004ce4804c0801693003d74806c0801c7300ae84804e063330006801a7a0022c230a7801621b336c00080b84c1d000004804e0809a0f000de8803a0ba024005a081273f000330819408010b1001f88812a08080f500882c817c0800dcd1f0b448096a672f0013602e3ec0108481194003602359800140817d97000100801e0824163001184802a08080e7000cd0801ed5af84001c080f06b0002dc805a08012730a8378802c0800dc7002a70802e0801ac90e4d44800e109ad8000c08005110800599008321003c080cf80096197a0400426633e8004608002a50c06fc803e080a43b00bb70807008000d353f67080960800ddb00eb4481aa0800e1700b31085640800f250037c88002ddfa44000c,
  0x42228001a080dd7d005f0c802838000039a7e94803208175f3000470806c0800cb9227bd8800a080e423000204802411c01c002a48da2800688ffb58001e080037323efdc8042081d2430003988034080303b0056d0802408001e705b038807408005ad18134081980917679000010801c4d3c58001402f5d0004e090044000408027a700a194802ad9e0d800307b67f801320805a1f00246c837208023c900fff081440d1dd8006e1051cc004c08005290fa53c80121874700014080227f08dfc8807008007c301f518808c0800b150255d080124d4df400402776a4027808011f5003d3c80ba9b9a38001613b44400aa4dfd38008e04b27c00063d0c200020080075700a8e080a808007551e4ab082580800bfb058160822803121000e20800a9900347480180363b400480800f7f002dcc800808029d500ea7c80a00207fc0008375604000c,
  0x803419001cf080240d4c38003a08fb2c00060805c29028368801408a3a001180813adb002d30801a080052f09de7c80040801b311a9cdc800e080862f002b8880700803659006c4880300c3a6800060801387004f2c803c080166f19ef84803203aa90003c0379a8001c080024b017a0080e408007f7001f68813a08001f702df7c801208004bd08006fb004fa103c681886c02a07271bc023a0db2e000040839d4f0001f88030913de800067faa8400360804faf00b88080122b4724002c08002090077b480040ad49c00d208005d50169c8802008004450fcf08803410215000a2080127903f4ec8014ba7b7c000608002d702dfc880640807f6d0013b0802c092738004095c058003801dc78001e0806caf002f3c802e081b0b3000ff0804874880000600aa1c000f2080230b070db480940801b4f01b0cc82780800083080033b07a6fd03f004fa5c003487d32c0012,
  0x61bcfc000e06ef200046132aec00b63f9c2802c401b56000be0a0826100000c8276203e08002608002e70dac8c8036339ec0006408022910008888012058314004e0801cf9076458803c080017b2d21c0807a02a80c001e08020630b47f080580800185016620800e0803d430486a481900800577028efc8092080002f0b3380802a3a8a4c00606a0ea4001608003ad06c84080120809bdd000594802a093738004888ea0800da080045d5a760c8390090e54001e080134f10ce28800c0382f0001004be10003c080008924a248806c080003508000b5299ee1004208001b70090e480800805a950036648166c9aef002e435aae800a0081df800183f3258004a04258c00066c42c8005eae099c0098080413300042480580801c2d19bc6c802a27ab78000e081c26700016c801e0813a6b0004f080780a8ec0005493e5480024,
  0x8121cd000b6c80360805cc9000788802a321cdc0072078160002a0803ae100170c80941318a40018029664002601e7580054226240000608090af01129c813008f0040038333efc000a08006df11c01080500815035000190801c19b5e8003c083b21500030080140e02880036082cb0700032c8048080012508001510f03a500129db698002e080345700150c803e08222a70000a0801808fdd0004608005b302c91c808a05c790003c08001c904d2688138026148002c036cb0002a080374f0017d480a8080164f000e8482260804643004b608032080247903e14482aa0bfbf8015c0801f0d02aa50800e01c7840052039270001411e25800240206c0001e08044bf043e2c801c0819ee90004d4803802bf0400e208184eb0016f8808a0e67540128080024b080025900855500588a2274004407e98c007805ee5c00b8825f840090,
  0x8345b90000d080be08005fb01284c8030080b087000e4c8026687098002808010b1079f08803608003fb00bed48030cd044c007a0800f070596d8800c07c640010e08013d900372485a0080065b08c24c802208043b50071a0802475982800500a37e5300000880220800b1116bc6c805c2e1bfc0058053724000c08001c18fe6d48008080011b32eebc8016080096b1998a880e4080063d0a605080844b3138005c081b9fd0000d0806a0a4f89b00000c804808004bd035034801e0800481283a70804e0d31c40020080199713081c80281ab38c003e154ce8007601fd4c001202e4e8000608028d5040e3c80360ddb2000c0080147501482080481f557000260800eb900795480de0a4a08014204a34c0024080003b080006109c23500261862b0007e88be3c0046080016701da78817a08008333cba3c801a072d0004b4080047f024d0880920471dc005201ca700026,
  0x5c560c00c001b464015c08358fd000064800408002831bad348060080021d08002c502bb9d001204a7600114086679f000138801a3652f400580a1364000602c508012201b9dc001208ec8cd000020808a4a8ae40040080060d4bb9ac80141579fc002208001fd3c83a0803e029c0c000a0fcd50003e0c0244002808000430667d480ba295470002a08007370043bc801808041b700192c80120800815cf6a08806260190400ac0804205027ffc82a60800065080013713740101860800a49030174808a201ea000022225cc01420800b7b002d4880020caba63000004803608bee25000038809c65c6900036023ad4005208002ef4781a08156080038b04d49c807804c0d4001a08054f7001f70802a0800d4f08b09c80160238b000f8080d6bd00302080b40d96e8001208059450017e480be037f080038a564180030444868001e45f1cc001e,
  0x39b2900064080356500100881640804ce700076081443181d8011a1800007b10e5c80360801b2f063a488046080079d015e3480068ecc20005410b2e80018096d080098da4a2800100800be903a728802a36a44c001e08b29af0000488048a958b8000e08009850d1e4c805e0800053080013908acc1039e08003df684f04811808007cd00234c800e08ea48000cdc64e000428c756c000a038a18007a080138b0ad27c80c41289c401bc08000e3026f64803e023e78001c93a4a000260b44c4016c080309500564c8090080094901ffd4801e0770a00036c5c0dc00320ee2d0002808024c5009fc0806c0806bef0074b8803220dfdc0036061b58001e2414d4001e089ef15000020803c01b818006c08008e100629080660800fb5341fe484ce1e56c8004e2136a400460f45c000660803d91046f2c800e08c992f000098802a,
  0x840d80014088599700002080603b4260000408c1a650000188006203a6c0014080928d0005fc80789137e4001208192bb001b1080ac3f5ec800267c564400480ba37ff0000048006081b5000300ea1300036089ce4004c33150c006608001cd0745e0802aadc4cc0062080d745007918807208005ab016c348036067d7800cc0800161d8b660800a67bd74000c0411fc00e01a7ea400f602ccf8009066f5c8032408026290171a08160a261e0001a080062b06e4ec8028080079f05607c80ea0800853153b88802402ee000084085733b000048800601adb40060026fc400380b0f2c02d02967c4000a0800359331b48802c08040db000df0805e0800d13001e84802a08000a308000c102d1e1006c080066573df5880860a21c4001608003cb00441080300807e410009f0800256d224004c080ebb1000d5c800e2cfd8800e4,
  0x824551000c4080dc069be80024080013302e2c08002080227f1403bc800c0801b9100700480420800593081e2080040800355028f38800e080264b0cd954800a08001750694988014224a4000160800c2f09abb4802608003e526d95885161834f4001c02f934001e0803ec9008418800208015410161d4803c0800f07006284804e0802ac5057b308016c416ac00a202d7200002030c1c005e08000bf080030101aca1017c0800c5b03d358825208993d900002c80fc01c9640012806188000a0556d4000c086bf750000e4802cb2cd2c00822bc3e0002a6b0364005a08911dd000078806208354130004ac81000802a5f0008948114c384e401a401c494000208001a301eda0800a0805fe300063c801e0800a810038d080440801efd006158805808008ad0031988258091bd8000261c31c000c080b0ed0030448016019f2003c66e481c0008c6941c009608a69cf0000388028,
  0xdc8a20004e080b7050004bc802a1d2ef0010401d1280172081567f000294814c2f4254017408012b50f72ac80460801931138fd880060802363043a1c800c04bc3c001e08fae9b0000188008152db800700628f8001229becc002c08188a5000394822208010c90a4b78801c1c91d0005008004a902879080a2080078d009164800408001b1080028d046915004208001070800199035e8100489719d00020b29130018601be24002810d2bc004e089ba070000188042080049d4d8e0c80ba0801f751212c0804e169344001a081e407000b30804008008a5001a70804e08350830001a480620800517041fb0800a4537d4003e158d8002d408018d721262881b655425c003262df2800fc523210001005cfd00044051cb80040080af8b0009788048c78a38003c08013490089a08018055530006608010b10ba66c830238f720008403bea8000c,
  0x80157d0d8c8480c00803bad00075c82820c204000a40800755371098811e323c1c00382b573c004008009fd00b3dc80267e260000e208025cf018dec80240a02b40008077f3c003443cd340056080045584d73080be08e62bb00003c804e081176700022880149342b0001e08004810146ec819208000590800089083bd10156c53ccc0010569004002c08010a50539b483c008790eb0000c4802e080032b8c7a5080060835a73000084803020991c0012080008b058f20817008005f310264081a409e475f00000880220801837009ffc8080aa5a1400dc04536c000c132b7c003208f000004608008ad001b0c80060525d800360800e2f072864801208006a10502f880ae08013370877a4800608000a305c6708020023590003a317004005008003133a2d0c803a080184d09583880ec080052904c19080d60894e4005002ef84005a08009491d5370800c080004f0635d881cc,
  0x800c7318c8c8811a4a5964003c083c5db0000ec816e0d8770034c5b5e88000e032314000a113328000298e9dc00b208007c3002dc0806823315000dc7076e8002011daa80004080044302a33080b40876ae7000108806ea62dfc0034080047f946f74801e080003d03adb8801e08000c1033a2c80120b0f5800540800595264600806206d27c002a9e4448002a08000c706fc0480120a8790000608cd77d00004c8082080c56b004620806816eb90004c02062800960800acf002eec811c702fbc021408015170129248050080566b0007c480e22ca768012e2ab9cc000a0929f8900001880f80e69d8003a0804c150003b480060827f5f000cd880180802abb02386880140800295667f90804093c9f002a80800a9705ef0080060809cbf00e4a4802404e58c00120803127013288809c080041b02d290806a068fac00380278bc0064,
  0x8005b301622c8036080be6f0003f8800c070850003c08000290800125060929003608002a501161480240d096c004808002f9009d24801c4b272401161729f00090a564d00114766a08011e40704c004405bd3c000a0802fc3008a90806c09da580020040838019c080143b0fdb0080126ffe7c001a0800097080085301c359005a08008e1001a3c8022080013903765080200bec90001808d2e8f000040809cc8e7c80088029a18000e16663400460800e7d063810805004ff300004c99eb80108051c7804acd88cc0000a4c18740006a9c1a000122d6ef4003e0801a89000880805e094304700000c80140802467006f3480409ede7c003c02c79c030e0808fb7001a0881720804de1000bdc800e080d3970025188016080091d0456b480020553b8002a25129c003c08006410c15bc806c082e25b00013c8016080c8110002e88008,
  0x800a210a39bc802c26a85c018ab5d730003c0800b2d09ddb8803e0800b157ee3fc8078047234003c1dc824010e080598900bf68802a08013f30c9bfc8012080359902fe408034080016708001e700d3f9003c4daae0001e0804b070028448020c0e0d4001e42f3c80076253b84001a0811be10006988048080e29d000a7880229e2ac401b2084666900013080be080042d00d6a482e899b79c01ac74ce940048080432700aa2c80527de278002c1141600004080033b11bc088014069c7000120800683002f448036ab472000040801159037f38801a08c8b400460800a63006a38809e06be1c006a29b488023a0814f47000aa480560c236800240a5e60000c020b880034080005908000b307f7a100ea08025cd000dec814418e97c02468e3bd80104081216d0004d0800a06e6dc00328317e8001c0800053cce58080b008037d5001fa08006,
  0x800e17069878802e08c8af700003c801828fe0c006c080277700d7c480484745c4005045637c000408019a9005a54802c0881ec015a0806b590025b0800c08522bb00034880f00803d6f021a98805c04d680006a08020e700080480960cc180000211284403ba0804a0f0006e8807c080092305db70804a0803419000cf4817418175403b49ca5ec000608024d90034608016080207d016b0c8012080d4ab001650802a08129e30001a4805a08007b5199c6880d2080032900fa148036080ac93001d58800608008ad00650480140c236c000c081bab1000efc800c0800233100ed48004024c2400f68018a0001408009e300b3c880040806b9f0008d0803e08000d30a544c80280800fb32db784805a08006a30040b0800c0800b9b003fa880a80800191916338802a16fee401fa0a6600002e191d84001801df7c0050942a2400e80803a1f00684c8356080017508005cf011499011208b03e3000054800c,
  0x800b230151088294103fb0008008001c908002650087d100d801a500006408006cd01dd188026080673100a444803c256b2c006c690e9c002a457558001608454c01d00800281010fdc81cc080023b08004e101a6dd014c0640b40022501fa800060803d21008a0c805409e296b00000c80121633b0004208011c34592048086080a35100022080760800107080050b01c585000e08040210086a8803a2b9bcc006e086bfdd000058802808000ef0ae6a880381ecef8009cbaed100058080124706d32081ec0c100800500801639011c988022080026b022c5c80182743bc001e081a4530005b8808c08060790022a0801608135070000cc802c080ad65003a4c8082080955f001728823a02b404006e304da8001e08014450014748018080197923dbcc801008000e308001c9051d1500320855ee300017881f802b8c803a0080e83300025880fe01b91400be265290006808082f10003a0800c0497780018,
  0x869e400540802a4f047a3480603c58b4006a080e8310035e8804808046cf00dc9880065418e400a21c18080054239070020c080c575001c8882fe08000e51a093480600800233007cec801208031f700c0d880020801087002ef480c00676f40030080002b0800337091eed024c08009e30c7e4c80fc098adc5000014801c9db5940014080401b00991c800c0800265143b9c803c64042400120a36f2300001080100827e51000f3080300809133012b70806608073c100c264806c0815ddf00017480120d3c98001e0801a05000924802a1cd088001a0800cb501d42c8004cda1fc03d408004ff02536c80162c72b8002c415070000c1f1ff800dc53cdc000aa02c72c00280302dc008001b46c00400803c8500294c800c08005cf2e206c801a08004c1007a30802841a00000e0080009d1abfc0801201d14c00280806317003924801e0801693003f908092080109d001a9c80ca,
  0x6976c0028080072726b704800e0806f1700850080c408000a303e238801808182390021a8805007907800424575f4003c0811197003f5c802804fefc000e0fe540009aa40b74003e080050b251ed0809408037f3001908800208007dbae0d1c80161aaee800440801fff047bd0833c109ee800649b52f00186a2a4c4003c15feac00141e6ae400420809127000d408012cfe96c0016080065b0071d08014038bb800960823b0f000314804c081bdf70005648158080021d080033503c40d011e34b5e8001e080004f08000e9c3b3c5002a08018c11368788020089d63f00009880a60801a9300201c802078eb0400160802c2300c390802c0365c801420800f2500300c80120807b55000d50801a085244001e054160003608015cd00425c8040093c95700000c80080800f4700213480301bb984001e15edc800540805da900f7a0800aaa1564003e08166c1000f10801e,
  0x83d3bd0004a88142062c1c004e080dd7d00013880121b3294009e080004704f328801608022310d3be4802031855c0006459a4000240c0e7800186f14d8003404b96000260809271001ed4802a08003d108004eb00f64100340282d801280800ce50024e880b808016e512be6882f0080a223000178821608084a9000a6c800601f700001c0802a5f008d48808c08007cd0b1f70803c296d38000608016b5006ddc802e0f1650000608007c9213c0c80cc082a4850004a480188e7ebc00600b54c40158088cc4006008001852bca4480100800af309720c803018528c001e080018d17c4f0800c03a188003e0809c490091c4803c03fc94000a08b5673000030807e08003a112d38c80d40822dcf0002e484060800191c1764082de0269b40036169208002a0805aa1007bac80220800a9300fd80801a08011fb00b1bc80701ce39c001e0801feb04b0908008140e60005a,
  0x801837088e80804c0802a7301b79882a208000d3080033b07879d002e080a289000828803604b9cc001a0827db1000628801e0814dcb0001dc8022080004308005770994c900420803565019d6480240802f11026e5c800e080194916994080a208016a9008f84803401c47c006e9bd9c8004c08019fd2050e0801857b79001560801b05035e2c80500800d2d00302c82b808207590011e4837856c9d40018097574004608005d1081a68800c08001d308002e703f27100540800623899f5880de080033715d614803084f3e4006001d2ec00380c15ac004608029a70006908026080116f13610c801e01e9f8002808007d30505f8801402a790008806a3e00056080016700f6a48018080070900f34c8010080009d08000a74851fd00b408001150f41dc801e080242908c64080682537f000940801d09022c38803899f878002e082ce15000a5c8072080120d0021a881c20801a6b0064ec820c02806c00280d331400e408005bf0332ac8296,
  0x8039dd009ef8829e089ea95000024804461ceac0066678688006a08005d116f23c8066045b2800080800fa1005428801008500ed000108800e2b4c44007e08009890019c0801008005170389a080302e2cc0003c04000800020392740054080143b10690c81666df3b0006e104d0401b408001b7080049300abb501f4080664d00284c810e5d4958042025adf800060800527048f44803a0ea828000c5f8e3000680cc160002e16173c00128c1c60000c053b38005406eee0002601febc000608548db0000f8803408004cf045ba0803008004c709378080060868005000204801208008db00a890800c448a2800360802221018bc4804808000fb00f474803e080046300484081541b85f80152080050301ba94820806ed84001e080013d248e988044a46860002e20cc3400060802e3704e40880200801471005eb8800a0c9b7c0032,
  0x122ba000100809c230007808044080c3cb00252880160f6dec001e080024b0e01f08020080071398b1f080160804df90381548038080e25700382c80b2080013d08001c9018db103720800293012c3c805a3d08d8004a75c494005a08001f3007870801205b81c0094addfcc00ae08b3059000048845c02c1f0005c08021fb00cf3880300c7718003c08000df08c780803c08016db062db8801e4ce2bc0022080042702482880320800493004c9480301e617c000a080a0e5007230802a2d171c00740806449013a24801c9af2e4002c1a506400120806b95000dc0800a22d904003208011390b1aa880663a42dc004e217be0005417de48001cc43200045e01ca5c0012107c20000a44bc8c000608002e3005d00806e099adc001c08000a30762fc80600f060c006e0809a610007908048080009d01c3408052080005909f3b48008de11ec002a,
  0x802923000c74801206fff807ae71a99c002c184a24000a08000351d3e80808001c48000be2820e400020802d89000d00803c01b83800120800653005a64801c080033d01074c800e0805219008630802a06fb9c0042859c880016c927cc0030080474b0012fc802a50c298005c,
]

theorem S0 : RSFrame.seg 52999895000000 52999895999930 0x410410410110504514004514104504414410514410514504104100110004410104504104504014100104510114400414010110404500104010410510514404110100504014014510514414500514114504114414014404100504010010004400514514114410100404414110500104104014514514504500010410510414400510014114414514414100504114504414004504100104010504414110500400404110504514014114514500504010400014400514504114010500514004514010510504514104500110000510014514514504404410110514014414100504404110504014110410510404410114500114014410514414114455150514411555555514111551514555555551541415551554451555514515514514554550454514414555514554555551555415555415555555554555555551555555515515551555515555555555555515555555555515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999894991808 0x0 D0 7564 = true := by decide +kernel

theorem F : RSFrame.finOK 52999895000000 52999896000000 52999895999930 0x410410410110504514004514104504414410514410514504104100110004410104504104504014100104510114400414010110404500104010410510514404110100504014014510514414500514114504114414014404100504010010004400514514114410100404414110500104104014514514504500010410510414400510014114414514414100504114504414004504100104010504414110500400404110504514014114514500504010400014400514504114010500514004514010510504514104500110000510014514514504404410110514014414100504404110504014110410510404410114500114014410514414114455150514411555555514111551514555555551541415551554451555514515514514554550454514414555514554555551555415555415555555554555555551555555515515551555515555555555555515555555555515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999895 * 1000000 ≤ n → n < 52999896 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999895000000 52999894991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999895 <= b) (hhi : b < 52999896) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999895 52999896 RSData.cov b hb hlo hhi
