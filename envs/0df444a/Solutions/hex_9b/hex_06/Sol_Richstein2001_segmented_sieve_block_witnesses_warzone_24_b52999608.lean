-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999608
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:06.200163+00:00
-- url     : https://prove2.me/submissions/b23ce616-ec9f-41d6-93ce-58499df764e4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999608. Every even n in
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
  0x8dc97500001880441b7f60003620b6dc0058080035f2c6cf4801e085788001eae8acc003008917d700003c80c808059570244648036080074f003bf0803c08038050007b8830a01c46400600800713020c94803e080002f080006b0919d90096ceb06c001c02973c0038080187700245c803a4289a0001208010b101728c8036080253d031d1080124987ec00440c01ac001e0800053095948805e0806ebd000cb48008080315d06ac3c84b607ae7001e00800c6d009f5080480800d810489e0800a23d8040062035e1800540800bcf0025a0800ca529c800281486c800500c3308002e08035d50006cc804e0388e000181e29700012080834d01145480180aca7c00060800a6f129d508054026aa8000608011ab027bdc80980800049080050b04d27d00160eca00001e73a28c00080804b4903b8c4802e0800fef00b208805408791cf00003080260800ae506160c9636,
  0x6d3c5000020670dc00961c5e60001008013d52bf5c0808c01b1e802161d136404140800dc900151c81ce01bf580046080decd0001a480184044b40006080009508004fd0395d1006c08040a9010a28800608032990004bc801a03b858004e1d0fb40004080aee9000444801e92aa38001e4f8e94000c1759ec00320933ca90000408046040cbc001804dcdc000c03995400b408030950593948020080033d08003a100e5dd00280805d790002c48060a08a2c000e58080800ee08028df05a4748020081e03b00088c807e2a2800000a023f4c0018080045d0168cc802a08043cf0041e88024080183503c960803e0905b4007844433400ba2fb9c000e8080076d0aaaf081bc4e19f803ec08001fd30a46081ba080a0f10009248026169a60004213871c004e4268c000340800577004cc8806208272e3000284801208011a74707708124,
  0x8000fb075224803a0a7b50001e9202ec00360800a99003dc880600800bcb04d3b8801401f76000421360fc00580800c1111627480a80801639001eb4800e08033a307a900805a03092c0004081802b00195c800e2051a80058081082f000bb880300848ff10000488066086fb8700012c80120728b800365cfbec0006851bb00024777a38001a080050b002fe48072081057f0001f0828e0802069075ed4831023430c00421fd0d000a2a3695c0036217f2001ac06c9b800dc05dc900062096aaf50000148046080013901c98080180804969000630801a0801f1b05de44805e0801bef167b2080240800bcf64c788808a0c22140024080e9ef0006b4806274f288000602b95400640804b6500f15c802403b18400060e7db00026080c3d100040c8006409bb8005450c1d000340800a3100b8388020080016f010498805a520e5c0172,
  0x8002651be6408002080ee490047cc802208066eb000b5880180831dc90000488140104138004808b350f0000288070083272f000318801a08058df0004e4802a0801d9f00d2508018080551b01e22080360405ac000c09de2d9000014804808014bd000b14800c08efc6500002c801208003c715f65080880582c0005c1864d8011a096094002e0729d80092080569b01f11480880800463010be4802c02f02c06760801c7301bc008050080009d080011501cc610190080064d002640c15670c434008c080010108004bd023f3d002a02d3280058901758002001bcf8000a08005e7005f4c803208004cd10834080120cbad400180b9bb3f000004801c062334004e08003c70056b88002083b11f0003148016080244304fb18805a08001a508002e702f31d001a08032cb031d80805eb9c0dc0062080045d042100812c29c2b801ae09e6ac012e081181b000430801c12724800f808002e305dea8800c3a16b00486,
  0x8083ff002a0080bc08005c9003ba8820e085dbc5000054811c242eb40198322d3c0036637198000a0696e4000e150d580004080017f2d4c2080380802b4f008950802208187070005ac824e0801e7116b71082285c2940001008002f5004ce0800808035d50004d0801002007000720827707000234802a65f1a8002a08178e7000a4480501ea01c007001e5f4001a08000a3473a10800407aef8001208024df00e8ec802608005773b7338801c2e90800060080d96d0039c080180801f970025508038a5dc60001c080940100346880801ffd380120080107b1f2a5880343d8240002008002cf0800371007f01006a0804bbb0014ac800c02871c003081fd8c00380bf134019011d0cc00f66a894800ea0801543053fc4833c459dec00f044247c00da0239d8002a05884c000c080944500307c802e0803995057210803c08000ef1303f8806c,
  0x2a58980006b74f8c003e08012b5048170801c0e9a1800600801de1028b7880080abf82500000880f608969ad00002c810e080474b03b14080640901da1000048800e31769c001608a76d5000090808c241b58001c080003b2519a0806608021dd00570c809c08013572ebabc8018044b8c00361f35c0000c9c3ee80012998094000c0817e57000b0480140815805001dec8096027da800b404b5f0036a105ffc004208000e5080052f03bad901a6080010f29545482f8080193305d75c800c7fe71400a808014cb1633448056084f680016080899b006aa4802c08002c50800557009c8d0042081773b000a00800c08013d500152880c008002a10b472880060833fe900017c801e080458f0015e0803a08086b3002b14800c08001c905670c800e045e08007c0818251000180800e039c040010080130d0017f480363f38b800204ce298009008013eb02df08809a08002d7055e6c802051136c0082,
  0x802c81005c04801418715c00060800101036970802a039b44009c080181d033c94817208008530117c08344080be270002d8800449d2500038080184d11a64080460801c45021054806e33b4f80004080112d00399080320806079003464801e089a6ed0000b0802808011a70066608006080065b265ac4801205ad50000208000e516b814802408092830011bc8018571f9c001c05dcfc00122b7f28000e075c5c00ea0800b990d76f880ac080024b0098d08530080405d031b10802808000bf08004cd0297610042082de4500036c801220e0c800324490a4006606c75800580801fa517afd88024134df0005c0807e2b0059388018073cd80010080bafd008e08801e0e85e400506550040058080015d00f87c805008d210700004480fa096d08004894ebe800200805689002d8880580800acf0077888020080229d005518806608013ff00166481c808179fb00233c84bc08004ff04569480be,
  0x654a8018c08001152b1d308086192d6c003a080035520d8d0801e081eff700063c807e08000a7042fa8803e0800e9b002134800408194bd00117c810403241400400fd044005c0800fa7025c24812652f29801c808001af9081e880c0850198016e080783d0090dc81da08f87d900005881020802c770067ac801c08000b3025ee48066080b0e90087008012022ddc002a08003e5016ff88008019fe801d8080006d0c57d8802a08048e5002afc800609e448006605cf94003e0803d1b043be080161c0d4c004a01f3a00018080055d01f2b0808209dc44001a48fec80082080061f0070d480de0d36f801560800dcd1c2c9c804e02625000ea0800b5d00a9bc800801bc44002a03d598000601ec4400a016713c00446a719400189cdff4030a08000e308008ad014fa10048070dd000380825aa70001a0805413dca8005803a9f80072,
  0x265ea400c4747a5c003cc2991c02640803d6f001e848452059048000602bc9c009008007e100448c8006022be00004141be80024080006d08000ad7c20f100180634e0005aaa064c001a08026dd01e95880180299080022080a8050050f4805c080848b0026e4801c09e16c000804e8a4006408001a500f99c804e08016971f1460815008000e3080033502664100560800e093f373480c60800cfb002708819c3a4fd001760811a5f0005848184080164500165c806e08080db006580803ca4f908001608007c903240c805a0d59480134080230301f9408160a13700000e4b6aac002e080019940879880300c8598002a0801105007e3c80180201b400c8c9f7b400360800dab0056d8806c08005091218d08030080092f0387b0815408078950015d8817693232c0066080007185de90806c08024c50091a8801c08002ef017700804809177000a203119400d2,
  0x80085f0ba22c806408002e72bfe8480240ce3c40002030670006477c9e8010e9d70dc016409123ff00003485c408013eb00f58480900804c15001e2c80464c24b00032080273702bacc80960806857000bc080220805c0b0244bc800cd9c41c000611a19800120804c8d0004bc805c9be81c001e08083e7002440805e68b2540042080109d001680806e08057e50008fc8034053f6400060805fb30100b0800e0804483007964801e080028712d5e8802e0476c400cc083efe700009c841028d91403ac3e0214008005ef9c003408023ad003b948042ab258000200800c31023140807208150a700281c801c0c16bc004408008e907a2c480164e981000c80805855026aa0800c4d94980022448fec0006741138000e08a86e300003480480b566c0064042f54000e433ef8001808003a90040e880700806f17000528801450b8100036,
  0x17347400e8080d91b0058d4802a080187d139b4880140800f310026308024081d07b001408804c080664d001dd0805a0801b3b0cc8c4807e0302a0002c0777f8003008086d1000218806c76ba10004608090c100092480123ab4e0002c61ca98002a08003ad01022c80300800a8b0022f4800c083b77f000124802e0801d41002ee080d2d73bec000c0800925003f6c802408000b304eb9480320681b8002e0803cf702769c81a488b83403b4b060ac01c4080120d0045bc801008001df00b69480320f6fe00016080191500708c805608184c70005f880fc08004076358d0810c080025902c98880ea080013308001850d5ead00260806641008b8880040807b170077708056080952d00053c806c2d7a1400240805e2700027480f60811e5d0001188076080a3af000174803e0802e25057cb0800c080061101d9d880a00c95e8001a095accd00001c802e7797180008081807d000a188016073fd400380802ba50191cc80cc,
  0x6d2280008205289c000e0919a0003c1afd080030c3af78003a08003df008acc802a08000c5080026b0c33c1000c081cbdf0000d8800c7d3eb0006c08a678004461a5300034113958001a08000a30588ec80162a3f78002a01a5ec001a26f8600010080008908001b10dd1c1003c080009504d77880862520dc00526587b802f6080963d000dc4816c0dacf4041608006a1026b48817208043f9001df4803e082ea7100039880040801ea1000cc080080f989000a054d230003c080057708008dd002da90012b8473c005a080f3050050a0804a0afb640040765e04000208000df08000ef10c1d90040079cf8001e8b84d4000808ac8ad0000448006d3be30001608da20100003c806608216f7000b88808016b2c8001e080023300f58c803c080033b013e5c804850f3a4000a0800bb700a3e081ca080387100805c81b60800be1015a60848427dcc8000e,
  0x2aac4801007431d8000e080074f01b9c480a0081bae500015c801a077b48004c0802807004ef080740801127005ac8801c08024cd051c90803c0803e290042d8800208068d1012c8c807c0539ac009204b4d804780800af154e178801a01ee740022080277700b1f0808c0b0f43d000008805e0ef72400741b88dc003a080c655003b40803e0807735008f2480223bc70002700800d3f2c74e0807808038dd0015f08008080022d3d8920806604b094000acbe2c0006c084f34b00007880083607280006836e4c00040804aed001cbc801a08049ab002410800608001d30800347047ded00ea01c7300060028eb0000c080bfd50036c8800a0819f250002ac800208008ad051ec0802214c3c4000c0bfe14002a0803e810334b0802a500acc01fa080fb8f006298846e0822081000124813e59b2b0001c01d62800f06abfa8005c0800853ac9de0810e080022d0313fc8042,
  0x21aec003805521400309fcc7c001e083b9a10000888006080e80100013c801e08686cf0000b08004080153d08d7c8804e08030670016bc8026037600006608129c70009ec806690339800c4080620900e9a08038aadbf0000609982c0082080113926f8e0807a5b5a34029e0800d87202b30811a3b3fac001803837c007a0804a890006b88072080529301fa84801e0abc337000008803ac479ac00020800c5f061640802404fe9800700801069033a38803e0802905004bc4809608ca7001000800da3119e5080e002ce3001a22cdf0c0042d13bc80002198c8c003c080280303b36c802803233400080805d470008cc802e0934b000cc1c294801aa08006070d7d24819e080055d014088802073a258001227e3fc009a50b0b000480801bbf03b22081942e82380048085a3ad0001b880940800371939d808092082aee30008748012,
  0x808fab000298803408000bf0947a080140800dcd04fee8804608005ab0083f4803e042ad0003a081dae30001a48020a1d56c004608095e900171080780800cf10375c0804e0800ce3130ac4803c04aa240002080491f00d0188082063c6c0038080b6db007cac8004080ccd1000a44800c095b78b00000c800801d65c001e08012b54343c8800a124a340008080175d002abc802a44405003b81d6760056a08000e30800115312edd0068a3ab04002208012bf31b79880020800935c31d748040088e54004e2680c8002416ccb0000209fbb4004e0f47500018081ad77000940800a08182e1000144801202f8c80008ce4448000a21ea5400740800e5901b28c800608175d5000730801c375d68001a1cf42400360809f91000f58800a6a90ec00024611800018d8daf00004080127d001998803808007db002b88804c080fc790003c0846e28f2cc0090,
  0x47744c004e057f0800040445b0004206e67c0002080016fbea51880060804723005ddc8006431b7000940801b23006ca8803808192800400802f4d05c298801a0800871024e6c80900809c9d0011a4801ea47208000a08c61b10000548006080121d17d648800616ec5400f608000c5025710805008002b300e290808a0880ac016c718cec003e814258009abcf78400a29bae1002ac025a8802ae0800151233d7c8046492c30002008cad00010080024b0b41b0809208003a900a46c808208001070b7a08806c0800463003c908002ab9d24006a083651d000078804a0800dff001b4c803a08002d701071080200805e39001210800a1120d4004486771c007032e314007413a59c0022080091d002e388044080782500110080060c767c002a2f81e001bc08952990000f881e408000b30c3120821e080246b08deb4804608002590246a88008,
  0x8017a500c23c809a0800737069948803e786d4c001608005273f1d408008201e300040100001f299310802c0800ceb04b388801e0803fdd00131c805e0412200038c43b1000ba0b0444003a01e5b80078482a1800a84b8ef800680c4a08001808014b704abd882222acab4063a08007f701fbf08156080015100cb348014080aa57000eec801e09c680006c0819cc30005a880100800e35004c98801e0803b7b003d5c803008148fd002ed48030d71324004a08001e733f818803a0801e8f0666b4800208005510e4880802408001855f1bf88012213d3c002208005bf017f108008080d1030053c08018080022308003a102b1f1001cabfc78006608573ad00006c80186ab4bc007a084fa090002088096471e54001201c8e80070420d38000e080900d000df4806a02bbd8000808000a70293a88084020710001c080351d004c088264080022d4cb990803c08007cf04d14885a2,
  0x8001a3080030505dab90132084c3bb00026c801208168fd00016080400a2ea000120801e0103c3fc802a0819fb10021d8807a04032400220b0850002414adf8006c01cdd0002603d2d4001c080009d080021d05f7b500366c5be000021738e4004e0807a23000e00807e080038b18bb9c803c0bc42c0022039858001478f260014208000d308000df01781500cc33b0dc028a0800e5d00e1d0805e0800e09255c5480a207ee100194082ed5700006880060815b0b0002ec82020f99d8002411a6f0000e08005c95d3524803404fc2c002608047b10018a0802a08011150ff1cc801ca419e4001a75f320004208070ab002e7c81720801d1b00403880e601b13400542c0b1c001c082169d00009c800c01fadc00c888c6fc00040301bc03c6c2dbd002d627d0bc0012080072711a0c0804a37bf640006080028108005cf00af61002e080612d002e5c8014,
  0x3329580012080214f0271d4804a0800ce50017e08016080d393000234804212bd3000140803ba5004b28803408000e540cda0801a0801f7b014b4c802a080017b03d7488082cc37ec007808000838b1f64c036101928002408003a1078690801808000c7198d80801e039ce4002c725b54001808005bf24230c808808003379d427480ae0822979000090807804992000502354c0001602861400180a275c000e40bae800301257c8004008155570001c880cc848a90002a100009d0447b4802a0809b2f00bfe88044487ba000be0801169219abc801208001f70b5200802a2e1904000e080015b492f10804608043bd0014ac800608039a1020aa8800c080221b000c60800670e42c007e080008902df48804204428c00121f12500038080bb4f000f40801208112cf00016c80e2344028030204e0c4019e08030fb0163b8800a084cc370001448084082a3b500093c828a,
  0x8000172434988014a3cf000052082e9c90001bc81f2080300d005d4880b603b0cc00340513b400382d5ce4002a19f220017808002cf00699080fc359508000208100a300200c801008009252a3aa4802c0802c57020b6c80100800d4f016824801802892c00f614814003ae08003b305d9e480aa1508b0001803ba2000ba08d20fd000014801e08f267b000050801821e48000300359200030080025100d34080ae0802221034c6c800a0815b69000bd080ce4d7c2c00a2024df0000c0b13b8009408033a30532b0804e0809e0b000294802a06834000a20800287041ae4808c91054c014407396c002e083097f0003008036080052f005ebc809004bfe4001a0801fb500194080cc094748004e08009a350560482d0057274003008068110045bc82ac0800bcb00799480640800f670a6524803001c0d40030085405900033c800c080050b03258c801e,
  0x8001fd14112c8042953dc000621f69c4000a0eae280008052288006c0800f4d00490081180800b9b20097082d60803feb0008dc80380807b3700094c800409c122b00000c819e0801ca30019b083a40f921800180807f79000ef8803c080800300358080182effd0005208019ed00954c80488fcdb400980d27c40010080cb3500021c801808581a500015c801423770c00180800b9924fb2c80106c7ca4001204200000080266b000661a20dc008a0808225004e708070080077300381080560806e7700151482523eab60019608116a1003aec80060801145000d688050465e98001c59a5d00002034b64002e08000710548d0802c2ff43800ee70773c0308dbc25402dc0813e97003b24802890bd840036033ee8001e080079f73cd1c8038080052f082dfc800a0802db5000708802c38312000820802ff508982c8032080150b00cae88088,
  0x816e43002b68801a02e39c001808003050092b4807863b9b400540855c1b0003048034077cf4002c12718c008a080024b0789f8804808099d70068988042955cf4007608fa543000018802009cd8800184bfe78002403e350000439ef28001808035ef07d8c8802008e85fb000028801e08000e308001cf05ad3500700387cc004e08007094fe0c0800e0800595041b34804c08003e5013f7480140caae404509b793401f86e12cc023a080358100322080600827c07000160807c1677a8001847b45800300807dbf0173b880480800ceb566d48801228000053cbdb4c02a0803d910231f0802a080594b0035f4804208009f504dc88802a0a15d4003008073c900210c8012080036d004da0800c08016690223f8802a8bbb34000608000e30213a8801a035474000a0800e090051608018b0feb0002c089b28002814dcd8001e2071bc00081581dc001c,
  0x8028070d589480240d970400140827e6900010c800a08009ef00ab60800c584aa8001e3b3e2c006897123400960800151080019103ef91025601a72400020929aa500002080ae03c284003408193bd0001a48030033dbc003e08006f152cc40807c080021d012b58800e0812b810002ec801e0583f001ecdce3f803fa0cd404003c08028bd00ad948020080014b060b44801c01cca4002408024df000e94805608004a914adc0805805115000180fb2e000026ce984002408016a9227a2c8004b1195c00061dc40000360820bc006e089743f0000b8808a08000df4b574c80a0080027700cce480a801fd4c004a03f080005aab130c0010084055900003c804e3a3a70003208420c005a08044c90073d8802a0802ff9000e24802203c7e0003008005cb0033008050080083f06236080ac062ec804fe0af5cc009c08007cf00d314816e,
  0x38e64002808009498d606c802602249000a0078bd0006037bcf0001e8d8cc4000e0290a8000408011a7002310800225f45c000602cf60005a0800b8d07d4c48028080011908003f101b2c500c008003a9003f6c808402d684040a08010b1051d00802e0801c550127d4802c080017b01792c802e083af00026080131912d1cc806a080beb100015080c808003b333b840806a080217d00147c820c08015490047bc808808028d9008acc80424068c000689d3e70001c0d8f78004208016d90016748020080a585009a4c801e080d6e1008638801c094080000209ec31d0000148022c357480006080317f00d67480aa92c9a8012403db900006366d440018677e5c002408004bd0030e480060800c11006600800808000f16a93d0806c9d2e48005a3f3914002a091d89b00001085c809eb80001ecb3e74004408184eb0002e4803c4ca0a40070,
  0x802203006768806c08019b1001ad081686b61c000ce08002ef5499dc80045dcbc4001208054b300d27880502b5db8008a09646400c005d4e403900842e090000d4801e08042e3003988800a02055c004e0ce0b8000c0800bb90c1920800c460ab8006e5a5cfc0010022f7400121376b8007a080668900143c8028718554012008011450243b4801a08005570c84d080888f4c6000b608006234b40fc810e15d7d801420809737000204808a0803b5300eb8080c808002a501481080e80214e000c60866ee90000cc80625f72b000ea0840bf700004c800408002653ed2dc805418c714008a025f0800c24fb4b400ae44c128003408000950368d0806e01ccdc016004ad54012207ebb0006c0802c39036b7880583fc4f80050208ec80088081f74500019882cc3884c00048080ea890022f08070080013774e0b08092,
  0x14d954008c0b86b0f00000480060ba040002a0be894003a0800c41307fc8801821ed18015c02289000b460325801b608071c9000384822e06dc20000c08093f70034f880325be80c00300801471000d6c800601c23800300244880034080007f0241b0806e9fb5040042029b30001208faa4009c0800a6305105c81180fda4c00cc085dc9d000054805008016f716a16480780bb61c00287bfb1c0002080f5170059d8800c080440900449080ba080b713000c64802e1ffda000741aff680058080156b017118807a081195300094c801e08002692102c8809acd9b0c006e280e5800a00801e010018a882d6c5f5bc002c08000d3016874802808060ad001cec802c03f4f40052080259f091b1880a822c30800329b29e400be08312c500010880ae080085f01abec81100802519009fa480a80811cb9000704801e06274000ac,
  0x3b8bc0044085bed30000f480240801849003bb480b8085ea8900006c82d0080067f01e11482f408014e72519f480680805d4f01fb748018081ec0b0000a4806a053eb000660de4a400021f99a0004201b424002e0820bcd00024080421dc2d4005c3cfbec002402cc5c00d832cf8400221c9cf800b004f4c800120d3da400ee08001af0a3db88048224058008a08000a708001335a6505002c0cc940f00000481a271263801280806b3900cd488034309f30000802e2a00042912d94025e363ee003cc7863b8001c080285b0199b0802a0803c6b000bac80240791f4008c080a1050025ac807c0818e7d0000e4810208000c10baae0800e2ba2e4006a082df8b0000f0801ebc90940020085afe500005c80c405709c008c0b4fac01420800757027ab08032617f240016080534b00060080483197d000f05660700096,
  0x38a85000d208000ad01907c804608080ad007fe081be085131d0002e4801808100a5000d04805e9d0db8005009be6f90000088034045150006608007130095dc80500856f29000044811a08002771d7cd0831208289cd00010480fc01aef4000608008ef001c288064080cfb30002a0802a0813b2b0001a4803008018e50bc43c8036080036d009540803e08029830154cc805809657c00060800db76bdc4880181a2ed800b40801ba701029080380802ac5097d00800a06a44c0020088f73b00008c80d2619658036608dfa8d000064804008241930003e4807e080c221003fc0801808012410521108086080649f016084803c03737c00060806751000b00804608002092a04bc8006080059518c4c8806c0800065080022308da51007e0801979019764802c022bf4007c1083b402ea189cb000e8080127110b4e080021030ac001208010e700dc78803a0800f4d43599c80480802659026304800808000e3028e64802e16c9f8007e,
  0x23394003c050c64012208015110030e08736969a5c0044a3535c0016080103d1ce9c080080802e390026f0801e080e7cd003b0c801608022e1011028801203687c008a55e330000e080548f00333480100802e2503b5ec802a08000430d158080562d021400900803ed70037fc8028080bfdd0002dc8050080006b04c804800a57b19000200800a610d3d50803a04d3040042a6e468005c080572300ba40800a080187d006d7480260754a0013c080191504f63881200816cbb0000a880d80e6f88036c0804e370007e0828808011d104d970800201b8a400240cc39400ae0800761006b988012080e1bf00376c807008003fb0c8bbc8032082f5d3000200804c083a98700016880bc08002dd050150803c052888002a4ba3fc001c1e7764005a08001078507e88038b3fff800d20627bc002e080215b00859880780800371069ca8801e0801343345f6c803e102ee00048,
  0x8542b100009880960f802400820f3f18001e0824f850008f4803002e02c001e080052907c560800e03f8740028176784003208008bd062b70802808116ab001c80809c083097d0007f8800e080edc500070c80b40809f2f0004e4803a08053ff001fb080561790cc003408025cd09261c802a01b22800202727c8002808d1b5100001880602162b8013408012df004870827a0800acf017514826c083b70d00004c8028080030508003f5005fad004e08009e370546880120805c7501a844805a080428500936080320469f4000408005fb0db1ec80ce080b50d0017d88046080092308e23c803808164e70009f4801e080102b57fe20809602d8440006041de800162bff14001408001fd01d17c801c02b854002a080690b000948805c088cbab0000d0819e089eb400065a4388004c0801393001770800801ace000100800a7b31968080180411f0001808041ef002d60802408706790000a8801e,
  0x80649300031480be08000473854408014080163300ee18800c0800d1f003100803a1b690c00320db9b8016008018ad00fee8801e0800095080026919c255001202077800420801733007fa480720800b934daea08020080094f1e2a2080125de2f400700804879009534811c080d7b100047c80ba13e73000180800223027280814208081a7000b7c847c1c70fc000a08003cb00a8f080860800269080076d006a3d002a035630001c762af8008c1e29c0002a49304c00a60299a00054080015b01ebe8800832d5c80042081e8cb000c1480061aa1d8001c0800971004da0803c7cc098003208005ab01ff4c800a1340d000660800a6702118c809c080002f387354801e08020270020d080140802197000de8803608192d30002a4804617889000620fe51c01c809ff9401ead43868008c32d050054c08002690190d8801c16cd40007408005b300afa880040802da902dab08014,
  0x8000c5013ad080140800e3b0016d8801801fe38005408f8f0002a345794002e080412104ea20804408008a511fc08802e0800d8500306c813e0801e890eee00803e18a3dc000a0803a7903bc7080361df49c00688c3554021003df54005423720c021c0800e57001b2c810c0df134019a0803e050037d8823a0800d2b0053a48006080151f16c9a8804c1be3d0006c19cc08002a0800a39a4115c8006adc2f8001208039fb017454801a080028100fa408004085e2cb0001c8800c108ba0001e6ad4fc00f808032ad004f8480660805e07002788805208005a70363b4809c270144009208b2c4f0000688006080565f02579c800406c1d400f6080138b00520881400b2228021c080142f058250832808321f10004e0800c080009d080010d73b3d9007a3f1954002e08004810033d8801e080703300192c803608002770800409020bb100383c10600004080131902d978805c08059e9001ee08012,
  0x800be10070a4804408001fd01d25480460800469014988815c025a70002c080095500e3d8810608007cf00e7e4853a08097b70051788120080002f08005a70beed9000e080016f41252c801e08010a3091300806cbd54680024080025105c2a0805208a91f900003c8096080bc1d000690800e080283d00a234801808021a1000d4c806a0820cc30008d08068368ea00016080011508001af0eefd500140800b5d002d14804e0803db5001210803608018c11784748078376afc0070027aa4001808003350065948024080f2090019ec80960801edd00123080300800679132ff0809e514e7400dc08004e100b69483907d915400260800805695e10801809046ad0000208012030bbc003c080267b0b4a34815a080035b21cab0834a08007d30088cc802808000590921e4800e0801279072df080a0080051508b230801203aadc002a08011a7004968806c0801acf0b0580803e080cdd900031c801e1455980054216ca0001e04a2dc0048a8c94c0022,
  0x800599009d2c800c080181d00108c801a0808ad700755880400833817000108801e08001e712f6848018080299b0095dc8060080481d01d0f4809c08002bd03fcb4800c081d60b0000fc8006080aee5009e40801808001af0413d0808c08009f542d058800c3572600006082164100044c800a0567c000328b20f40070557f4c003208002c501e518801c0804a7d00096080320889009000064801c103f14006014793c00240800dd300378c81940874d1d00004480dc05c1b4002c08041bf032324823201f86000c6057bf400e00286c402a608027ef015f688174dcc8e0004c08046d30009a88042080010d03c684807e080d5590001688026021524001e08050d50016008016080006508003fd0a0f8d002a0877053000180804408016c3018628803c095d80001c080008b620b98806608003cb01e6cc807208028f7002f88804e022ecc006e09566010000208078080154304def0802e0800e3b01e1d480b60ee4f80016,
  0x81576d002148806c08001cd052a40816408001c90394e8809c080224f07ef40801808004a3563990801c183ca8001a91646c01300d3e2401e2080218500ac0084c002aa80003696680400062b4508004e11fb2c0014279184001e1cc798005408072d9000c208034052b7800a80801aa709244880660802333000a74803c0801d39001bfc800e4842f8002408000bf080011b03ef01001c0800515007908808a01a964006e10df380034044850000808000df02d3208034100000d0800067350149004408005db39ba7080222ac3cc007e1f41900068080a5e90007a080120801df50014748132080409100536881f8039b7804b679cf2401140800977126cdc8216080143b0153e880600a63825000008801c049650001e080027703ed6c802404d1cc0006329be0001e034e3c0030080004709d79480120800115080045d019aa1002008002f9010ca080280800a39031e30801e,
  0x80002906d58480d40800fd305cf84804608132a100072080240891547000078804a0800305024ea481e6082a0410005c8804e0800871007c7c81ea43b348007a07b584004e796e08005e0f54840066bf05b000bc01f358024a080025f00804c80e632031800900412d80082080817f000444807a03130000100800e27018f60806634b5dc007aa048a002c2081012f00012c804808064ab00719480300805b8702a2c480124c7b9800ce08c8bcf00002c805a0801bbf0da2d88088080006b08000e513d41900207f0628006c081fe130002308012080427d000844802208032ad01ccf8827e080146f00fd84843008018a701ec9c800608000b32b794080060600fc00120ad2b0004208003fd01242c802a08000df0cab4880140d0ed0004808016cf091d80804c254cb800500800e570092a88052080029505876480b41f24bc0002161498005a762c8c003cdd0014003a,
  0x118bf4003c42f4640048080077900b294800608004c100c2c0803c080006513ac48802a02213c000a1690e0002aafad3c00240719c40006b87d4800265d6d5400d8087752d00003480060c31f0007e08003d700878c801608e17a9000018801a1eb63c008e1d38c8016a0801d2107f67c816052acac02060ad297b00000880c608499b500008c8012080025900b828807e02c8fc002204b1c8000608055850003e4804a080008b1aabc8802e080721900cc0c809c080036d4cdde48002714430009c080065b1794c880900b0c080192057974007c8e737c002029da24005e70a1000030080043f0800761003d21006e0800c8300e0b4804e0b0f180022041b8c000608394ed0001688054100e9001dc08eb133000028812a0801d631c5294816e080d159005a488056080623b0189d4808e367f80002a08254d700014480421b6048002a,
  0x8000c701ef38804c08014e30c8c40806008082df00048080900801a3507f7a0803c01d0280006080051b455eec8032080245f006e488022a3c0d4005008074b900b69c80ca080027715f90080fc0800f6b019c98801a0805bc9000274802a080538300488080121687ac00066f5dd0008208002930092dc804a18849800361ac36c009c08005bf003694808e1000025080008915817901a608005110031f4821c262ae400fa0800049080013344058100200828bcd0001c0817a080269b001a24802a01e80800b86b88d8002001a8d800040831c00068080597500bb70806aba2cf4000615e190008a029b140020506a7c001e080098f0032008016627ad4006e3cabf800280800c410019f8801e0817aa30014f4801a08015c10018f88088080169300b0e881ca1199d40214963ccc015c10515c0114dd9b44005c0afa14005e0800edb05da38832a08006d31dfdfc8038,
  0x34b78003008001eb28f2a8802c080003515f5b08006905894054a0800c9d0016508038080058f0611208012080c43700013c80286eef14001a08c8180036369a7c0004082f647000354800c0874fab00005480420800527067cc88378080055d04093880ba096549700000c800e0800ef9001a4880060800a75018d8480220800565003c18801a08374090000ac802808046d5001b3c80440803847019ccc803c0819b8f00050c800a0800d2d00774080800806e75003d40801c080649300073880680800851001ac880ba11831c02260800dab5e2a08802c090f9df000020807808792a9000170812a32292c00de047be0010407e7b803b40cfdf00004080be7900334880140801b59006380807c08004cf0065e8808c08028bd0124f0800408000590800061043639000608000c108002ab017755000e0847c0002e0802b27094f44802408028490010448008080241900155c801c08007c300288c8086080350900659882b813c748046c08017230015008014,
  0x197fd4003a0815faf0008d0805c022b08003c4d5780003cd0f0d8003a0800565008ab48024080f72d00621c800cc290ac001408070c700024480162470e00024082952b0002b88006088a6430000848086080378d000b80802a02fa4401cc083fb090000b481bc08a72cf000054854e080016f022580810e0813711002dec801008cc64000e060418002408035650035608018037df000ac080195b02e78880060802773066594800e3a41d0002e0801273038e14800e71cd6800040813af3000150801808004ff024a80801e0962f400020800f290bf14080ba0802ec3016b5c802a10d16801fe080011900db0480a008004cf01b23480260823737000cd080360800dd503725c801c01d304001208088930009d8809608104b300128480c00816c4f00018c803e08002f9005c00802442051800460803e2f00b5a480360d65c000140830e510000588004080005302b6508056586f3c01de,
  0x8000952bb81c801e080000d0800013766ec10096088f38300012c80020800065a9be30802e2d720c00ba080296500b4c0800e0810f37000164805203fc00006c42a098005a081a9510005f48098428d94011208f5c8100006080e07dd6a0021c080258d0178d883de0803119002aa480828e6008003e59752c000c0805d650115dc800608001512bec988024069580003a0840d5f00020480060cc300003e082207b00017c800a080127d2b9530803c080025f116c28806c028c20003608003fd021ccc80260800ae73950a8802a0800a7f00254c800a08006070504008024083051500013880180801499007578806608066890011c48092080092501ad38803a083a3b7000354806808505150000ac872421071400480855b550002f4803c093658500000c80020c1300004008bc80004a0870e19000184801e0914f000122ecd2c00401b34a400da141c38001208031d50060a4802808004431d379c80e0,
  0x526aa000080802b6f004190801008001fd009990802a4c41cc001408286d3000e9c815c04bfa4005e080004f0800655042f0100422df45c00aa096f58021605bccc02ce7ec66000c029b920002a9700140074471814000a0801c2b0020d0801e080f87b003534804874709c00920800509066460810608024a10211748096088cdb5000078800c0800035076dd080380803cc700d2e0800c0800edb4619c8800c08009f74db0d0808212a1f4001a080dca90017a880160801733001a7c804a08012410033f8800443e570000608027a7005ea4801a080011b078d70807c080181302a9a88096080118108f16c8524174d6401fe080006502870880a20bea99b00000480161506780024080944b00069080120800925018ec4800c0803d1b001a04800e383408001c08000475e89c080561db96c019e1fb3e800700800b1b030fa8801a05f26c003c03b704000a08005cb015798801e,
  0x80aca900705080b4080dd69000df88074026560003c08000df0800409060989000a080006708001cd26d72d0096080177b005b08809c0800b9b3acf50800e080892300352c80a00989f4700000c800608000e308001251f7599005c0623300060080094376c8508064080010d8457a8801e080f13d0007d4800608015f7034500803808004bd034d5080ac0806b570017b8801a080274d01fbd48052080a4ff0001e0801e0800d8717bb3c801e08136f1001ab88050080b657001478803a090b241000054803c08004073d1eec800208d478003c080022306ad6080ac080026927b0b88026276ba4003408000f1080015104e3b5018e096553b00002880e80800509003498818e08000fb00e68c80a008009f700c86481d0049574037e0451300010138c300036080011b014cc4801408009ef0024ec804c10e05400180803581005cf480660800241af2fa8801e080c487002e2c8002081a5a50001e8807808005651410e8800c0891eb900002080540801ae3000c6880100801d23001ae8800e080390103f16c802e,
  0x81e42500020880120800dab122764801e0cecc8000c395f80003453050800600800851009d388014097bb2b000010801608040bd00236480720800c8907aca0806c0247f8000804251800ae080188f03ca6c808808009890583a4802a2c2a58000c0582600104080555b0315c8813c0840ec10001e082fc0800d6908295883f005658801b608006d91381fc80220800071041b0880380803c5b00cff880460800fa300756c800e0805c0500f1c080280800dc70042f080300867f0004e07e6e4000e080881b00375880040858e5f000090800c029b08002a0804c4b02345480081dda6c003c08011050119a480460806fe3000690801808002a500882080060800649270d44801208001cd1cdcd0805a01ed8c0006610230001a086f74004e196c60000a080043f008d9c80a22907480002080154902b544803c080285d000634834e0803ad500059082202f619001f406ddd8004c,
  0x9600c004808a440d0000b481800802fc300696c810203652801160801a1718ca04800c0d493c004838749c0132080047f015310800c08005cb0060c880a008093dd00baa8805c0804b77002360824a02a684002c05c00c00461f162800320ce334f00000480d2ab42a0008866ae9001382112600026021674002a0801021078400802e100001f79710cc018427c4400b406f6b4000230cf6800240805deb004240801232cc5c000c0dd554001e08043cf0249288018044ca80018078cb800cc3c43900006027cd40016080021d080029304e22900180563e8001e4510a4002c0800cf7006f7483ca17f6400344023ab802680800295105798800208000ef05ccd4803c1bfe3c002a7287e800180801e011012188034049200001208001370621cc800c33c354001e0805ba300214880b408067cd0090608014,
  0x7200d000220820cbd0003e480244a12c4000c080631d00f4ec800207079800245fcea0000409baa81000018803808003fd004d988106b62a4c003c08000890286a4c05408003f108fe1483ce080c04700296082f209c0e9700000c8020d4a1cc004002784c0084083e1490000b4806c080008308001390613bd0032087414100005880060d1dc400100801b9d12285c8030560a24000e0803277000e5080120804633009ac480280803a790003fc80080833dd50001c48268ca707c00c80801b5500559c804c08016bd0cb91c801208002410075f080500c6130009c0804fbb025d088072a987dc0082974bb0001408157e50000b8800a6613ec005a08009d9003cc0802a913fd4003608013f3161580802c080035b014738800cdb8ad0000c0800e3b002b8880fa0391a4024e08000ef08002a1029d2901a208072c7014dfc80980b2ff400160c4c6800b008001b708001cf0363f900040800b6f00ace08072,
  0x510ba4002a08002dd01e20080888cb1d000d2080010f08003df00d855003c080fa5b0003fc804e10ced801ce0389640048414c0c000208009d900876880066ab274001898a68c00040803be30089c4803808058bd026e24803019f73c0058080321d0075e480088d71b4002e0e416802b208051110004d480da08002d7c5bdc08048d140d0002808000e92a066081a47ff5d8006808001c90573f880167f81a400080801ef70440a48024080010700ef6c808a08032f30109d0800cb6f5180022238cd4005608068710215688060080044f2640f880be08000a721ca1482d205c7c8001605196c00860803f9100683080ac080051b0c25388030a18668000c2da14000a432ec28006408099410026d0823008034af00133080722ff1f4004c2f50a40014080abfb00d01c81de080410b00a6b0803e025dcc00ea080336b0068e081084de9300060,
  0x80061f0040d480800808759015874801c0801d5d06eea4802c05e79c00422c8ab0002a3743440004080037308007d30049ed0026080af8b0006888088080683900e898802a080136d01e12c802c080571f000b0c803001c99c007e080253d00c290801616c52400c00800a4900723c815e08000fb01ee18817a0987a4700001482e80802a9d000f5c8244081662b0008c480c2055448000408015bb01e0908024057d0800060802b31002a8480da20dd5800280a2c18004e080061701514480445b8dfc007e2829380010080082744d888805a0804bb3001a0480cc549bf4000e03821000180800377d20da0800a0800a610548f480201b3af40018084898f00022c802a6deea80078081e30d000a28800a99dfa4004a0800581005750807c0d13e8004808002871330f8817a08005a70d8e4c84880800da31b43cc800622e8a8001c3dbf60006c08008c3059088802608019b10034c48054,
  0x80159b1af598800618f3240068080847700e5e48012080074b0fdf4880223a0b6c001a564280000a72117c006608001a508002ab00b8e102240800427005b18810208045af0025b4800c0800bf526168c80220801b310020e880da0800971001a8c81aa081c919000110800c05d2c8005e08001eb00b6dc801404511c001eb081d80040266838000608011051dc31c80444aa23c002a0800edb087bf080180800277025d6080e20c3dec0036080416b0051f082660e3eb400a2047e600028205110005408016eb059328800c08005ab01761080120ea534003608028750876c0801208009ef00f3fc8014080504700058c808e080111503d2788012834fb4007208023e305ddb081580801bbf0630a080c008345190000a082a008001a306b2a0801002d84000744c2f5800043130b0006603852c007208214ed000c60801205408400ce11a460035e08087a1000f3c80c0,
  0x30ac1c0028080abc5000204801e0800943009798805402d720029608007e103b1048042080025f5c7fb080700ccd5001c2d0f13400b0bc380c00241e1a8400420464600004059118001a43d384006408008db0092f481047647740028082a3850003fc804e0800e3b017538805c0800d8d0322308070080f79d000270807e65e2840212032590004008034c9000db0812e08228c500145c8012080346900da90802a4912dc001e080243d001760801c5a9468004408006fd09d760805e04ebf40128080025102f56c821601a54801780809b95008d188030126eb800de9b006400080581a4008297ab98001a0801e4d138dfc80049414b4003218f938001e08001e7023444802e6b0eb00026080134523ce64803a03e2b000620808ed300167c81ba080109d4ae818830229d4ac0054082a025000254800a080003d0a80d88030,
  0x802b3f09831480580800d4f00564c800c1b8ba4001201efd800780800d031b04f8811c6c560001c20800139080068300e03d002e12d6e0000e158834001608002a115bda8803008005cf00b4a8803e107f24007e0802b31075800803a080061f16c134802016905400460459c0042e01b01c00042ba844001a0800b930133a88066206b84002e080067923c70080d208000b3c047f480660805639013a1080800804789013db0802a0804d2902a314803003d4840034086843b0001a480260800821003088800a51e52c0024080001335322c808008003d105633c80e403b9fc020a081250900017080c4080021d058e488006099371700000c803208018fd0083c8806c08052270003a0804c0804e3d009a08801e05145c0048080063d034c7480120805d4700bf8880f2080072709b0b480120800257168a308106080214f056f7c837401d47c00be083d687000060804e080059f0b74748014081737d0002a48024,
  0x949e73000024802a080018d099de080780badb001a608016f900679480420962fd9000020804848e450010805f300003004e9a00012bf4154001802888c00280800377158784802c0800017dcb91c80100801f0d006ad4806c3cd86c00920802011003568802e08000e5080db48018069a5c004208007eb003b58808a0800ec30066b4806c0803b2d0181148090080289706795c81ee08033a300067082a0059e70000a08425e10004ec80b46975e4000c08004630638ac80020800bf5173cc880400f08880090966dc800c61047e4002c0912d4500001c8022084ec1f000030807aa5490c012650ced0013e03d894009c0460540046080003b062310800c115b48008a0a2d73100000c803e2581b800e408002692b4000835e29ca84000cc8217c000c0806db7005db480320800ed5008150801017caf000a20800277080095500602500c8088b22900007c81d4,
  0x80097100223c802e3eec8000269bf96c00583ef634002c03397c0022bf971800749c050000d03b90a002041f64580084ddfc700648080146f051fc08048080ceb70002d0803008016690090f080a40807a93000c3880280c2e38003801e538002a0442b400162613780038083328d0003388036047f840012080015d175b88800408053230006c08050af23e0001208331c3000184800c08001b700bec4801c08014e301c7f48032080f8350003f8803a595ca4006623b3f80026092226900001481200836cf500005c8106080033d01b990800808025130120a0804008001f30b11e0801e08007270103a4803e0301b8010c080a561001b9080f00a1bb000800a99700022567c9c00304175dc00ce08016f70c743084480c95a00062372254009608110870002b08028027a20000808004b114fe1080780e09200076,
  0x167074024c02ea3c01cc080038b0aeb3481801a3a0c00080811a1d00076c80662ad580006401d32800200803d33008888806c0e12e0002801ad30002a08001b701a10c80063bb7d000840803c0100187880ec081b6a3001b508004080090503850880380800f67002f788042080035b00c1cc807805b08400c62705c800d22c281400de01cb0801300e79d800600800cfb032c88803c0886437000060801aa2720400540934b4004608069b301366881ee080072703582480b8036ec400140b821400a66edd98003e366e24001807e2cc00a6080003506798080c0171000011602cccc052c72aa340036264630002a0805b4902bb248002084e28f0000f88016466944001a080beb1002b48805aa3bf74002a309d3000060800239032e3c802408028df00227c8004080042d997f44807e080092f0301c8800e,
  0x5ca6cc00063e2aa0000e0800e3b004064802e19f8180038080416500e5d880d6080048100503480c8080198102729c807c64b174017c080031d9aaabc81445bd044000a086292d000030805c367418007e0801f6700904c802a08014590044388030751d6801360aaeec002a08010f10087d8800608328e10008f48018083bf530002dc80d21fcc9801dc046a30002408df28003a077e4401564a12b8003203bd7400821a3460010808050470016508038080c119000b60803c0a7e563000008809c080004304763081a808012cd067620803c08006bb0022c8806810242801320800745103964809401c83c00c60801b83015540808c0342880034081a131001bc080c608022ed01460480800800bf53f70c480b40cf4dc008e066f30007a0800df300920c802e391aa0002c022b880088267948000c080064790e160805010c0c0005a,
  0x379c000f42b5d3800060801445002c3480720fcbb8000e081e72d00055480160800449021c6080260800515c257d4805808001af15345c80781800007080004958da55000204537000100209d00006081c5bf00117c81040825fe50000bc803a03688801680801b3b00211883f20883e400520f6c300018ad730000d801a3d0003808000d3080015d01c521001808007c341c1b0807c2fef98010a88c004002e07c8a80002227cbc009c08023d5049e5c801608002511a4d2080d40a6457700000880f0080006708003d7101ea9006c0800607005780805840000034cd25080480808735007bc0800804b1d0002e0830f0d000a4481c21be850004a9d99ac001802152c00a006177c019808001a500fb0484080ab079300000c8008093a761000014800cdd9e64000a0800ddb01a67080140801c2700152880100426d8001a0826b99000074803639a7f800b821d8180006,
  0x80240b06fcc48042080214103ac70806617134400c00804bbf002eac803401e7d4004a0800f6b001088805233a2840030b3502c00980816cbb0000dc801e0897efd000028802a08035dd000544800a08ee3000269b85ac0022080014b00daa0800808009f50bf05080101557f0003c090ac7b000048807899223800c254d7d402560802519116fe8815c0419a0001e152d24000e198fc8001208c91af0000148018066af400360802b7b0047388046d8df5c00380800af3119a8c801c0c16a40056091408002208000713326dc80740801ff3003b5c800a244068009c080b4430001508578638480001c08001e70728e8803008002931aecf8807a081962d001a7480600800e2f02014c804c08005e7042f6c80121b71e8003c080238f03c600801e0800c31005ea480ec08002bd072e4480b40800ef917c224812c02296400482d611c0046a931700068,
  0x786600008080115f01ccf0801608262a90000e4802458fac4002008d341500001480ee080042d089b8080020804d650002e482d4080139f3225fc805063abf4008202f610007808002f9145440814601df9c00640809d010070bc834860d95c00180800713498c9c802c081cfd30000c480462895180056097423f00002c801e0813b29002fe08028bd7830003808018df004e20808e0801df50182c4801406c2d400104dde6400248f531400060800cf10a98a8802008008ad0040b8800c0800b2d006350809a0809ce9002e44801a0803235001dc880d60787a401be020600021a02012400320386c8004203bb04002e539e3800922eb7c4005208011a5014340800205ac8c0054080f38f005464804c080595701e48c80600800685094aac801e08002690061808186b740bc0054080011b080016f04922501b8047aac00d0080008b08000e3133105000c08196390005048008,
  0x801159012f48800edb6b2400220817daf000318805c08001c1062020800a052ddc000e5bf3d0007e080051702d10480760649080036cc120c00300800d810142448044081ac1d0009bc8084085723f000064810e08001a304dad0826e08002578bfc8c806e080e1e50009688010080014b02b698801e2bacf400180801795105354806c0800f7f01089c8032023050000a08007610bcfac8026080050b02d0d0800a081a5c3000954800e08006df2c314083a8080009d023650805e080221b00078c802acd2ba000189f2c100042127aac000e08006a1080e90800a08000950428ac80389b7ed400b2080003d081408818808002ef00a4988208c94d58002c07e410006608054fd01d18c801c080060d20f93480061a6e200072080134916d82c80503b19940070520fbc011c07df7402d008008a501f24480402a3f54000c080023b28dd5480b64a4d600082366cfc001e,
  0x1b0bdc003817acc4002a08c2ea5000050805808052ff005b208038091766100001080588b7280002408c48a9000048800c08009ef886620803c08000c702a468804aac8f1c00580801e2b06573c80488aa1640128068bb4001c080bff300180c806e080c1cd0016708028080005906d6e0807a08007b50538f4828c08000e505f8ec82c60805e3900042880b258d43c01e208070ed0071e080240830cc5000058800a265224007e0800907001e188026083b09f0000ec80160522300038082f7130000a080f00c1fc0001666fda40014080017b1aba2480be187b900008080335f006d608052080112d02a81c801a08016a9009688803c082c8c90008508006080c7fd0001fc8004a511f400248361b400b4a8d80c001208064c7000318804208007db02a1ec80aa08001cf096890818a08001f301289482c608000fb014fb0837c1012680008080315d0005a8800c708a9000223a4754002a,
  0x80b58d000ec8804208084f1001bac804207e2800102093004023202d73801dc0800b9b0028a0800c0204f8008e76514400183ae45c008408018f5139b9c8066080472f0006d8811a080332b001e548396367a2800442fd640001e0847299000424800a08002f9101670800203ae2c001c0804ed70042cc80080801aab00129480160807bc700dae8804e08000476abf3c80140530b4000c40750400340800cf135598c807ad4f54001b6028b8c005a216c2000940a6ba800665032ec00080810d230009c48004193ca4000e01e218007208018c7022d5480240c7f3c010e15f350003408002c5006b58806808009852280388076080013906ede480840801e010091d4806008006fb0025bc82d8202384025e3d32980028073e18002408017b300f3c0805008000ad06676080540c02a80058080468d013e78803c080001f08003010b65b1001e,
  0x857fb8039e21b2f4003a0800745048c48801ed7d0e4003808b13dd000034805e080016100db30804801b300000808021730035f0805a1391bc00160800049080007f0591f100f008001c12258d0805a190f1400868079500040021f3002ea0813a99002e84802208035bf0052c8800e08036b9004334801e080008308000c751878100060801b4f0057dc806608013eb3236d88012080017b010cc48022080033d013d40802608010731df54c8028080ac7f0022ec81ce083eb69000288818208025d90059a4804c4994c4001a0800c0b0013d880121df4ec00163413b8009e0802a6d068c6c81600f0ce40026095c2000400800137080022310b5a100800809581000fa0803a08000df07d484800e01d8f000063ef2cc00246f30bc003a08002e355b498804468f740019c0802d4d0336d88012080060d12168c800808025bd022ce480245bc97c00281beba400080800f7f020fec806008615590000448072,
  0x3128c403ce080aced000338812adae884003808003551cb58c801004f104002c7e9f5c0006080493d023c00802e08101bd0003fc80020810b83000e208028080138101f530803e0ffdb4001c080151f1d855480266ced500028122a00004a0808ecf0031548004080e70d00195c807e5b3ff8004e024a8c000c08068990005ac804a0800959207b20801eb336240132081607f000380800695b60402260b3178008609222cd00002c81f833400401bc0827adf0000c48240080991f0007b4806479c8fc001e476970002a2c838c0012080028101093880140803d6f019030802a08070e5001c0c80400809749010d9480180e7a4400320824551000268802a53d61c01180802221019884801e0800047080043f08cd4900262d89fc00907cd71c00463e75d0003c0a83d80024080002f08000c109cc31001815318000260800923095d1c812c081c21700058c809a,
  0x8590c3000090802622fde40012a8a060006a0801951003a14800e080e7fb000d908034087c28f000078800249bfbc00ac080011982f6748026021460003a0804801000b7c801e024db0004e080358d00054c819e0807853003dc8828a1f91b40070080080f55e68480ba08001cd00e5b0801208610b1000084800208005cf002ff88028629d780014058070002a0802ce90039f480780803383000944811a1d5e28010008000434300f880ea0a6ae2d00000c8038023cbc00de0ec78800c40800c0b006ff0800c0821dbb000258801e0245f4003017b53c003208056750207e88006130acc0022040638008608005570cb60c801008e11c00020800455010798803611351c0006080062300488080220839e0f0004bc803204bce80006ab6ddc0030be9cc400183e9ce4005a08170530011d880a808021e9019bb8800a0804e05001554824c61d4cc0354,
  0x80017f04d658801a497864004c08009fd105864808c81ee0400d00c5fdc0170082011d0003ac804e285d8800420e1124002e4f2c48002629c2fc00400812c1d0001bc800c0800f0b0485dc806008f3f4003e1b284802fe082f86f00027c80420801d9f0746e8801a308c84001802cf6c014e079fc8014008685750001d882340800347026000805a14306c00129b372800280b6b9800501827e8008e045edc005604a4b0000408004c1183768804405e0600028020670001202d48c00060801d7d010b60802608099c70001c4800a04ef0001680801f9703beb080aa081aec10006ac8034a900a400720800977023f7080140811cff000128833608075eb0003d48306bf3b9001cc0c86e80078086f93d0000488018bc14c8000601e024000608000834cf860800e089c0c100005c801e080739f000718801c,
  0x929abc000c08002e70098bc805e4e603001fa02ba0c00360248f0002e587d840018d9cf44000e0428a8002e03545400e006781c012406d0ec011608003d10077a880460800373080042500fcfd015e08014b7006430825808009a9a2bc20802208079b100b3f4802a080422902fa7880b008034a500a4d8802208000ad08f514801e08000e508001c902d199003008001b1427488802a08002090ba3e4801a051e0000040803c1f00d2a8808c080025f163f60801cbb5b580062080028d00f8d4802a0a399000760811bd50014dc80120803c650058808032276a0400a0080ae0500162c8042081553f000318803c04a22000260934ac010e09cbd800a8298bc8035a08007373cc874805208000256b1570809808000d308000e30258e1008808001c114ac90800e0bbf59d000004806c080650b0035d4828c07c2e400060803fad002268807e03d2b4001e091440006018c180000c,
  0x800c31535bb08064081fb5f000ca8802c227e1000460805d550071dc80e608000ad08000f1015809000a2239bc00b408011470e190c8006279570008a0801139000e94800608015650d93b0801408c158004e2fbabc000608029d708824080c008010e7002e4080a0080052f01338080300800aab004da081920800557003c3c80e4c6a4f40164bcb8d4006a6a885800f0080651100eda8804e02ee240074080017f019ebc807e1217680016080020903fc84806e0cbd7000880809343000f6080480820bc7000690829418e598002008082d500a3b88034080003d4a27408044088bed7000038800c0633e000126bbc7c00120249c8000a080108708154c82a80800ad90d988c8238080025109993c80c2080028d4f6a8080e8b62350000e0804337009b0c800a18378000180816781000210800824bbc000220800a7b01319480440f5d040060064754001e092a88005a,
  0x8015490014e0805a08008e927f35c809409b67c0050053ee4020a58d6b0040208018fd1f89bc8048084c6ff00026c80580806b5701a574804a0b4bc8005819435801340800641110f2080de01c7b400640804d2700713480500e00ec003a080017f0e8bd8805402bda0000c58462800a40802c59000800802e02a9b40030088e06100009c801a01d810001004b2700012080008912e7b480a8123c0c003602211000c21849fc013201dca802b842966800ca8fe43401b63f08b8003e08042b500241c801c121fec000c0800aa94eb82c80c608003b3053ca080120d04dc007408011d707645480820800053055fb080c804ab400072085ddd900025c801608000615273d0800e081d94500133c807e08078d30060b8803a081fbb300045c811c0800829007514829a08016cf1110f880ae0800af30466c4803c044eac02c2084789d0001208098,
  0x8000ef08001eb01c7d1009e0802c9f09b3ec802e0800b2300ea488014094241b0000108046080135d004d7c809608012b3003d3880200b475800047d00d000625a84dc000a17524800140d1590001008001756fe7f0809c08001150800581028e790096020a84000e080321701505080780802e1f045080801608006f1087a8c803c08002570167c4805c080020b01de6c801078fc0c00f00440c4072c08010f3094a048132080c2d5005c58800c053970000c0837e250006788006178dc40032167f380036080006d026c24801e08012d1006da0800608002a51118cc8018074e6c00100800e6b0c64448062080004f07d600800c080042700d0e8802abb3e5c000a0814add000180802a0813ba90009e4803208050830013b88006080011901ce44804604047000200805fa10154d0803008024f7019370805e08004eb0041c4801a08000e9080020b025761001e0806647003f5c8012080010d14f840807008003130800871004ce1000e08256e70003dc8012,
  0x2d4cbc002408007ed5a63e480800fe0a4002e9e9820003e08035b70006f480d6080089b0a7a7880080800fbb00248886fc772a9000042b2558001a080d17d0004248054da2c8400100800fa7002f94802c080050b00895c804e0233d8003c0803ffd00d900801e09f61c0028080922f000e1c80505f4824001608237650000d880083dbec8001608002b31441ec8008126dac004808228b9000074803a080044f0033a8809608b3b270000548002064d380004080164f06f2a0806e14c84c00105d45240036080035500823880180800a7f009108801e35cfc4009c080b807002fc480860801b9d00ab8880120b741c00460b4ca800d40816add0010d080be03dadc00d401e58400ee514710001406dfb8001c3d347001203b0c10009808001f7080041901d7e1015c08373790004488162020ce400483478dc006c16417c0016,
  0xd3dd400348ab6ac006821ba0400368bee000328080006d080019111c3d1403c08055a9010ab880d4080358f047690804c1332180222085ec73000234802c04bcdc007208519ef0001288024080016f08001c101d5f100045ca2e8000c08137050005d0805608005cb0033f480345356a401ac08014b70065a48046080010f0750a881e8080959f002c98800a080056500bb148002080069d01d6508034080392f00b3e880620807dbf0001f4837808058f100a31c820e0808d2300c4c880302235d80008097f18003413ab200008726cd000040800a63822b58803204565c006a080013308f7f08030080226706cff0802408045e3045408809e0800a1f001dcc801e08025bd017e9083a8d678a000160813e40014083ad8d000424803a2f93b8000c08003a1004380804a3703e400060a00a0007008000170fd80080b412064800da2cb1cc007c080125337f20c80420626880012,
  0x803c5b0035908024293ae80004862ce000060807859000a44803c0804fff0068ac80145c9b7c00460801ab900b7788008081c98d000508801e08020330d32bc8048080094d00217480220319c800b6322864003c990aac004608000292d0d98800228da4c003c042fbc00300802e9305bff480781422740028810e34002605f2f0000c0268b8009a12e5ec006eb60ed801e60800175080028d01fc85002a48fbc806ea0795740046080ce99002a488006086301100002480140804d9b000614803c3a26ec001e17cba0007c085428001e8227bc000c0851e39000054801208003132e17f08006080035f01c2cc808630a5080016683b14006012375c001e08004c10195f080c80876fff0000a08040218460004273e4d40018080385f02075480181dd054001a04c94800ae04ae240118072054002c,
  0x80b65f00aae8800e080aa590003ec80400219cc0020496ea40028080147507edbc80420806d9900025880360800b9b001ca4833e080188f013be083fc9e94c801980a3aa8000607e85400d808001bb08001e704a5dd00304065ec00107afed40042080031d11d5e880362a2124003e0d237000047fcfc8001e04cc7400aa899fa80012075b24000a0802da10063c0808a1b7d1c000846edfc0046c885900024219c18009001a95800187b8028004207df1c002a694560003c0801e4f01dbc880683d3c28000a0803023000c54803c0832d13000414800829be4400580848c7300003c805a08b0b6f000078809e09c61ad00001c8072ac2cf800fc080a28b0018408178080265904f2908726187dc4008401a4cc00781c446c002440d0340038069a0c002849244400080800f47002b3c8042,
  0x28c4c40056431798001208010fd000ed480303cdb740034080026913014c85a00a2a20f00000c8092031a98005a0801349000d2480167ded58013e0e4abc001842b4fc00020800e9b02aba8802212549c00200802ccf045b14802808022f700128480300800679044db4804807ec0c01b808015d707808c805a173860004811a6b000840267f8002e024b94000e082830d0002b0801e086228100014c801ebff8b8002e3190d4000e0824ef9000ce0802e0801343066a44803c0803533012ad48002080486d0031e881b6080df9900062c82160800fef001c3080e208001b1036dbc8068080e525002d3481180800cb300ed848038035ad400ac08015bb08da4480060800a990029e8809c080457f04f6e0809632d66c001ac475c0002208005c90800653005c4d000e08092470002e0800a3fb2d4004803c5dc00360800d4f6f69f0803808000ad03782080de08006f7236efc8016,
  0x1a7848001c0800779002a9080420801525001074801a050428004e22cad4001c0801c2b0024cc802a15a8f0003220dc8c003c24ed74004e08004c108006d3003779000a03cce400d4080006b039ca4853e0800abd2319608038511df000280b4d200020241ca002aa0800509019b0c807e0800a311ed110806239708400640300cc001a8e4510000608028d9000ba4805408010b1003e9c80944879bc001415f0c400641bb2a4004e0800a6f56fdd8803e439d14002e290190003e080170f040aec806c2519d4007c47ccf402e206cfc003c003cb400188080091d012830806c0801d9f001478803a0cabe4000c02100c002632d10000ae087910500002c8010137b2c001a1190b000280ac50000f808006ad24b150805286b224000e080017b0112f080709f6ff00048035be00006,
  0x82ddf90006f880069d3e4c0036030cb000280800233210c6080aa01e3bc001c083104300008481a4068244001a0800607002c68803608013d509c75480245fc0d400f40800503007c2c81aa16aec80014c5ba00000605ab24002e0801223044598804a08005295c1f2c8006045178001ed011dc002a08030b902336880160803ad500228c801e16a40002582fc25003a8078000000eb3222c005e080035f013f08801810c758001a080a9bb005aac80429ac6c00024080049d050ac8806c08010394031608048080d62d0081b0805208001670e1324802ad22e980044cd70b000160804aef02219480143abe6c00ba080bf7b00101880a8539f480004080443b004b90803208003fd5b6d44800c080139d0ef11c80e411e2bc001e01f9d000460801ad5000b948002080327b009160800408000c501db3880140a16f0000408780e30000488020,
  0x45a24001623f9b800240800e350174c08188080037707ae9081ea02d03c000e02c8400036c45814004003897c007ea5ec5800c00800c312dcaf8804e03f1d4003e0754400016080024b080059f011ed5009c0802a0100d77c812608020b90b2650825a089701900002c81e0085384003a1855f8001e96d29c006066753c0048080260b0242ac802608022f7049eb08028080003d13da008068081abe5000f108016080166f064eb4803608001a32a991880140801733069a70804202edfc005e08026dd003b70801408001af0ec318807e080091d003784800a4aaa08008015980800340805227027690807e081656500308480620800eb122e5f080ac0802e1f03586880f243b2bc004c0a5cb4009c080495500dc74802c24306400ae08030fd008230813c08071d10050b8804a557f9c01b4080479900345c8168080769f0050f481580800527029abc80940800ce3002cc48086,
  0x1ba5b400246439440032507ee000281670100080019e7002500801ddb004fb081a604532c00060694e8000a22ed14004208013c30186c0803808037a301bad0803c081f38001208018a7008c5c80108b89b401860804b490090a880bc08139db000130809c35a7d800280800a8101537880208004080148080004f08001c903dae9009601bd740066023dc000260800709495d94805e71d31801b006967800d80800dab002f58806e209f5400d2080c3130095d880ac13d4f00056080bbb10043648006080b48b0064888006081c835001cac8030081c66900140c803408d13b300003c80860801ad503b138805a081288900214c804608083b9000ee883d408013f9171cb0801808137350004a080248583c8001008086b700a578806e0520940022080307d01bd68803806d26800720800fd10226fc801808006651c0d74805403101c00640b44d400f8,
  0x9164b400300831f87000224803c08abe030000d4819c08198bf0000b480d20800277005d4880120805b87006ec4802a0800083024900801801f7100038080008901bda08016080060d06a3a48012080219501a4f08012055404003e16b7f0000c3757d8005a26f75c00e40803dbb003dcc824c9522c4018008004a9076d24829ab8481001140250b8004c08001af4dcb508002034514003a0cf198002a28cb9c002a0800b110bcaf08008871be0004c11adf8004208019a30165cc80180814cf500023480540801085001b54801408004451b9974804e0801e1301e2a880040424e0001251582c003c080690d0194ac804e080009708004b10407b9008c0801115039df0812c08006bb005578804001ab680108d954c800aa0240ec000a419040001a08005150e9c2c801c0802737003e34802a1794000012080013908001f305b7dd001e08009a9001b60801e08021f504ffd4800c,
  0x98eeaf0000188002773ef40016080019900da88801a0801e01000dcc80b40333440040083680b00006c8050635d0400820800581018d38802a08001d337ed7480260806241003b48807e0883fc500001c801e058dc00004080055d04786880383c9698000428d1c000302eb12000aa0801d89003e6c801e087437b000190816202cf3c003a21ef88014a555f5400080826540066828478001c0811d830002d081ce08008db3162848078382bfc00025fd9a000300812413000d0080600386c001180800377186f90808669361403940800e1d0046d4803201d27800529da1fc000e12e668002e080008b080025905f0dd001e0808bd9009ba0800e0609c40108080079f035ce480ae08064f1000d288016390d2c00600800065080044f03663d000e01cc10002407532800300809b450059f8807e080357d002504803c08344470001c480184bfacc000c,
  0x5fde400024343e1800245fea7000f0080006b08000e5042211000e49fb1c019e080083f38f618803408001b7080043f01b4b1000802b28000481152500022780edc0024083333500069c80c20800f0b2ba9e080c40908253000018809c08150010001e083ea080253d013a0481fa0807507002fc88078797a38001001d23800aa0c806c0022080010d080018d00dd1100600802eb70243308054720a08001ea13d54004a081727500071880e20802e0d0217448006135af8000808113e30004188010454878006e080030102c13480101344b4003c4a0a8400260800b1119ccb880521b32c40006080be5b0073c8807a08012cd09b0bc801c765cb40002025e38001e0779a4000c08006d300f544800a0fbbb00008088dfaf00002080780801915000cb0805a080886700079c80600806571001c6481ae136920029008008f5040780824a033324014408004550036b480ae,
  0x82077d00009c804808dd43100003c802c2eb8bc007c085006300006c801a080a3b70070c080b24f713c005669ab10004c02ce68002404065004fa0800b3f01353480060a3bb0000c0909f8000a4cc5b400200b206c005e08016e10127f8802c0348d002f40804e19003ed88034080001f08004eb0bf401000c99d90800c04143480054290dc0000e042d0c006a09d950016e05d42c00261066880024648a60003c08003710077f8800ab5fee40036b308c8007e039fb400060809bb1005760803808000e50140f08046080220305625c808c0802eeb00535c80ac1ae50c00bc08162170009ec823a08003c70078c881de08002690110c480b00800859028eac829a08006a1002828804e08000ef00f4048096320810001605562c008608013eb00a568804c08015c5001fe080ae19482c001e182628007e2574840066,
  0x211914004a0800a9393467080600438700046080027705583c817491bf5400ea08001c908001f707a809003c08002810152d0808a01c77c02d8080034702344c802a087638001e7650140006263d5000040803f790023b8804e08051e30022ec80260800eb94edf00804209dda4004601a1f00146080055d12a3cc819e0816033002258806401b2a000a40ada1a500000880ac048e4000c60800cb548cef4805008004b100dfe4807e22cd08008840f128003c080319f0096f0805a0801cc900bf7c803e35faa0001608006f10fc714800801d714008e0805d050007c88012080790100159c801a075110004004bed0008a0595ec0054080383500084c80ea0805f950015608074080f1210022b8818054c7d800d60981b1f00000c8156082d9f7000060801e0810b6100024c81f4137b7c005845a20c003e01a2f0000608009f703901c80300807e430003948028,
  0x14f7e4004804986c00080805e730020448034317c7c001e080067f0cedf0801408422410001588016080353b00fa7481ee0800257008bc08004080051141b4e880326a00b4002806b394001e0800175066948808c043c9000d808000b302ba8081e06b17c001801db9c0013608089d1007f14800806c28c001c080296f03f42c802a0800eef21a9088014080023905ec90803008013df003910804808000a7022060807025a640009c0c89b8001e080055d08007bb00450d001e5acbd0035c1e96b8002e081d50f0002f4800e0800047065aa08070080010d0800373027601002a080007f08000e90516fd0002103298001c27a770007e0802803023694807416d314000a04a9580008080de61002668801c0800313757fb082247f67a80006080346d00109481ea08044ab00673880361bcaa400200816a1b000154801c254604003c080006b17bc14801408836c009a08017b3016ef080f6,
  0x83030d0000fc800e08006bb02b14880282930e800140802063090cb08006b0d5d40012080007f01d260800a0989ac002402ad44001e0811de5000d08819a0800fb301c90480a2200530002808205570003c080480913da90000308026086b5b100008c807208001eb00bc00802e083272300012c8008080101f013cdc8036080401b02fc0880760803b9b00ec048018b0937c008c97e394002831227c00080801b5500c7948034080185517e974801e0822c210012908008080555b017fe0800c2879c8000408000bf0e2140803808003b98e219080120809e81000d6c801e0c9c10006a31d48402c614cd1003580d5f60004403abc800940c1e3001040801f0d000d4880720807e7100293c8004080015d4319c4802c05ef04000c12ac84007c08001cdadebb4819a30506000049493f8005a080083f1d418c808a080092f13335080c205926400243f00ac0028,
  0x8cc400001431fbe800a61dfa6c000e069e5000a808000e305faa080524cbffc00261faef00012080f59900065c80520800bb9433a28806e0800277013f4c8064080b8550001a4802c20596c0024d399c4004e0bd45800520803a1500684c809e02b9880186033b5404440800853b8a0248348026714000a1239f00018080223101c2c0801e08007d3002d2480300762cc00060800f290016c88018564d6800060800305a21014802c3ec9a4002808009ad0050c48012036e7000660800d031456ec80b408056b100ad1c800c081362700081c801a0800047094570800a3c76d400020800409034bf8800c087368700002080100801583040ec08012037c1400480468fc008618320000540803857008d98803ca7692000600801d4103baa0805e08009a9003e64802408011e704b5c480420800223251b38804887b44809080430d8000a,
  0x1fae4002208009eb00667880143195b000480802c39001e4080760812689000b64803e2cfe8806de08084e3001a14802e624b40002a08000650670d4802a0800bfb017e98804208002b3018444802a08017cb1a4b408020026f00002a084545d0000c4801006e0dc002c08041ef03b38c801c080027707c2fc801e08063670138c0803276a7bc00460800edb0035d0806c0822487000528801e08002870061448036080c1010083d080ce0801aab1a345c805a0800b03039d0081ce08591890002a480123d3240005208007e1017eec805aadf7a8003e03f7ac0022022cf8005408003f1023b80800c048b280036028bfc0002083b2550000c8800a08034ff0347c48012023340003c02de28000e08019ed00192480ee08017bf00375081ce23f7cc063208007d3002690806608083330048bc8036803918008217b7dc003608001a500f0d8803c08023630084f0800608025d9006d8c8012,
  0x22b4c8027e08021e90562e4804608003c798ee90802099b5f00006080026bb2a3a4803c080351d00204480a067562400840823eeb000084810421e2fc002a08000b508001010204590030635cc80028834828000812fc28001802cb18012a0a2a3f900000c8024db33cc0020080128f2b7bf4800408003d1080048100a68d002440aed40036a0608000600800565551f408020379a80005a8b831c002a08198830019a8805a1fb2bc0006082713100020882800ace18017c0809355002440803a28df1c04a002b33c001008021e500656480380803f370008a4803a3f85c8006e08005650057d4802e08003fd02c5508048080002f0918c0800803f31000b408003fb05e46880042292c000ce0327dc0036026d58001208026cb01b4f480040800071080017f04f1ad00bc1ab534008e9a5168003cc8dd80024808025cf02d8f0805208007576468248008,
  0x80d6ed00486080780803bd1015a508194080160f009e3880c00800b9b0029188118de073801d608002830800301011ced0004603fcc0038080002f9b93bc808408010f10045f480c40a0f2c009013be1c01340804ccd00071c800a080032906b6e8804e0800419004d048032021698000c17e0d0009a3dc4f40038068d9400160cdce0001a192f3400f6080076d004b80825c080090503b478813a0800c2f001ea482d6041278001608019510a5bf4800206e1080028080046300d8d880a80823693000078802c081d01100068080240803c6b03c2a8804608020470251ac800862246c00848e984c000448c1d400ae0cd4d00038063140000a08000df080023b01611d00380800133057ea4804e08002930086e0804610000355a02c4803c3553d400240832c050003e48006169ab8008c26ed5000400e4bd0002c0800f074ac558800603aacc01000800aa900774c84aa,
  0x216cc0018179994002ac0bd90005a08004d51c7334801408022db00ac1c80480803299006a948012080003d08001b7540101014e0800557004a7c8258083777700009c806e080dfab001828807608509e9000354808c08017c9000cac802e090f52500001880a201fe3c001e080020b01e9d880e008007cd110d5880dc0802e85000d80829a080320908889c800808036cd0041bc8048057c74001e08332ef000730801e07f1fc00a862228c005e1b2748003205a0d4005808003f5010eb4800204b430031808012290536e080ee29ae04016808032ed04e9fc805a072a800038384a10007008001bb084210800209597400120816025000208801808051e3002db880583a0518002604eebc000a08008bd004998802a080263b00fd8c802a083869b000420801403ca480018080125303c2d880ba135dc400ea082277b0009808136020c04000c0807321001194806e080df330055a08040,
  0x800a9906ed3c819a1b842800ac0800841001b00809008002e70056a080e00c88a0002e08000c50f80dc801a080096b03253080e20805413008bec816a41012800581335a800260801bf704c8d4800aa1833800660806d5d000294804a08066d10045f8805e082ca5300051c80326d98f80430037758008404bc00008cd54c5800063a8f5c0052080010715925880483475680026ad98dc0076042e1000022a52c4000a0800b23060018808a9af55400de2e38a80120080ac3900022880323b8984007208001070800119069201001c0800abd00bdd88174084266100042080061ca064000e08018c70b0fa8807e080d7db000e14800c08000ef090574810603a068003e2cebd40046080645d005b50802cca7428000c080024b12dea0801202f344032a04de7800ae2bc1bc007008756fd0001bc809e08001eb24ed10807e09316c0010,
  0x8c09d300004c80e808009430117cc80bc4a97f400760800dfd0b4c30811c08008bd001bb8801808079010039e8805e03f41400b40475740092080015b00aa60820a0803b7b0093448124068a0c00985b6f640028089cb630000fc803008006857edc8c803e0837d1d0000b8806a080009708001cf2f1e1d00b4119bbc001808007130062c4801e09fe40004e024b34003808273e300014c803c0801e49000b4481c2183398009c08006f7056a80807c080032b0f1f08800c08035b70013b0808c080143b000c08802808006a12c5b78800c1b75300032080045d018e8c816e082499500119083cc05c3c800229c80940008080018d01f834808e08284db0005e880060202ec001203e9e8003e0a46b400c008002e71466ec80300801df5008bc4802208085e10064f8806c0800199517e0080b407daa800a8080028d006018800c0302100008269120000a08005150187a48096492d20002a,
  0x669440034080631d02271c80301cd7b4005608018072938b8827c0800a933bb220838a34c5c4013e0801c55003470802e080151705304c8018a334940036080db730008588042081851b000b4c801a080158f2898a0801c056ef8003e04bf1c003020fbe400ba1c8ef800de16f4a40034389124001208011ef000e1080360828f1f000e34802608005db043798800cae5180006c0800a6100e6088082020244023001be440094081f2b500012c807a08318b3000188808e080009d13a88c81200424bc013ebea37001bc080597b0023e881b6080005302becc8032080084165d4a8805208000710e2854802c3db16c0042c918580018083ab77000088801608005db04b2948012026808003e08004c100391c80180c3cac004e057640000c2571080040080448f051b8880382d5ae8005e081863d00276c815831c3fc0148080279b002cc4805c,
  0x3da4c0026080ab4d006d908028a281600096080b1bf0005f480380800d8501370c80c4b0931c0012046518008c080358d034340802e0800ab5197acc80420806b57000720801e32787c0012334b00001a0801e2b00ea64804608015cd0039c0801e080015d02ef5c804808005d100c6fc803030b7fc003e021638001e5871f40016091cb0007e02288400060800c9500f678803628661401140803215013e2481c805f24403a41742b4008208002ab21d368808008053e901736880847b9d70002a080092f00194c80100eb1f400300a3eed100000c801a0b0db80130672198006e02e564002e08102130049508008100000002a3d630c008202f89800260803d8500955480c608058550009108004080479900178880fe0805c77000fbc805e2eed50003c2f72280032080806500163c805801f55400320800281009a60802a,
  0x80d171002718805a0804ec10009b480200958f1d000014800a08063410003c0800213132c004ea1bc6000a8027c7001f60801a6900be8c842845385402c2055d70000235a4b40064560bec000602bba800020a3124006c080a93700685c80160802a6b000c308002289f94002e1517d000422cdf3c0026d6ac000048023710001e07da94004c08000ad02009480c801a39c00160800a21288720802a06dd34003008129e300015c802a08071e1006138801a168c44002208008230034e0800808010fd090910803057535001b00803055014750809c08256f9000808800a0801e4f0747e4802008000c101bbd4823a483370028808005fb028d80802804fb300060080133700c870805008018550b5210807e08000c501ca0c80a83fd0b4008e0ea6780050080510b037bb88004040a40005a06b48400b00805c2f00060480b8,
  0x168b380024c26690000a08019fd086b14801208016a900268880543bc430004e080e8eb003ffc800203e7d00024361d78005ec11d0c0008525634001805131c005a081a309000db8809c080035501c8e0805e080694f0002f480061de8180012c3eeec002a080038bc039608030c4f740004a19700c012c0800b290020548016080245f027d688054080048b06cd80800c075cd8004408030ef0087e0801e13282c00dc082e1ef00024c8824043f24001274e78000160800e5701cca4801e0803a13003d98801e08030b9001164801a06fe38002e0824fb5000684801a0800b2d0014c8800a1d336400200800dff5887b4802e725688003608003f501e23480ce08007b50077208078d19c900040b387d0002608000ad10b47c802a08006f146e1d0801c08443b900052880021e3ab400300805e2d0006f4803a08004a34b7ec0801401dc980028,
  0x8207d1000090801e08002b3018c3c801a1756a000100818c97000480809608002232adb9c803c06993c005a08155d7002268821829d7b80094035fd00066080048b89d1a480140346fc000cb9c63c001c08c8a3b00003c80260802753004b40805404b7b801d80800923011bf88158081cfbd0000e881ce0dbd1c008a08020a10069b88112052554001e0802287067848801e06c03c0012081e2410002588030081d8550006a8800e5dd2f4006608028c1038a80805a0808db500025c803c0c68bc50000048082a64d900014028df8003c0800239010cf08184080030104207880380f0c2800061557a4002208004bd0400c880140800115028ac0807e3d680400060805e9f0017988054080df850002b080940800af1008f2880020800a3903e0ec80100801d750384b4802008075a700038c846c0225e400240a0dac037408001cd0b72848006a912d000700805b79000390805c,
  0x2b23c00012051a140024b86bfc00121bed30000c080ff0d000318802c0800a6100d3c0801008001613e5320804e06111c002408010bb1d3b2c80788f6ff400328a4b3800040800b65003ea0801e0800b150217a480020804283010ca0806c01fef804a23372cc00381f9b14000a069180009c0800f0b005d48803012cd08005a08004b10ef3ac800c08007c9029bbc806608002a101e270801a62144c00280800de704632c801e0811d0d0002108020080013900bef080340ec5c800801b2c6802760e16040028080122b0f2544803203de28005e053c34001860e8ec001a707c78005a020cbc000403bbec002a0800d0100b838802a080042d013b0c80e60a45e25000008803c144f8001d8450c300170080bf5f0024d0824c19d9f800340809ebd000b7080120e0b8c00a4081ea1f000094801e0801087015b38801c,
  0x800df30fd6a4801209c88800a808de5800180800815018288800c3865e0000e08002d7006994803c080186706fab4800c080fb2d00215c8012080075504a2d080b408011c3087ff880521f863c00d2080025900aaa080265ea47400ba0800373005f6081260318a4006408251c30001bc86148148bc001eb86a38003608006a1011084800c08b74cd00001480640800fa149389c802a36c2b8001e8ccff4001204af88000edbf0bc0004412644001802a4740066080001708001bb21c0d900ba0803e1d01b59480300803e1100053480a237b63000440804d950021b88010336c18002c08040df000490809a0cb76c003006e60400320626380078198db8008208002a503e9f48008a4e81c009c080436900835c806008199a5000adc81de080001d48c840830208005e707189c82040802ecd002cb482880835b0d0000bc802a0800119080015104c8710082080b71d00b1548006,
  0xe3428001008f1ea70000488002083250100008c803c080185500148c80a008008ad008e4480f832318c042608409b700019080460800f0d083e14821e0818d0900042880dc0b6f1000740801777003f38800a08002510cb34c807256b6b001e2080103d021c1c80060801ead1025208018080160f032330801801abc0000a080c893005c64804887adac001208aafcb0000488036080010f0134f48026ce20c000580800e9b0670b0803289b45c004c6a143c0024053b7400e40c096c0014b5a79400160801f4b003b10801e324b64000e1d0d2800c40800209080062b00f0f100020ba7cc016e899e30029a0821a3f0004b481b42683ec000e1eaad802b608277c1000234801e0c4d700054080eb6300064880e605e19c000c08021c10031dc807c08003a1917004805497632c000c081dd6b000204809204bb6800a05121d800500819f7b0000c88016,
  0x80dc6f00701c8052080022d07446080245c6418000c08091d9000b4080da0c22ac02bc11df84004a080080502d700806a0800e5900df2c80ea0807807008238806c08001c9074b80808008078a100128083cc0800199036f388004d742a00056cc9e44001608001671a6ef88002082461d000d9c8024081d18f00017c8034093f06d00000c801a080005321cce08070080001308000a30fb041000c2ebd0800800806c73001b58805408040bd000380800a08000f1055ca480628c4658007855b7180076080065b05ee8480a4081a543000584808818504c001e03af98002a0800283036954816808001c9083e2c8372080118301e1b0829c02a0e80010081897d00013880d40802065089f30802a0804b1f000d3c804c2b35840020080006508c5dc8016080015d0289c880080800b5d001978801202143c001ea4c72800a60825b1300018c801a080263f004fd880460800329016a9480440c60a4001030e25c0026,
  0x3ff3c001808020ef00c354802a08002e70522608018080033d0345f08032080f82d004234801c77325c0038a6b934007c080041b00bae480620801ba714d278807608024f502124c8380080421f007f0c805808260ef000a2c812c0816ed900171c804408311c002a566308034006d278000602d0b400b6326f60000ca3476800b8080223100cd98806e08145f3002c1480480800e7508a584800a0800ab50018d88012038f4c00360806a93018138805608009a36193cc809a028cc8002a080b983000bc480080802b3d0435ec801208001511ccbe0801c2acd680098039968023e1767b402de0ae7c001ce1c29c401cc08012970398dc8062087eee3000178800c086883d000230807203fac4001c093494d00000c801a08000bf01e3e080280800c5b9a5930803c0800cf76826988074080098f01bb50804008003b9011250805a080576d000504802451384c0006080001142c4f8c032,
  0x8074dd001128807a08049e5036634807e724e58000c08001af320450838acede4400163f5bb0003629913c004e040ff80084080619102862080c622d9940014143efc00ac08013ed0025148006052f08005c0846d000120c93ec001c080a9a30012e480a4a046d4002e0800737114a50807e080bf8700018c805007342c0010080e3c900047480023aa99000fc56711802441dc190008602d4dc00343f80f400e61c4cb003ae08a785d00002c801208026650032508036080188f0022f48028274b3c0006080548f00b388800c080da0b000150804208b50c100002480c008002ef007ecc80861cbfa0001e08168110001fc8028081f5370000fc80600800355d99fa4800c488c7c00f69b6bb0001e01f3d4000e66de5802dc08002a501430080ae4419dc000402411400840802c0906d6a4802c0800a974dc144804c,
  0xe9bd4005c1615ac00040d6dc4008cc5896c007e7f9360002297977c01340f617c0598cddba400b0080006502c5c4801e0352780004080040915e760801801bbd0005c0801f85001b5880220800a97ba446480060801237000e8880140800223006f408028080006108001b118f5110096080346900e484802c0823d1f000a9c805416fb2c001895af14002e0f637800360815ce50001448024be191c000608007b5004008803608007730642cc80cc03d0bc00420804609001650800c080211310b1988002080013300ef6c804c5e263c001a1fb7a800a60806db7011cc4839608094670001b0803e080164f007814800409bee8500000c80e408007cf0052ec805c0a78c400c4088706b00012c80087dd2a402da90504000c2080020b18e1bc804c93750c00b0845ad40028081832f0009cc8074080035f02e61c801e0805afb0203f0800c084dffb00003880a0,
  0x801f910061e080ba0802cdb01b5ac837a080f403000f9880700800b6f039be880320840be900026c802a5223a0001008002ab045300806001f440005408002f9012f788024080061f04b9f0807e087c0690000b4800c08002650136d480200800abd05902c8022080933b0004688006080130d002d548024487b3c0032080008308001750b59010036067fc4003608050ef002438802e0376ec003cb9826c0044af4d7400d031a2a4002c07bfc40258086c4ed000214819802b2f4013c019e540018080013308001c904ac4d03bcb6f69c002e0800925002fe8803c315c0000180800151067ef0800204540c005e075ed0008c03aee80012080636d000a0c805803c4ec00e0a1af74000a0802fd100d17080120c4a4c002a14731800320800ed50d6ce48060087306300010480820800bdd002490800cbac07800b40802c41033d5081040801bef000ef880b41febc000a6,
  0x802ea3012e1c80180801223001b2480320712d0000408000b508004a3045e890042d9ab2c00c808098f900117480f408004a90377048090125bbc00020805d6d003c38803c15a690005808002f5044ee08006d86444002a0800059230a0080c60821d6700027c800c060a2c00440801f1b0b632c804c0800a1f10d96480360cf8700006b0928c0038564cbc003a0f16e00086080582d00031480e8080006108004cf0341c50176037b5800d619c6ec01e82034c4006408001b70108248098635b4c01fc080a723002db48062080079d001e5880d65e881c018803ee64001c1f05b40006080560b0188e8803c08004e10070b0800e080137b049334801e304ee8002a081f3030003dc800a8c96100090078db00018023ee0004408001cf0475188228087494700009881ec0813205003550804608003fd00ebbc804a034d900046080028300e7848018099924005a,
  0x5068c01b608046a90011308450029650019e076ab40010679e9c001e0b19780012a6038c00141cc4a4003a080006d070ff8803c650b800018083456d0003f0801801ae20001408000f1191738800408003fbab05d08078080183b249600803008098b10005a0801208036bb00114c808c0809947001bc4801006c5040036080032b004ae8801405a7f00028080012518a3e0803808064f7004130800a08017e9030384801208002dd004f6880300353b8003608091f90001bc801809792c00680800e570032bc80ba0f6ef8024603d93c000cc6b6fc00b20805093000a50800e080d74d00018480f608f5ff900002880340801bf7000900802a09a702900000c8012a4b008006208136c9001e8c8040081a5cd00063c80122ce3200038080010109901084da08006070a5dfc801e02774000520832b2500005480202acdac0022202428000608001e70137948024,
  0x8001a30bfc0c819c0801337044acc802608001af0e16e0801809dc70003a0318b4004808083690001d4803c080052f0315b4807408018d9000dac8036048a6002400804f630038e0805a93187c001255640800100800edb0017b880600800065080016f024799003c08009ef2f3190801e08001011c05fc800e0d5668000408ac8f10000908024080006b1be4a8800603690c005a080567100ba188012067f14007ebecdb800120800e59009c6c80ba0819259001d70817c08014bd10ce8881aa021f74029e08ef17100001881ac03ec50003008034ff0028f081e40200b800080805dc7003ff880108a565800740803457011c3080040800239007038802c3f87d00010080017b080022d0376510038080033d008800804e14531c001608001994418b8801208000e901ed748008019eec00be080398b00e808800ea8d2ec002e0805a2902a99080f00803023001770808c13aa38003a781e6c00a4,
  0x80fe090002b880980800b150915c880540800059080013302ccc14130087de001b808000f108002d7040c11026e025b8401ee08025ab00bcc8803601e1b4002e0810567001a1080080f232000300800f6b00320080160813019000264801e080357d022f98806603e154001e36bc70001413cdc80012408dcc00120800481017de0800a0256d40054148adc00c2809ae00036af8bd401981869ec000c08d13400122db608020808018b304bca8803608028bb0dd5748152080d04f000178802809a968019a02d37c00b40801aa70023cc80343c54fc0102080b7350008d080420800761bf148c80ae176130002608032a700490c8040080044501fdac8030080128f00a7c4809c619c74001808051490008dc80260841eb1000370801e080055d0766c4800c080059f0192dc801007e00c003208019b50054f8838408001b14948d08114057038004c3de69000e6,
  0x3d0b8001c080236b002a00800603368400ce080160f003958800c080010707c940806608002f503865480726d2ad00022080065501ea5c81be04ce1000fc4b6928005e192dd4006808006df00d1fc800608007b506c740805e0bca6c006e080b11d000248802ab1112400ae0cd1a803b40801efd13247080ba080501b0022fc804c50955c0042080f8e7001e008044444f680040080368b01a02880de08026c3011d9c800e59bca00016221d8400720818e8f000210800e08013270033448004080064100dbb480660802ff90542a082360800373005f3c80a80805077000a0480882188a4002c01edcc000a0816121001458800c9d39b00030179bb0000612057c002408003a1686c1c800e03710000300801b6506eb60806a01b90c00025f075800ac0806193000ab0803c0800a6102e0f8800cb12ee0009c080001342f88881881b64780100,
  0x80511100313c800a0802e5b0049c8802401af400020080023900d78083b29424d405d2080049d3176188006080377f002a7c801c08001f302145c8002081095d000590801005e470000808005932561008028081cc13000090800208009a3b542e480300800b7b0c48f480160800d131739a0801208016c3004b84802a03b08800180800841405738801808002930349c8803e08000c701b2748004c36e7c00ce31ecc8000aae7644003c47a93c00f21c4668006c05bae00004023c880008080095f00b4e8800a04b6e4000803c8d4001c0ab56b900000c80de0800c730c34b0806c0802593012a6881280800a99009aa880a67678d402840de5d4004c4a1bf40048072f6c01b6048c60030c081dae9000bb8804e3e0f7c002a6a16e80036100009d0170dc801a08147a100296880c608001b100b0fc801e05ea3000180801b4700980080b2081d0f900099c8032,
  0xdee10002627a5dc00460801c1300d6c8805c083b04b00004080060208b4000a0808d9b0001e0803e08006230a46d480100800bcf0618e4800e057ad8002e08b3ec002c0800c5b1fe4dc815a080028d65a000813208005fb1659848068145f940034430314000e287ac8003c08011592aa1b0807e031a24005801dcac003850866c00100808491002cc4802a08000c508003b9020ac10074080254b0019b8800a583d7c00c84322d400100852d8300009c85c4210da4006608001eb058440804408030fb01d7b88004080d4330004508008085760001e759314000c044dec00c608003f1039140801e0826ee100032c80fa05409000200807a93015fd080b4125a880004075ae00032181a5400040806d9300b7248060081bdc10000fc801e09b508004a035adc003c08006fd080071f00358d001e0c9e3000ac0bf8f800e49ad130007a,
  0x80013d3dd72881aa50269c000608004490062488016aecbc400080806f11005924805e0807115000480801226c5740048080019908002c5022e6d00181c8dbc003c0802467007704800e0801073004fb8800a08076db00e82c8006080087136478880ae082869d000414806604f140001e023004001a428a10006c0502e8000408efb0007e0800e1d01f8fc805a08089ef0002408050080743900986081f608004a90894cc80e0873a9c024008002873a9184810c9f966c00b6101d5001fe0800f950d163c800428899c005a08004e10747a881080d42f800b0027c08001c0800db70053108014d10e88006c0800f25001810803601d96c00760c1968000c08019b51868a080080b92f0000a0d59fc003208001cf00c4a8800c0801b0500bb0080d08f91600048ce9430004402ec28012a08007c30053ac80200cd253b000004835e9eadf80294,
  0x5200803a4093468f0000108034080153700ff48805606bddc005213f8d800b4107b50049e2bb93c000e10000b5170f38801608156bf0002948044080161b05f58480160847389000258801808009e3474c48800e080106911dae4802208cef800620800133030d5480b4039bd4001e95b6400016088d9fd0000fc806608008c39f6dc88068080006519ac4880a00eeed801580803c53028568820a0c56a4003a08007ed036a8080024875dc0010182d240302080009d613118812c0faa0001909db660007a08003fd02095c801601a1c00054032778005a099df170000248002080016f08822080540801459033cc880300265d8000a087aa8900002480060806a91015bb8800c080010d010860800e08003f54b56d480400816d590008c4802a0803e2f0577b0801e080d59100666c805023aa3c00b809138c00260800ae70baa2882b21ecb1400fc0828640432,
  0x98fcf4016259f7f0002003aa3000240804e3701cc78801e082a2690000648078caaa44001208005db00e2d8807208246050004cc803c1eed64000637d1700016080005303d5cc80260235580018261d880010213af8007e0810b9b00381c8096080004f08000ad03cd8100785503b000060800337009a748008031f840024080002f09ba1c804e087a65d0000d084ae08000896c3fcc800e0c5618003c2cc4e00030055940000a1624bc006008027730029dc806808014d5083a8c80c4080330705285481d00a258401d20830871000210801e0983dc900000c801805ba640026080279d000de88012af0ccc002a0800cbb011c60803008000e30234408006c3ba14003c080f66700037c80580801645000b3480243dec0c002a5c1b10008008039b30005308042182dac003622a6800078095b87b00001080421696fc01027065280058,
  0x805bf1009e48800c59e42000122b082c013804a7ec00127f82f8002808004cf406de880bc0800805025360804608020b100117c802a08e80000020c98019000004803c08230a70001ac809c01c38402e0127c1400060800029069780802008a4e4f000040801c085abb7000078807808000c701fba8802c080007f08002b309c1c1014808005510086d0815202d76c010e08038d5024950810208024df0006dc82ac0b00bc003cbd14a40010080154305c1e480060840463000210801243c5cc00742ff80c00220800bdd001da081560806e29003b04809c080244300558c80120860f61000198803208013ed00460c802808002ddc4431c80020800a7b10892080160802fdb00243c8030080014b030264800e28d8d8043c05b140004208050450342548026428f90002e10806c002a08000fb08002e3012fc100180803c970013508086498ea4006603a958002202eb0c002675dce8015a,
  0x8023510094e08032080c07f00043c8054080f2770066dc80c608008cb11ba9880040a7700012203004c001c0855e4300006c803c0330fc0026080030500ba40803a6a9a7c005061453c002e08026b3006cf08072080091d0cd9a4809808058c10017848606a54c700028089a6000e627c4fc015c0800e5d02501c8034080006b08006fd041d9d00120801835001d1080624a4f2c000618080000221bea24001e39a680002a2f3a3c003003af44004a087c5cd000038805a0879dd5000094804e01d308000a080da7b00012c803c080002f0666fc80680a18f400cc087664001002291400120800a930080d080087a0120007608001333becec80cc27dc5c02b21732f80024092fdc3000030806008007cf034fb0803c0802ecd00184882122e0184013651e5380198080be9f0002b88012080132d187be4803c1c9c740014086a6c30001cc801e,
  0x801c99026c7c801e0808dc5000c1880180801349002358807408048190013f08004080010f07b198802608c670700006480e82c77bc025e0800059047490802c1037780082080d2e30054b4803ec76cd80024080368b014c3080c00813c9100017080660a67440082080e70d00060080320379e4026210000611fd6e8801a082008d000244805ecea3480104080120d000ee080ee0839ba1000594800c01a88c00900801fbb02418c802a46a3e801520800a210022b4804207379000dc0804cf1000a68807e34dd0c001e08001c90175208048083a8eb000150806e1b7774001c0800dc9004e84800208037c9003058805a063bbc0012080296900e060816c0848e570004688018249dc800ce0800359005cd4842a0804c57006798802c080023919cc70802408003fb0067e88030506768006a0800293012edc82040800071039fe4804a0800199014048801c080c34700024080de08005a7103a64804a08002570a50d08028,
  0x7719a00010292bc00086127c6400461550e800ec080098f0017f0800a0801537004d04801811ffac00420801933006ca880680837dbd0000b8815c0a7300008e0800517da319c81aa08014cb00d410800608001190ae48c801e0801499003be8802c08006071c6cd081ba01ac34019809dadc002a94a688000e0801ebb08cd648060080059f051dc4800c06c9f4002a2790d0007c080025100fb288114120c3000140899f8004c082643d0004b08008080300d005a40800608055a9000e1481140800d3f01309c8048080147500287c8078377d44002a0808281005be8801e081dff50000ec801e0809a750001c080286a011000380807fed000280801c08000df01f4e88068080062f01b24882400804b13009578829e02256c00ea080124700646880260800a750063c480120801da711ecb88006025394000a8eeca8001a07907c019208005950dcc00801608174370001d48018,
  0x80153d03797483560a1770f00000882580800dc70017d8804208010f30cb494803a0802965004f20806e08034ff00103c8022082d01f0001808002a0ca0c004e08df200070080002b080017b9378010054083028002408a9e47000090806c31fff8004e09f8940030080017f00ae84800208097c3004df88028080735b019758802603e93c00220bcad8000c037440002408039e5003c7880140804fd900f2308012374a9400961c828000480848743000050800a0800151541d34802a087d4f50000a8807e08000e90849fc809c0800821005634801208006d30030f0805a0801a6b0b418c800c0800b23068274801e0801bf7049b7880540c7f80003c4ce4080078080109140d958803e08001a37536a483c009289c010e080003508001bb6f4a01007609ae06300000c803c39f4bc003247a11800340806989011a308048084840002a2800a400425d8658007208e23c00fe0249080054,
  0x1e3fc002602905000060e00bc006c02a1c400a8402acc01da027148008208002dd02784c8054032784000c0800083024c8480080802ea3000d24800a05fb2000380800de50014b08010081f64f0002d080440d09880016b018dc00480801b4702bd4c81408b9acc01380800ef910213c826808018f5000b7c8048083f5cb000624800c0800fa100ed3c801e37f998002c070390006408009a3001728800c08103370000f0802a02b62c00060802e3f02b350814608a47e900001c82e208000d3286d00810008030e5001500803e04c8ec00220804b2500c540800e5a64ac006a0802029033e1080061cc5b4003008006c5002fdc809608000530c0a68802008004c732093880c6631a240022082a71b00010880440800059080007102a26100040800d2d001308803c0800bcf01c1a08018bc763000600a9f50004a180b4401e6080c133006050801c1406e80012,
  0x535b400ae080139f000ef0835817a300004e25efb4000623c3e8002a41724c003008d41590000848060bddf14001e0383e80024180000d080009718bfa10410135c4000160f05340008080109d0013c480780802bfd0583548076080032b171ca8800e080095f003bcc803408003ad00453c800e08003b905d3388064080001f0800509099241005c7131f80046080004f28b66c80080833a2d0000a4806037402c0040087d809000084804808027550005dc802c092f3c002808068c500f1bc801a0800577016940803a65dd7400ec080127301aabc802e080001308007510e29c901340f24b000b808ac9b70000c0801e080582b002d8480f808010930392ec801c080079f00449480501de954000a42aed8000c08032c9052530800808000e5028900809a0803f3d054da481520804fbb00057884d209cb76900000c803608002a1019e1880d809a548001408001eb08006fb009d41001e087cfdb000134805808029bf01c11c806c,
  0xb31de8008401ae90005808003473eaa8080f80805aa1005350800c08002810597b8801c0801273002f4080560800757099194802e25df2802520ab4d5b00000c819414a29c01ba2a2cb801980c4d2800920b9335b000004806a02a5d000780800c6d203fa0804408003550059c8802208018b91503b4808c0722ec008a0824acf000208803c080055103539080520a98fc011408005cb00aa4c8072080151101d040808c081ab550009f880a8354058001808211250008a880300803b450015c8804666f714002a0801d531458d88006494814003e0800301006ce0801208004ff004394830c0834f1b0002448012a4c2000016020ea4002008015910077bc80340bd444006eb374d0002e0802f05068d6c80480e7e040080083c3b500067c80a805b58c01141e92e400100805ddd01755c804e08207bb001350800208001f37f6a5c800a083ada5000168805008010510010b88036,
  0xa3c200003608014451e86ac800e0bd068000a030f9c0006878028002c957d0000ca7f0b3c035c08002c50c51c4804610e6780128080132d000e3880c625739c0078c49964000a0c382800060812947000e34805408010f10b7414802c0801a0502099c807e0803d1b01394080700800283017ca080020805d5b000e6c803a080048b08007130056b9006c08007eb003db0806809093e1000040802e2c3ab400c80801feb0025848004080001d1053b480480800a570e7b64809008001cfdbe31c80a40800e9500218c80dc6ade44001e081f3bb0013e08302080a26b00034c8354557ffc001e080a81d008d088010080016708005ad00e539003632679c00ae0801af3013530801405634800040805a1300036080d20812dcd0006fc800608001b70134d0805604b10c009c1384f4001c01a72400720800d13188250800802dfa0001e0709f4006c0800f470b687c801008024d90380ac801a,
  0x801b0503f818807c068b800024056478009008018df00ec5882ae08016130dc744831e080222102e5808024080089b007748804c7d96a0002a08001190140f48012080022d10dad880022a3b8c000a080276b024c3080f0080047f014430806286770c00c00801ec5146594804e0807a5f019eb081180efa600002086f07900003480061e9ef0000c5eb66800760801327004c44800c080001d0921e4801802d15c00248a3144015c08006533528cc80420800ffd08d240803008003710061e0805008000a70f4040817203e214027e0f316000341d935800ba0853d890000548074056c6c00241c34b400460809a13000f78804402f840001e0867d4007e082569f00014880040815ea7000600808c09faa800a20830811000064801e23624802ca0816501000df48082080040f9a25108012080017f035d0c807e0804fa5002c70803e080375d00b7ac802a08062270003e08070,
  0x8000ad20d690803c076728005008000e320a9b880282eafb800202a1be8006c047db000045263c80032081e31d001534800a08004c100da1080301a3610003c1adb58000208043bd0059a4805e0800ec303c948800c0800eb71629c0802c0365f800a0080121f21fc48806256c0bc004e6be01800182f3c780010080206500bec88036039174002408000e53bc7fc802a08000490a5e70803008043e100375081565eb05401be02e2b8003408000676e28008050080059f0c1ca084aa0f8b3c00b20800293056268803809d2e800b45f14d000160800c731452e4800c2dd794004208f19bd000018803c080320901e210800208f3035000064801c5e1fc4013a082494300016080a202ac1c001c5b7154003c0801933007c2c807e774e100054330eb80038c80e1800660bcad4004605d48000c00800013080001718c0014044,
  0x5a034800320362a400120305f0014e5b956c001a080011b02398080540801a4d000958801e10819400160801877007c50806201d31400060b09e0008208610eb0001d48002080ab7300098880189b48c8006c080db1d003a1080160801393000b948096084c16b0001f880500c13780342094a44004c080010f1fc284803c067614001e1c714800380800e3b0343288028022a880126a6214403d20fe838000808007611767b8800a0800a99014f64804412aab4002a0802f810107988022080172701f434800e08007c9002438802a081a3530003ac800aa48170001202c304004a08459b9000058800a0a50d5100000c80bc0800fd301d984806608011810013c082084a8ef00056932e6c025808006df0407ec80060825baf00015880880800097038ec880868fe67c009a083608f000738841c08003a907864080160806e450022bc80060800bcf91bf48800c,
  0x80658f01252c811210606802e255689c00f034560c005c01b4b4009c080d6430006dc801e248a68000432e0800006027a5c002c0803bb702701c801215510800280facf80050036b78017226988c01381abd34002008131530010c480122d7f90003c03354801840801cb7110c1080b601c834000608013372a69288006b8989400640801f910b472c80ae23f83802d62b20e401d00c377c005e08032f303f5a08020080e1c100256080060802fcf005d34800c9090a4005a04cd48001e080074501e2a4800a43ea0800620806f9d00ad5c80125b6af00022065a240008080017500e90c806c08000c103ffdc800a7bb910012c0823561000558800c0800469376c2080b608006790032a481360800527a08648833c08008513167d0800808088030002c0827a17544c004e0800ab5903d5080c6396dec0066,
  0x24b7c003c0800959593424804e17f808006c0804bcb0062708050080202d0009b0800a080103f004e0c80683e9df400540800eb10f069480160289380068082dc730006388022508e24004208bc8002cc0803eef03243880344d59800038033d3000900c2e30006ab18de4002c03ae64008e080768b0011b8801404c280002208003d7015ce4810e0800df321a8608020dbe020000408001eb062f28802c08000ad080010d03f8810534080011b080017f0aea89400a0800773029e14802c249d9c00220801421036cd8801e080739f01983cc032080110501064880100801f390e4708800812713801e6080011508001cd04e3750156080098f0424a0802a0800f5b001a6c806a08002b300d42880060814dbf0022a480060801565022ce0806808008150360d0801c0800ce30a82888002080007f031b0480640241d4003808001c100a49c800a5a35e801100800d3f001918801c0808335002c10800c02644800ce,
  0x2d0b0006408017630059e880060da5ec003608a016b0000308002059fa40030080483d0040b4805811ced400fe8e3e20009ac025140006080862f000de0802408009a300ba18805a080cf1900029480620801e2b0d83a0801601a3c40032080044390655080220801867000cfc813408397ff00039481c20804d1b00a5e0801c028488006c179250005c08000950401c880460266c4009e08014d5001f1080280800e1d00114080140f64d800520800047080008b05b465011a082cfe30000c08050028f6001ce77d33402ca01a390003408004a9324df88014080071300212080944673e8000203e8b4003c06ba9400161185900008af8700000a080071f1541f4802a1095480060269b68002406def0004ed64d8400800808ef7000334800c0e90ec02860800301010350803608098870012b4801a08000d36ae4f08004083e080066,
  0x80701f00b81482e41205ec001055da240012131238003e08019db144b44801c0800653006a74806631b2b800061bee14000e08006c504ca20805e08016db06c894800e2c6458001c080001fdd31f080360801cf30017f480600902e8700003c800c0800e6b009a5c806c08024bb00387c802003e08400060804cfd006b98801e080341b000cac800c091b415000014801e08004b1011ff880160a7d6c00e6080f69b000520846c080587b000858802c0820100390080048103773080ea0801d3f0255dc800a151a88003646236c002c1c075c008a0800cc7056810804008055b70003308006536ed4000208005b300634080a00803e410031808042063ef4001a080da15003f68802205a774001a080035b08007c3006911009408028d9000be880021ea4bc002e170a480032080398b00d69c80040e33f4001208006df04e88880b0080045d03294880280802a65000f48802a0c72cc0002,
  0x86e4802945ef5b001b60b360c014a82a1100046083824900072c80481d6f6400122d7110001801ce0000de0802e3f0082bc8006080df850001688018037e78001408294770009e080120201a4002a2d47a8002e101ae4007a01f61800c008f4c8006a78d944000c026d8400307a450400ea078f480176bb917405fe28bd5000320800469007124806408301db0005948062034c60001c080016109262880723aaea40024080215b0184ec800608010731500f0801a0800f67035f8480280818d090002948032080e575006ec8800c083dd0006c02ed38001e0388240028080020b105c8480aa080009d62289880be08390f100021c8026080094301f6908046080036d00f00c8020118d0c0066080428902318880dc080071f0026a0801401a288001c080f8dd001e00807a01d35400ba0251180442,
  0xaba780060023c980018080521b01601880280501780002029f2400d208017f5047410804e080b173000284806608005b30cf358816808011d1000ce880040801ba71cffb08024259b18000606b2ec009608000b509411080e0080316d0561b0802e71bd94006201c0d0002208008c3096864801208043930116e8801401d240002abbf144010002463c00203af87c01303bc73c00baabb6e80242080029555b5b480be098bc801e202356400b80803373001adc810808048b901050c80d40801b7f0106e4804e0805afd007bd08048081458d000640800c0803e2300ba98803a0801931020ae480e004804c003c080bdcd000ac48004080033d0fceac800e092498001008001df08001fd0418f9003846d8480078059108008808037070043f8802a01d304001208001a51b8af080500810549000550800a08000710800175026e450066caa550015008a589f000030814c,
  0x5f6a000240810715000dc88026080855d0095a480100806409002034800e36df7000303254b0005e08c2f3f000054803034097400500addac003a22b780002a08032f900426c805008003a903f914802a0800fd10b82c8805408c06cd0000708034031f38005a1836fc020a08000c502f5e083b41e0f780426400b6c0020887efc001c22d7840008080416505b52c8012081b5ef000100802419e868001e3cc73400460801b8300255080680802f41001fa08042080022d08002410231dd00283c141c00080366ec0028080e77f00018c802608000a7421ee0801e0808f59001c34801e08026cb000a28800c1e8410001e08009430c1c0c802808016d300b19c805008001fd38932c802404db9c00160800f0b6a68f080f00802e5b02bc508096080064900ae2482be181d5800ce53b6e4015408001f7080037700a1c5000c080a24300047482246df7b400060809581008af88030,
  0x27604001008004a902aef4800c080233303774c800c03b69400549b1cb40002150ec8016605b77c010e08002b39bdea080c008018a7030a20800208030fd00061c801c0803ca7009d44803c0800989001824803c0800139031e0c84760c759801060603fc000808025310053ec8024354694002453bf6400760b0df0002a6b7a14006e080247f000e80803c6ed8080010086178000e670d84001e0811bfd0002f0806401cf68001a080006710302480360e9b58003a0360e4001e08667cd0000d880080800d3d00e038805e0812b3500216c802c0b9554000693c9b80006080020b5f96b4802a08046d500222880fc080011b015010802e080036d495264805408001330beddc80c808161450008ec823a080006d34364886000804d0f037ac880c6080624b01042c800c090c361000014800407f20c003008000d3389994803c17a864001415eaec002e,
  0x418f380138080889100046880c60a7984100000c812e0418f0027a0803c2900581480b60800d8500497083c080af70008a0803bf5009c8c8048080015d03730c801c080340100054c805a4c5000000e080080f0e5e74803401c224001434c8d40030080bf0b00089c8028050c34001a080026b186710807006cb1000660805a4006e08002bd006ef88088066ac8007208eb6c00aa0373a000ac08037c9018d98800661650c012608001bb013170812001c71001dc0a30821000008848408003f139fb10800e1008bc003c080028d2ef04c803608da30001c080038f05b9c8805c92b400001202d154000408000831650cc806208006790066b0800c0ac62510000088004025ef0007a5a233c004e1ad460002a080043f01488480b249486800fc0800a633ed870803e08007510e551c80ca080007108000df4ae561005008002830103008018080009d11cd508006,
  0x4e5eec0024080033d0058ec802c0800c95004f048064ae627c00020802a8b0060b880760575c4000c080044500f564801808001f708006fd00ba85001a083a49b0005f0800a14eca4002c4619d400640b7b640006211650001e080009d02a06c8012080580f02dc90800c0802afb0009d8802c5f1d0000120d847c00780802c35000524801e08077410004f0800a3d73ac00a2080772d000648805004088804603aff68009e032534003408000e30141848026080018502e0d881e00804307000418800a08085cd00f8c480120800295009ab0801e08005ab3394748044080020b07676c80540800d6903af64825008009430033e4804e0806ffd01438880060802cad05cd84801408133390000d48048080a9fd0002bc80480800355004aa4802a2a23c0001008000f10157208008080055701715080fa344a6c00200802ff900a384800cae3194007016c55400060801af3018c18800c5ec5c0003c,
  0xd0a3801fc0803413000bd0801408001f70430e8800656f69c004608016c32d2f708006080485902631c801804b9cc0014080b3c500028c801808c8f4004608007f70033f0800c08003051c8df8805659b384021c1f39fc010209b03d10000108018080f499002d20803c0801ec70014d8801608042cb04178480d84719cc005008004c1002f6c8022034d58006e77237c03d00255e400800851ddb00032c802e1732b000ae08a93c000e0821d550000888010024a3800481f222800c008008151c6ae8802a4311fc00180da6f4001a080146f007270803a080b6d7002d54803c080010f02d89480fc823a64002608016150343c0802e0802f290027fc80020802eeb00a5a0801c062a78002c08039010227b0803a6930fc0086080181309d4308076080055d00543c8008080377f00f7e480123fa330001e4c82e4020433558407680ccc2c001c,
  0x3a0888003008011a5053138804808769c700009883ea02257c002408004bd0b0f2c8004ddeca400540807aed002a84807e08025ab0007b080c679ce2400ba04ac700042d2455400241aadec00120800655037e00802401ec48001e08ae64001808029ab044274814c044854012c0d23340030080035f08004250094b5000a080135d08a2e8801a08214bb0008b480820800db700c4b080ce08155b900026c8154080150b004f74824e1171f00022080025702c1e4801208008f502716880ba14421c001890bc34000c0801d7502fa0c801e080074b36f750801408058c100c8f880040e1fc0002a080644301db8c8012111348009608004c701d88c801408000c1080049d0455b500247de60c001008041110022ec80447b5e8400f4b2062c01f20806dcd00052881ee77dcd400062c62d0002a082ef3f0007f4800c9aeac4004c080880300461480b608762000fc,
  0x8000e315b05880866463e4004e059db00042080024b0800359009095002804d94c004808025d9065e8c805458e17400a802a4d401e008a12c0066080924100a15886a8080010f77833880240800185052ef0801a0802047069e74800c01bdf4001c117a74000e0813edd0004908064cdeca8003c08004d52e7e508050093830005832736000420802983079134803e24da60003023d08000040800ae500280880146cac70004e080061f03d5a4800cc2b37c00240816efd0003dc800c081fe5300015481480a07b1700000c83120810a2d00517881449fcc00007a08013f9001b94800416e69c000e086b80d000038807c1c7bb000da0800acf0b29e482820807d09000548802a081eaf30000bc802424665c005806e22c00180803307004a04800c08009770caee4803c07d3dc000e2d0970000c03c11800e8080d3eb00013880e63e3354005a,
  0x785ee0001208920d500006c80440800d8b003fd4803c080015108001b1038dc5001c08024d9048e648006080001708008270e2cf9000e0803bad00359c801e94d960009c090d480042080881b00484480540c0c86d00000480c40840f2d00003c804a0802e6f0085a08082019ecc000e231d40000c11a058000a081edeb0001a4800c04b9e404d007e344024008cda9f00008c802208006f100a818815eae57dc008a0802851000c3880c00801d6900597880040802c35001740803ea89364003039122c000404cbcc0060523b3c001808b1f130000548006080042536ac20802a0868c7d00003c80300293ac00860801aa7000a60800a1e282c0020365c74004208001bb013da88040069c48001e0800fd1002ebc80560800a1302576080220800e4b004134802404b294002a4eea00002a0800a3d093b7c8036d286400024022db8001802ae280038769dd80010,
  0x8001e708001fd03daa500160d2db0008a041fdc00c014bc740074b4cf34000608008c39a1d088004046ce0007807d9700054624408002a02ce440030080524b00dcbc802a0800599005700805008002b30519e080609584e0002a08008dd02ed8c8082080057701d0e8800808067bd005de8829e3156b4001803b67c013489b484007832170404080877cf50000ec8006080089b005348801609d25f700000c8078093148b00000c801a080035b1796388034082f4710001e0801e080013d0459fc805408007d300f714820c080003508001d328502d0052080ea35003c00800c09cb28004808012710aa38880080801d53000d88801c0200d000200497b0002e40df7c00386e6ce4004008003df00863480d802b8fc00ba080091d003660812e0800853008834800c08008050891048478031ddc000c08001bb0094d4800e02a718003a0801e890b6b148098081bfb90013b48082,
  0x80705700072c8018080123700fda48098027c7c03480805aa900328c82a65c0410002a080c59500044c800a081f3730009d8800c3b901000143c4528004608005d575eba48024080512300051c800c0823845000474804e0800b15034e6080066438e4001408026cb042c8c8058080e4c700018c802406a5fc00540800c89001fd4806c08002f92893bc8014257e0c002a038008018c0803dc90522a080a0049c2001ec07c7b800180b55d800121612a401be08001010fd73880a0080028d07d26882ae08102fd000c7c805e080007f080010f51726100185f1e100050082fa590000d0803c0d2328000a085e1fb00027c80200bc359b000004804e0e6ab8003a0800dfd0017ac804e08001cd00a36880020801cf900bd4c800a080013901770080201180c000ba0800a2100467c80703dbd8c007a0800dbd00464882b008003b90047b8810208061790010ec8018723aa4003e04fca80006,
  0x80123105463080260800053036164802a080004939d7f0802e08030df00c05480560abb6802f83b971800f00816cdf0000d88050cefc0800720804b4900118480280800be900771c802c08059bd014b3480a803aad4000a08066cd003a98803204969c00d00801c4f0106ec803e0867157000028803c080031d02369080128ab44c004204092800121bba44001c3406d400aa0813fff0001b880ee08000ad1dce5c837e37e96000320a5fec002e08008bd25c620800c2969b800200801ead0059f8801c041af0006e080080f00436c80660a1f5ab00000881fc0807d45006bd082c4254418000208008f9d3642c80300801fbb0e9ca48016080142f36c1088030080121f0083888024080010f020eb080320800139097d54808a080037308007bb006689001c045d80004468dfe800660803cc700c224800c154024002a0805f95000a4082d001f160011408007b50c4888805208014330040bc8084,
  0x8019b50053e0804808001f3080025f0186b1004c0ae3a8008c080058f005d2080be02ea7c003c0802363008a84802c0800a390720ac80960801bd90a1ac88456147c6401f8917e94002e536370002c08178af00063880be082177f00072c801405791c003650e2c8003a08a52f500003c801e08000b50358688102a7541c003c2ff7b4009ccecb2c001a083da5d0000508058080f6dd000a80801e0800293005bec806003d8b4007e0800061ad194880300806901001c08804a01e7dc011a08f0de70000208076084cdff0001ec80d26e349000140803095004bb88012d4fbfc00d6081df1d00013880380ec06800e8081eff100097880a209f59403c609f8580030080f4a9004c98802a2d281400fe08011a700225880368ad1d400245ee94c004c05f33400484b9f0c00140af84c004e080149f0374d8800c08741cd00002080241dfac80004,
  0x6e6314004008079390004bc806819a5c4001208016d301ede880160943d4005c4d191400f608194f50007588126080637d024efc82d00e474c018a0803191005ce8800c081e5cf0000f08096092f0400020839ca9000080801c080013d050e3880120801d390277ec801408903c001e021940003c080041902e80881140803e570006208126082a859000d0480100814b01000a448036080848b0001f8804a681d24002408072f500096480540800d852cf08c81427f7040001208075070001ec801208001cd08004b100ddb90012579aec003e0805083000398801203304c01a808071ad00da7c841008044a502068c816e364a0800900815161000b388016080ce650086dc809c080c98f000b048078b288c4001e0803a1f003408804808008710301c8808a080094319c0bc80a808024df0266648072080016108001c900cf61000c080009517a67880ae0801ef7009ce48014088da490000a48016080275f004a88800e01ed94004e,
  0x81553f00012c80201b5be400e40804c2d004c548076080a075002628801e081248b0000fc8036080059968f730800c0805597010a888042080076101629c8014d0771c008218e868000ca475100042080a2d700500480721822080188242428024a08026f50010a48296080370300042882100800295029428804e08000c5080013907d8b50036081112b000950801e08047c300077c804c0803d3300bae4807a081a8b7000a78801c5f625000180800eed0066c0802408000b30872b880500805afb0053188004047bb000e60800dfd00e97480120801feb000820801208043f102db1480040804d51016fd4807e0801b83004248801e0803e81001a4c80c01de7dc02120228080040cd5c480582080263505cd6c802ccb58ac003408000d315b88c802c08006fb6471bc80060801f7b0b171080cc08001fd01e568801c080041b647fa0805a0803b4505d98480380800b3f021d9c800601cb70001008002f97aeb3080120f11f400b0,
  0x80023300f890800c7e04d800ee039294000c9784ec004208003d7a876e080c20c2714003a080071f0251288056b366740018081c5790001fc801006c33c000c0374c4004a0802e5b01a24080100333600320080119b0168a0804e03aab4006028ab3c005a0801bd1013f708486081b8bf0002248060080671900218c801003804c00560800083040df88004080037106df50803008000b51f9ef0809c7c5d68002a08b46f50000b4801208056ff002520803605631c000608032e900e8388090153828002a03396c0054d74264001ea1cdf00002080d2610003d48034063d5c0012080064d770c40803054d920003208051d3001244800cbc500c00360802cb70008c8821608b4e8900005c82f498546c01202cbe1c02461344980010080fc4f004d58802c3c2c20001c0800f67004f08801a08007db147164802a2a94a0000a,
  0x8a4b8b0000d0808e0802da1000ec4808c0800fbb067bc4832209a9c8015225ce5c005a6a91e000160c74dc001404e06400100800089080018d084ded002a022a8800123da274000e19ea28002a67cbbc0036c5dc280052080195102394c803008078a1000c3c805a1043a004503585c000a20807af5009594804e1988a0000208004811c985c80361313b0001e08000c51d9b94803c01b58c009609e050002e07992c0018080066500342c80380e954c009a08009eb2602e080ae4df42402460652f800ba3cf1a4001e121a880020080062f09a798803a080109d1b06fc801408011a7073c6c803673318000542684f80036138ab4001e7c7ed000604dc71000060251a40012236840004e080094f007ef4805208001250800347058b01001aa5a45c00480691540040c28e840026,
  0x78838006008033830007e88054081fe4f0003a0804224b44c0004ad99340014080b7d100271480640a2a74005c07757c002e08005571952d08002262bc4002e03d2f0001e083681500015c800c08001a5042aa480620814aef0028488018103bf8004c080091d01131080140802acd002248801e516d9c00ca13c7e8008c0600400228080061704dc30805a0805713026ce4806a08004eb00655880781f4538003edc850c008e0703200434080096b25fd38811e08002950060e4801208017ff008088804208460390001bc80980819f3f001e1480121d6ec0006405afa8004a0b7a4c0046080021d01801880140807771000470800c081a219000b98807e05fbcc000405ae640026080335b014008801c080010f01df1080a80800d3d0b574080ae0801da70303fc81e81f8b8c001608016690e1c78802a562a4c002c0812c4700016c808201a6e80104,
  0x80248501add080d8086cd490000808004052ab8007a0809bcb0039bc8136332e080048080d2a70004c8800c59f910005a0800f6704e8ac805a08003735a3f18803008087bb0003788006b3340c003c0e2f5c00140800ae507bfa4805e0dac4000320cbc6d3000004801c01c5fc007808003a9719db4800819512400de082072f000b18805e0bbdc4040a930dd8024008001390176f88024080010100fb90800a3091d4000208000b5089fc880e4087d689000050811a0802fcf0005fc80160820b5b0000908008080329900fd00805806ced000480801877002dc080240b06b800540800907007b30800c2b1d4800682d09b80004080025f080064700eee1000601ad540050080139d0019048028b7089400d2080017f0804c0801e086f1bb00006c809003123c000c0800b5702efd48062080540d001dc88034080235300f42082de4adc8c0412081ba130012c0803c08022250066a88020,
  0x801e49147fc0800e02ed5c0076b76c180032151b5c000486fe74000608003fd03da40806c345e28001808a9d80012080bff30002948518406afc000a080008308006a101d9d10072080010702beb4801a63b468000408000b3051330808c1d5be800649df6b0000c2dccd8000208302530000f4801c0801b2300ddf480d208005110a95d88066083b13500027c801e08000f10229508024080444b0492a880b0074e18007c01c290003c08018350077b88002080010708005e700dcb5000a080015d0389a08090080055110818080c6b866d4005c02110c003c0840d0b0000bc8036080010d013c28800c08015c10373c08018927590009c081517f0003e880780def5800d204ed04006c03a48c000a08007c90168d8803c0800f170028e0805c080098f0024b8850a57ad8c00ca0800737120780800c08005b35b8cd8803608009d947e6d480060800251c8af908050081f8250006508090,
  0x595758043e183bac0050b177cc001e080049d5631a0802208045490063b48026082d6730001d0801254d904003c080bb69001324805e08000650347b880f60b72640026082bdc30007008022080015101ee64801401c8d4004e08031c30132b8800c0800407008e608024080a17d000d8880221c128c0050082051f000134801c080050350e8e4803e08027af0056008012753fdc003010000e5429d6480240348f400062ea79800280805e270009d8809e080430704c73c801608000250d6a10801e25998c000e235048008a0801147002b9c801ea2f83800120802c0f00139c80340800089046c5c80a808009850f52bc844435d98400387969dc0066071e58000c08000c10339d0800c04d348003c05df80019e1bcd64004c06b3940182116f480120080247f061f28803608029ab052cac800608006110a0850807e1fe27400220803c1f0006308078,
  0x14370000d202010c003c08006d301c2b4805c84c00400ba0568a80174080026500d07080fa0800edb009f9c81d6080098900faf0807001d4f00060bc1ff001bcaf47a8012c0fabc000260800bcb112d6c803645f4b800100800f0d1e2f588012080006104bb34805602aec800f4080064d9899d0803613745400d4081736f00097c805a08009a9001ee88006085c10b0002e4800a0800c9137af2880260802a5f00131c804208d488013c080019108004d500a50102005baf0004f809baaa500001080240918909000028800408010e70441c0801e08134050000e4803c0801bf700b91c8150080042504275c80860806989003820804e0802ee7007414804c076824002408bf5c00145a863c000a9e69280038080080f002198801c08079b100060080206d3940000a55080c000e0800dcd00b530804e21fc7401d80811de500090c803815953c0142080219700b43081ec,
  0x80177b003be8801e08049b5001d34801a08d665700002881de08062d70036cc801803a35c002a0381d80008080e3690003c880300802dc700fa28801201f0e40072080008b0800199097af1001052eb70004208000c708000df08031d003841c4a4000a10000b50d603880540800e0903e88080680801d21011fb080360800295010f9480ca0841b0002408000e50c514880660804b07000b348092080578900f518813c080031d026400817c05b868009a65a06c04e60801885003a68800c08000b3015d508054080016f53389880140ca460001808000ef46237080dc041ad8004208000b501ce84802a08000f1258960805c0801421141548800c090e06d00001080121228e40010086b2c700006c802c080543b0095cc800a080163308bda08044080006d08000b3345e19005208018ad0092c4803e08125210000f8806001a1f800641bb43000021fd08400660a4320001c8bf428007a0801f7500474480ea0802cad0009208070,
  0x802c810197f4810e194e5000264fa72c00a80da4f4001e08b77800346ff090001408058c701038880660801a7b0040648228080b9d100089c819608009ef1fdc4080360819b2300096c802605d208000608001990272448016036e70012204b334007808378230001cc82a6aff750006069f3b0004601e894009610477800122bd63400ba0809caf00e7c08024,
]

theorem S0 : RSFrame.seg 52999608000000 52999608997642 0x410400000110500114000114100000414410014410104104000000110004010004114410504004514004511105505544011551404514544114554505145440115505105154155555554145554554555555545555455555505555555555145555545555145555505545555541155115555555555155545545555554141151455554155155555545555141555515555555155155555515555554555555545111555155541555555515555545545144551555545145545155555555545555555554555545555155145555555555154555155145555555555555555555155555555555555555555555555555555555545555555555155555555555555555555555555555555555555515555555555555555155505555555555555155555555545555555555555555555155555555555155555545555555555555555555555555555545545555155555555545555555555555555555555555555555555555555555555555155555555555555555555155155555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999607991808 0x0 D0 7618 = true := by decide +kernel

theorem F : RSFrame.finOK 52999608000000 52999609000000 52999608997642 0x410400000110500114000114100000414410014410104104000000110004010004114410504004514004511105505544011551404514544114554505145440115505105154155555554145554554555555545555455555505555555555145555545555145555505545555541155115555555555155545545555554141151455554155155555545555141555515555555155155555515555554555555545111555155541555555515555545545144551555545145545155555555545555555554555545555155145555555555154555155145555555555555555555155555555555555555555555555555555555545555555555155555555555555555555555555555555555555515555555555555555155505555555555555155555555545555555555555555555155555555555155555545555555555555555555555555555545545555155555555545555555555555555555555555555555555555555555555555155555555555555555555155155555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999608 * 1000000 ≤ n → n < 52999609 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999608000000 52999607991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999608 <= b) (hhi : b < 52999609) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999608 52999609 RSData.cov b hb hlo hhi
