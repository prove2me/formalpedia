-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065213
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:34.670178+00:00
-- url     : https://prove2.me/submissions/78111295-d8fe-4ba6-aafb-e6ee54f48c79

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065213. Every even n in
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
  0x3df16000220802983001074807a1eb188000402da20001e5b37dc003e08008f5006dd8800a08008cb002904803c08141f50000b4800e08000b3a8a180805e080045504281c801e07f668011a07281c0062080357d025bb0805a11b79c00240800c6100160480181b73ac007e033808003c1df7b0003a09a77d300000c843a1b3568017a08fb3401c80c1f04004808de74300001480460b6058003208000e508001b7027f4d00b2080041b007920802a080511700d6748066080025903fa80803c05f538006008016bd0069d88038080031d023e78803c08001670921e08028080105100201080060800d3d01bef4806212874000a036c300002c08000c7011b78804e0800607007c9c80a008018d7000a1480306c2304002a0800fef05ec68803212b4ac005a0800133021700801608052c7019c5c809c8abbd4000c0804fbb013f748032080008b055fa0807c080003b080016f06415915d8,
  0x80368f0223f8805a08002bd10e7448044080e37700073c8352080095504006881f420b690019609a791900000c80420f14a0005c35076801ea080224f002124805a772da000240800281009108801a08005d519149480120841fbf000200800a08028c10030b480561b1040005a08011a70016ac804c1e37440038802b7c004608000b5080060d023b69000e4ab4e40022080ebdf000978800c13f38000906d08600182080064700b73481ded0bea00048033db000620825ec50000748064080ca5b0002ac80f24c522001ae080009508000e9040e0d02c6027178003a0805d31015dbc800c3ec13c006c389b14002c0800f251731dc801e08000c501a6c080423b4044006408075a10010bc8038254014003008078fb000bd4800a1d9c70001208000a308001850886bd00200b47cc0012080115f12d888807c0817e9700099080b008007eb00389080c0028030054401ff680044,
  0x800fb505440c8048080044f13a38c800c081dd13000c5c80186b3c0c005e081cc310003a8801a0aad7400788d96d4017808004c1012a8c81340898e0f00002c801c7efb1c00123bde1000680800c3100184080b413e6b8004608005d502dbc4827801b58401b60c8db0000a0a18140026080032b05b4f08040080143b00c9f0803c080900700535880540242d00090939b100078080007108000df062fa10008081dc210005f080182a6c20008210083c001a08001b7143a9880be0805cd70102fc80360e550000189a9e90008608c964f00001c803a0800199031dd0806e84e374000a08000c76e5aa08020bb08e0004c57fd3800360a93b7500000c80060436b0003c0800059080035f048799008c08004a9020980804208023c9000acc8006080025f0318d080583372c0000c04fa88007203cffc004208341870003c080180802e9d002cd0808a2d71dc0012,
  0x3f8e800120800e870391d48066afaa480032161ddc003a0807bfd00e5b08284054ea801a40800af1017ae083e41a2868000c080b915001340803408003a905d588800608013193b0ed480121fc87800540809829001c808008047810000410000535798e8801e0802ff501596c801a08021d70016a88034050f7000380cd0600036080222104dc0c800608024fb004048801008034af0025c88032080027701521480b208007454026c080f208002d700938c810208040b702f6788088b6e5d8001808081c70001c880e4080006508000b50ac8f10126093d5c01140803ec500783c8008080013304e8448004080183b0abf6c80c80801da51a551c80300295cc00220820f5f000c9080f689be6c005c0800b9304448c802e01daf0007a08005270082b4812c0760fc01840800493109e6c804a08021c7059ae8801608086a700bc04803603d6b00020027a10002808000130800025113a01028e05a24c0074,
  0x917b14018e080230b0285a08046080795d0017ac80789b1fcc0008081a3cb0005cc800c3b117c0004931d6400440802c41041c14806418e0dc005c080e76b000194806a081c8a700160881045d16f0034008000c7030ff0801a0801e2b06784c800a0800fb33f2f5880140800b030075a0809604c5d400649f8b2c001a2fc3780004080022d08002c5031411002a080055100855c80860d5d100550080041b080050b005d31004208003ad059de4802c06920c000410f5e4006008066b500a65c80503c66c40006120b60007001a2800008cd5d700070046d1000140800101080019103bbe9003a09699c000c1f5bac001e0800e9501b72080a81635f0002653ccec00c09508940048080020b011b6c806a26dde0006608008bd28f5b4804e080159705c5c880726cdadc00440816cbb00026c801e2332f00036080031d0148b4802810000c71e6b4c804e,
  0x2c5a402c008239390006d48172bc8878000c0868bb10001e0805a0802f4103b13c800e07f51001e6083a44100024480a008009a90114cc815e57735800e8046c68006008001cf0464b8803c080b58d000a8080380369b00108080766900e800800c081c73b0001b8806609181c300001c8076080010765a270806e080026b08002930188bd00700808a5f0007148060080a5430095ac804808006a301a70c82a00800a631031c4800832080c008411d9dc002801aba400eca64c24027a08031f70060f0808a02009400020869dfd00009880420800065080018502d695002a04c040005a08119cb00049c8016d1f82000aa080652f0006ec800c08104390017148028080902500087c802408023ef005ba4809e08044ab0021a081b452099802c0427678002835d738003837adf800c4080005308000a34efb110020527210012406e71800180813f870001988098080041b007418802a0de7b400dc,
  0x28f910005e025f2c0012080013d014c108026080003d080010d4e4775001608000652763a8819208059f300039c80ea045fc000200808215001180805808006df01a4308002082c1a7000bcc805a07f288000c9c6b0000786146900030952090002a080026b006ea4800a08e398004221660c006608013f30091c88062240a2402bc4f466402f40344ac000608117f700043880140801c8b1007208084080017b448eb880124beeac011a080128f1798c0803c363de8000c0824f070001108018047f8000041df2c800269921a400700e91cc020608000c1033f4080121824d4005e08000ad0181e0801204dea4007a080480b004e88806c08011630ba1d0805e08045f501ec54801208078dd00171080080800419006b808030091b2000880f7a1000140800509007d48803008003c7080074f0048c900c615886c0022080077903c4c881020804a1d007df4800c,
  0x816d3000ba0800ec300bf54803608036bb003ad081320801fbb04f54c83ac0857c890000b4802607d94800fa08028750b26d4801408005fb00f0c48066080043f0c8d20801608067df000ccc8012080018d018c90802c082307b000a88802808000b5033c18800801de88000681e62c00460800e6b524340807a08198e900008c82ca5632d802261dd7d4001a080094d68cf68801208001910800347020b9d001608000116179e8804408013670096e0808e3b9b740012080007102d8a080560802983004d0c806c0e448401fc0464c401886b9e84004c1bff240006100001f2d54f080300800a9f3cad108050308b900012080068310f9b4808e0c09f000029acc6c00460fe760001e080069d17436c807408000c11c4b3480340801709038f1c804802859c0024083112f0000b48320adc9ec002a08038e1017a3880960ccc7400120800727076e088034446730012e0f2dd40042,
  0xfbd9c00a2080109d00217880382dae98000a36e394002c6161cc004803052c000a2a18d80050083385f000088807c080bb69000240802c16cf58001203979c000a11a210002620245400a6080ef9f001458802c0286c0000a08020a10814ec806851ca9c0030571bc400820801bf7095808811c227b4004424cb1bc042c5661cc00120db24000080801669009d908018080033b021400804c029f8800200800355140ed8809a04e3b4000839a91c0034080067f01a994800e0801b73040b20802e0812e6900333c808a08047bf00f9f080080425e0003a081345d0001448002031b2800180efac8001208005cf14278c801008466930000e480560805ed9010b98804208008510813bc80302a2ce40040080003d08000a304e12d001a0801f01007b10805202ecd4002c6d0e6400220263100002026534019e,
  0x800d210751b080148bc028009005274800060812e87000fec808208000fb1928b880140b4f70001008002ddc3d530801813518000420800b294cd8ec8074085a9c700008c802a748840003c8c9228002a081737100018481904a22cc000606a608006e0d1f24023408530f300002c80ba2fe8b000220811b6300183c801e4db29003b008010af006fd08016080392f0013ec8002080055d01d800800608104450028f4800405c5ec00200821f4700089c806c0404cc00c4080026919ea448054080064d21cbdc80f81e206c00e819266c0042080007f4feea0807408032f900380880040812ac7001f508038080a3f1000d00801c0800727057768801208027190bc28c80800aa47c0036d85678003a08000b501460481d0a8b87c02866a9cf801ac080020901ebc08234080035b01d9d880280bdcd8005608831d100002c80100827f4d000cfc80604d414400f0,
  0x800c11001f74804801aed4001a04a8580198080090769ec08802a0831a9b00008c8058080e2430034a48006080a59d000288801408cdb0008808002ef0709e0803c080075700e808867408a0d0f0000408094080136700d9f8800e0800bfb7195f4801e08007ed384f408012080035f03ee0c800a066b5800302d5208001408000bf53de00800420179800ae1d054400d8757f5c009c080155f2692ec80c21088f0003c0df798001e0855b55000274804e080a09d00026080161d1aa4007408034190085848004080358100078c804208000950210c0801827855000426b75c40044021ae40010054144004408009eb002a8c80a812bfec005203ea4800620800b7b00251c80a04ba71c058201ffe00084089a2d900001880621957e4005a0838f330000a0805a080094f03e5e4804e080214f0de8b0800604f0dc006c0809caf004b94801e08006230029f08010,
  0xadd87000240800d6908aac8800e0806df70035b4802a0800e8702df38802811a34804f405afe000be08212e900063c8006080cfb5000b5880840629d0005c0a0f0b3000008803003257801c6108ce4013e0800bb924c3f0800c89d018000e24473c001e08000430fa400800a3c1e9c003e08023c5001db08078d93280005e47fae40014080bea9000a3480363b4830000a0810607000354802008025b105413c8034020b4400ba080eaf5000300808c047048001608007790023648008080751f015f5c81c609b5200380080c115002420805202c48400022bf088000a54f1d400f8091154005e08039910009488062a84c9401cc0d8f0c012008003730128048054a0e3fc0014cfb8ac008a347a98001e080121f30f3748030045574001e01c8e000be080006d7153a480260a8ad8000c08153d10011808052,
  0x82293d0003bc811808000ad06c27c8042080036d080046900f7090030080007f08000950b20390032022ef400040802bcd008d0c801a080872b00da18809a080247d045954800208aec5b0000208112080028701be1c80e008004bdca7cfc803a0a9e4800489ead38003e0803c1101eefc80043c0d2c00060727c800801ad058001e2328040016080005903a140803808002f908004d50073f1001c04c938000c0801709026e80800202c7ec007008245e1000444801e080448f028620814003c1a000a608002a17bed3c81ec0800a6f00935481aa5123e803c00800269009e2880f008002e708002ef00e9b9001a09d6cc00769911b8001a0816d39000704801e6bccf8008412e21000485998600042081e02900178c805a0800c0b0058d880700800f0b0e20688012082166b000084800e21db68005a08008e95c6bf4801e08da780006038d7c004006f56401a63bbf40003a080033d0b238c801e,
  0x80071f0941d480340800b230145148012053580000c01b7380048081df8100049880aa0802e3901de3c804601c2a80294b6d030006c306fd800800801393001048807e04fa5c00365762b000102965b0003c06f19800ae445a4c002408110690004bc81620824a4300063081f408008e1004378821401ba8000200fb6c0001e08040df001ab4809c0800cb9001cc4800608070c30022c08012080120d1a319480100ad67c001a08000c72249d8804c5536b0002008010b1272dd0802a08168c500052c804c083f0403140807703000bfc80520802a6d0093a8800223e58c004e01c3180018080a55b00a0488094094a4000f8083345b00019080481aeac00030055d20008408014e30094b8802e53805c001e50184000360805bd5007d04803c66e934007e0800083080008b034e61024e08e9fc00ca03ea30038c08012d10586488006,
  0x804a3900ea28802202208c0048067c8c002c08d012300001c8072080860f0131f883c6ace14c007c080015b038c9480e63f35c8003c08003f513514080dc0aa0e80024080010f0843c0801e0804ecd03defc8042080042701428080c80a375002920802db5003564800208035810021988046554d6c0008080e6530014bc8052080024b11fe68803e31b8e4003c08046d3006bec805a080035f543a6080249cd1f800343ac9b0004808025b10b08e08024180a0800d4080001f29fb30c01c080560f01dd1880065b71cc00440835b070002ec800a08005db2c0910803e080772d00515c821a0ccde002a8628ed000300c96d0000408002770188e88018080102503ce58805a080d83700042c82782333a4003c01d34400a80800eb919a1d4808408001c901a50480403b531400ba32efb0000e081511500016c8010134e44000e0802ddf0004e8802e080569b0043bc8008,
  0x112bf000f20466dc02a6030d4000486e3350002e0801c330320ac80183f381c000c035a6c00e408019152531c4802a8dfcf000b0080804b009dd0802a6120f4002e1603e000500dba40006a0801625004a948042080f08f00034880900d3b4800ec70549000e8083c4bb00042080202aa1e0000404015800f60cfb1c008a34cab8021e08b7bd100005c800a07a95800dab92694001c08692bf0000b48008043c7c000a08173330001f8802c2583e00058cf021000660800d81053664839e6ea90800060300a4004e08020ed006d40800c0804205001348801e0800d8d0458b48022080044508a288803602e47c014c080cb290048ec80be080116f0026588086a0abe400880246b400aa08c998009c080003d0de080816c8cf68800120801cb500399c80501319d4001c081de9f000b7c804a,
  0x80015104fb488066080bf4d001bfc801202ff88002608212db00024480120800bb737a588801608089b900c33c808a0200b80036081df1d00041480ce09548fd00001080182e3fc000120809241001edc800c08088a500124c8060029b7c003c08014b100be7c802e0800e5d0055b0804ad285c4000c08117ad0001f4800c080048b00ce3c8010064224003e080006108002c503269100220800b99009684805408032cf0353348014080058f24346480ba0800cb36265e88324080098f0bd7c080a608c1840092080d2590005f0800a080b249001464800c08005d5325224801409a14400c403084c00789511bc0296080628300057880760803eb9000f8480b002c9e40010080623b015fcc800c08064db0002f4800208001cf012eb0800408ab67d0000188032070fdc0070392c0400ae55d898001a0802afb019b2c80b40f5bf40064083749300021c81e8031f0c002acb99e0002a0ae5e400ee,
  0x810b95001c6080105e20c0002a0801a2108bac4804a0800f6701b9c8800a5477dc004e01f3f8003e0801727013cc4801003ac14000c081c2a10005f4804e08001c10225d8803608109c900462c80183ccaa4003e04bdc00046019e9c004a09389af0000208024a3347801c2080158300814c815c080adff0025cc805208031ff0013388066080774b003414807408003710566748084468764003408008bf0024b481021248f0022e6eb26c01be170e88016e0b435c005e08f0187000060802c08901bd000038802208005cf754e0c805012ced4001e1ae468001008020e3001ea88032080048100a5ec800c042c340028045aec00724516f8001a42fff40064080003d080024b09450d00360810f570001b0802425ad780062080257300aafc8018571de4008208024d900105082e208041ab000ec48098872e3401741fab24000a0ab78003b4,
  0x80fcb5000720803603006c005608000b508003a101a5a900120803fdd02b40c801e05670800100223980032080010d08002b304ab25004203b2a000120805d41002cbc802846c7dc00206d64540036160d800022046c140032041f08000c080534502f0c0804637406400ec57cf740340082d7c0002080359b07f35881120800199016a4c818009de6c000208005d103c070803c0800649052d988004730dd0001408070e5001e088004162c0001380203d00164080074504710880760b3eec00020bf9c800120811e570007b48006348e480022030a44002c1805cc000c08724a900002c801062d6e40068510304004c08000d30ba234802a02f4480060080009503e4d881380800283809328819808042c50005b881827e4f84004206e05003cc080582d000e9880ee080042d093e7c80960800e9500249080449390380054,
  0x8137470037f08034d518d800d4080044500b9c0804645132c019408021f5002764802e085eb110001b08006080a2f7001c5c803205d340002802ed10000cc13a880330afbcd801400803c0d02f4c880ae42c13c021c01a53c02100803d3f056824800a0801609079590803202a56c0022af7208002c0814f4d0008f0806a08005f307a6f4801a0800f4d0219f880840801ebb006ca0801257e0cc000a08006b933e4d8802a0811d4003e08151610005d8804008006f7008b08806824917800280800557084ee880062be2340006080006b05f2208056108614002208056e7000330804e0800815023de4801208000c108001fd01491100080440e000ca08006796c375c808408c124001208000d30113a083a20800ce32549648356080179b0020b0802205bd1c000c6b7d44005a09fba0000c15cc18001a0e13bc002a170d400022080040700629482ee,
  0x8612f800524fd61c018e0801afb0ed4b8822e08028f70005ec80fc08091f900076c80be081bddf0008e881020801e2f03083481381753a4011c5ae69c002208005d5003168801833b478001a081013b000574807e0796280004128df0000e0d32ec001e9ee4f800340801b91015330819808008ef0d44c08014167458004e12fe44002808002d7006f548002083e5510002d8802a0804c01001f64802808010870130bc8008029bb4008203c63002940805abb01b8e881c2080038f01bf3c810a3df21000de55c68400480807939000a9c80a8068f7400180241f4000608003ad00b5188012080be5b00023c805a02410000a608292010001148038caee3c00181096ac003608b0fe70000688034080001d08000b513fec10012aa387400a20819895000168801e08000490e9afc8050068a4c004e11b060001e32fc5400180223640012,
  0x67f14c00ae080321d00b6e88044065b90002a080494500c434807e444800000c5f1c8800be15a88400201cb184001c08875e30000fc800c024d8c008c0800d3f00289c805a028130004e080543700048480600aa2b4005408006bb0f9c14807e029e70002408067c100e4388064080001f1980008086082656d0000c4804c1d1a7400440809a550001e4804c03d2e400060822dc3000810801808001e7007b008002082ea3f00008c83ca1a53380264115c20003e0803eef00b014807ccc16d4000208008bd003ae8800a53d0540044080b041007604803c02164400f40825ca3000f84805008005b342ad54806a08004690126a8804208001a500f2ac80420b04f0011623ac34001e5f4de800ae50d40c0060080008b036ab480049fb16c0062058520010c8961a80024080263f00720080060e75f400200800329057304804e,
  0x4e24c8000a4196340026896ac8001e6362ec02fa081118002e08c825700003c85f00812c95002cec800c0802345000cd480160319f800a88369e80084080007f08000d30238e1002c05d158004808009050afbb88004078f30002c08016e50abed8801008016a9001ed88090089e497000018802408022210b36d0801e0800e21002514801802f28c001402cc44000a2322780024ca8de0004208184450000b4807208024050023888060c0b868009808000c708001f30165390010080d7fb000558800e050d1c006a929b08003c035280004a859c54003408001f703a0448006080010d0156a8801808003713a4628806c034050003c29fe38000c08000df08006d901386100360800c95543924815652d5c802ca6c84fc000820a8e4009405f7e404861ec2d0000224babc004e375970004801e140000a08112f900387c803c,
  0x6c81f000a2080032b006b948048080009704ac9480080fc364005a080156b000d488004cbe470052408003d101b148814408006f1004300801008001d308003c700aaa1002a080035b02a054805a08010510010988014026d700010080116f0081f0807402e28800540800a8bb77400801808034f10011f0808808000f1011dc0801e0802d07010854805c080027700aba48004080036d0f2064802c062fbc00a67d0d60001802d63000180800313b5164080020b9d64008a16e598000a080046303e43c80aa0801241003640803a080007f08001cf1e76d5002052053400fa1ac418013e080060d00396c809ed9e52000cc8780680160083bfd70000a88216080263500da1c8018080348b01784480380facb4004c1df72400721d1540003e080050b4e352c80120800b51003920803c0aee680066065dec003c080329904e944801e08002f508004ff008d6900280800d850037c8800c08015d702b8c0805c,
  0x164728004602efec00420800b511c7a7880de15300c001a0206c8005e0877171000174805c08018ad0f6e248114503174023808123fb001efc81a0082328d000a6c802e08000b3080017b080071000804598000700801a8910da608036099ef0d000024817c0446e4027c18cacc0064080018d1c99a480360800abd0085508068083e971000040801808001c101add0801c0825f3300025880a2080016f08003fd00af2d0060080099b02fdfc807808045ad000d8c801e080e71f00073880ae080742d014784805c0801e4f04012c8064080017b00dd94800e08050e300dff0802a01ee9c0040083fc2f0000e48026083b779000130817208084ef0069e4801a1bbd28002e080063d00636c800608005031a739080320801f9d02662480761c62c000501753600004080293f000a08802401b270005a080157f0700a48024074a0c00d808051890003fc814a080007f08002d705343101b82dabe000040800b2d012e288014b6c2100040,
  0x4f65001880800e170b6420812ca129b80042086a201000044800c0800c9d01a234801e0800419736310801c08003cb088f98807e081b66d00009c805424c1d40032081972f00035080c409886800ae0aba5c00aa0800581007e3882b20800dcd04985c800a080001708004450fc00100540f1b480014080254b0067d0807607aae4002c6c6e9c0090080050b4f92ac815a4ce9780012081ec3100165c800653fc5800020801381010bbc80660b4441100000882ce0814dcd0000b4822a08001c11af6388058092c2db000018805a3e89d4010e080044f0c9048801208002a11b0ef480680807eb9000944804603edd8004a09412c001808000e90a39b480c6080010f08001d301ea7901e4080ada500207080ea0a16f4000c080004908001390a38cd00442d499c0046080025900bb50800c08000e303e41880020363dc0012412030001808029110100a080243dc4f800460800665005eec8008247bdc0042,
  0x20ccdc00380800935005e3c804c03c474002608043b50047c08004b4310800802b6588002a065794000a039930005c037d1800060801591016364808a0800e0900afa8807008054d10009d8800c01a100001e08017770afbb48012080179b001fe0802c083bf3b000338800a1a292c00ce08b9e850000288046081bd510008ac8002080059f0cc298804202438c01960800503006a0881dc080137b02c420834042cea0019808000ad23f190801e08000a701ba44802009e21c0012080015d0800287040ab1002a46251400287ace740002c3ad18009a08000e5080011b011e75003e04aee8000a564ce4002cd3b86c00103853ec0008267b1400ae08013691d200081060800d8d002cdc80f608000df0800269018ee901d40806341004aa0806e043ab4003c0810237002a5c8006853d000096080102b002794803033a484001c0800a810299dc80ae0803e3301296080d8,
  0x2048000240a8c4cb000008800a3248ac000e080007fa59598809a0800199095f948014081604f000b5c804e08003fd1dc77080180800c250823a0804c08008830035e88032085b4f900006480d63d97b800260802fb300124c828c0809da90056dc859408018a7001d7c8006080009d080024102a661002c080250702fdb880120800f070ec2848018daf5cc00120a11d0900001080160805a2f00600c800614dc780008080335b007fd880242a3ec0005a083ce590002ec80ae6efab00034081eabb00061880c202abcc00180800a610041fc8070cd9a4c003c0e883c002a08088d3003e88805c759f500094080154100e56880242657400050beec2000040298f8001a08004450ad7a480780c15dc0048081dec100008c825008040a30050c48002019ac000be080e071000ccc815c89294400ec07355c00701688ac044a0800191012e4080240806475005bc8805401c1d0001e,
  0x8001fd0229208008082661b000070804c05c6580116080affd008a64825608000830826e0847c17ed380090222008000c03cf10003c048748004608008dd01b8f48024080021d0bd98480f008030c700102c80780800b7b06c35480181c41e40032080089b05e480800408001331e3858800208009593dbf94801c06911400243e58fc007205577000962f078400062b31b8006830f05800060834c1b00005c804008b340d00008480845ecbe4008a1bc1e00020bf6da000721086d4001c067e0c0012080067f00b9a0800e0800511002e1c804e0803ec30006e880240800cbb00dd2081d2080023b02b374827004586405040805efd00045c8014081f83b0002cc801e080beb70004d080600c089000160783fc004a08001b1028930802e47e2e4011a080163d0064e0801205e0ec000809985cb00001c807c07acf4000c08001b705cd84800e,
  0x25f8c004a0800869005dd0801c080052f00d90880864593ec007804465c004e080011b0115c0802e08026ef00159c800e080094902b7188006037a240040077a54011408008a5063d74801408018e501b5b4813c05fafc02300808f3f00295c81d2080020b01e0f08048acc3200012080098f3d40648036080aceb0003f0801806c8a0001e0f76bc006602c268000e037274023e08019b100b10081d608071690008cc801802a5a4000a08001370100b080320800bcb8befc4801e01d4b000100812cf1000e70800208000b35a75448004080112d012b64806e080bce1000e7881440d772002fa2f6ee4010c0843b19000054801e080119b1fcc38800206f70c00e809311400060433680014080007f067f10801e0805e8b00eb84801009902400121f461000080802d7107d0008076080448f005bd48072082a05f0005d08078141e40002008828830001008010,
  0x8000d3023c20808223726400541e6f840078080019118b0c480380a2b8c0034081e2a1000dd480121c285800382723a800060800cf108d98c803408000e908001014436350062050960010808001cd04ad108094080055d00dd5882a0080026900cb28801e06ae6c00145df1fc007c1954a4003c080010d129eac80200825140018089446b0000c480ae08011d71749e884c00800935a67da88018db3b28006608007f70085d4800e0802ecd01b4d0806c1030a8003c021820004e08cce87000014800c024b0c0042021c980006080204d0ec54c8024080069d00742c802206597000144d42a8003a0e31e4005c026c44008808000ad177384c03202b4f8021c08ac231000050821a08002416d1d6c804251730800384b426800a004e7c80012083bb0d000144804808001154f9c14805c09772c00a00802f45004824830208564fb000128806a,
  0x3c72c00081785140006080078d04e12880180800283080085f0077a9006c08010e7068ec08016c77ae40014bc705c0012159d4800d6080038b0289148006cc0c9000260ce30c002408006f108008690020b5043608050450003f082cc430c7800100f53580024080017f08002f9020c11004e0e3424001408021590cc91c8004080b26d00372c8012080006708005d103b2e1007a19118c0016080028306f300809c080274d000708801404d4e000480804735005cb080585da02000540835ebb000228800808033eb00a37880e208108c7002cac80b002cc84001e08005f300468880042d51c000cc080170f01cff8801285751400a803ed9c00020800a4949f1b0802808004431a5fe080d20e1384000e1667e0020e08161270000b4804a09f3b000f66866cc048008016af00289480280800251006bdc8012080fe750002d0800c080090700d3f8806c080f8650001e08078080189b0011d08008,
  0x9594d400421283e000064f3a4400d20802353039c10800c01b8080006080786100371c864c03a5fc002a08004d5005b20801e080044501062c8020146f3c001e076258000a019a1c00324bfd3000040800e27006d98801808005b3009d388080643778000408048a10008d08036080125305ac9c8018024f6c00ce08002d7007228806a45e4fc001402c95400a806242c0060023f74002408039b30022948006080139d077fd880780828643000b1880580804f3f0004f880ec2a4a60001cc227b8002a0906c6900005480960801ad5072fa8814408000b50d272080e6080047f050ef4801e08b50802aa080010f00f74483540812e2700024c80560909e53000010800c24a2e80082080059900f21c80f82da20400180801a5107c2ac8024097c1c00460801e6d0e84a0800e080623b0003c480342b452c001e08a8fb300006080085170900016,
  0x1fa9801ba28314c00c2080032946a420804c79f7e801d60801d690016e48078080690b0057948012080c7750032d8801e29300c00360c00e0000a18c1a40078080008b02327480442119fc00223031500056322454004e618e68003408016c30010e0810e02d7bc000c094bb9500000c803808421e500031480400800137080032904839d000c21aefc0074080007f0ac814800cce456c026e080074b2f14388116125abc003c08012290b0534800a0800257046590819a0555bc037808002c50f02bc8058359784001a0814c75001a788058080028d7253e8804219c254006e08000890241d8801609ad94011c04913c000a0803b1b00138080ae08129730000cc800c4cc23c008008000bf080010746726d001e080247d0051d0800a080006d781b0c8020080683f000fdc80b86deb6400420f27d802ee080143301179c800c0811ce30000cc801a3d29e0001e,
  0xbc444000c080010d032fe480240805d4f000274803404dd3c002a0816f690002a0801e08003770065ac80660792d800320800199080031301a295003c0cdb8c005e0802f4b083e8080c008003ad2ed10080a214d6b4011602df50003c0803f91001978800a08001af08001e705d625000e080f93700492880188f4388000c0817681000320803c08010f1009178807c96a11001b8080a41d00124082da30e1cc034403014c000a10347000120802329011d0c8020b1c68c0012670e2800163396cc003e080384b0528408010080457d000420812c0800581003d9880780760f800061248fc002c0800d132074948066080028305a57880465f940c002a0800be9077aa88026020c2400a20800b99012f68801c08000f10800125013b01002c080115f008018801e25e73c00360801b4f0db80080a208009a3001f0480a0ae67bc02e892b6bc00560efb0000ac0409380128,
  0x80f8a10000e8802233609c002a080b71d005af08050245630015c01b6c8012c0802ddf02a4a081c8614570001c0803f0d000a68806c080004f35d5408036038d6c0030734ff4002608016152e11e880048f24a00006c09144001e40000034b9bc8c0c6080b3c50051b4802c0859dc001208000f101207080e808080ab000a8081e808070ff004150820808006b902346080e4a39e480024021270009e188d940012080047f0047908084078368003a08002c503393c803c0800e594208c48014085448b000104808e54889800d808074e70004f8805a03261c00200808687000a6480040c89040008080abbb004a5c808e080024b1016a0806808002f902f770803c0805a4d0146788010080089b00ed18801e04353c000e080015d00c16080d2270944001e082c6830000808066076d5400d60801e0b000a3880ae080443f0297e484be0800af11bd270815407e4680026,
  0x80013320cc70801a0911b40010080010117c33480c608032a7000b7080fc08001250cf468812c080000b080001370800140e008887fb00004081985d37100136080429d01428c8062030f20004602af6c000e08088cf012da880060800617279b24801203d2f8008208000fb102f3c807e08114b9002178804208006530c1d0480120800b7b099ba080500806c97000ec0801e08001eb02e42c82c20800f4d0036008006080572301b3b480309bef14005c01bf44000a3b29c8005c08260f30004d08046080036d62759480268a73e8003c03b9c0005a093762d0000148214952314006c0800d1318e124804424ef24001889d4640070048b1c00740800d8712d39c803a65d9180002b03a4c00160804f2d00e0b8815e247604003a8acca800440801d7b188ed080a002817001280802e1f00232081081a3b900046080b1400249caa34004408e65b50000348246,
  0x1789a4007817c184008408010c930a2848008080015d03eb248412a91a1800800802291006968801225be4400220800acf2a1ef0801a172564002803159c00de0801c3d0125d0809e75e7ac00223dbdb0000e9270bc028caa841c02a019281c00123d72c80050080109309396880227928c400140813a8f000c2c801208225910001e880420800e59000f7c807c08001a500b06480bc080059304fb8c80120803d790006508022080269f072ce48132080300d02209880cc40f890002608008e9366cbc81c6514c6800ecc28a8000a208006470d051480101074cc0014080050b00433480062593a800ba080496300161c82344e86d400ae0803d3300059082b2080106902534c809a061ae800b00506c800100815691000138800608008c3003bc480180800abd02ceec80262a179000760800cfb004b3c801e04c4280026080067f0b5b4c8136,
  0x8140350000f0802c0809e33008ff88010080003508003b30444a9001246c1c4005c05844401383cee3c00280805d6d0004448030439c5c001803c42c015e080f0c500349080a80e04e000120800dab2416ac802813f3bc01580802821007f84839601cab000f608004631fd41c80280803eff0057848024363c8400900a7664002c080c1090013ac8058080035503d4dc809008002bd00ef7c80240800dff050e7480c64aa39000240801aff030b58804e080098f002de48084088dbd10000848074080138b12747480d027921c00481e864c004808008cb2bddfc80260be910001c0847ea300013880140f9d10008408c5ce10000288084061360006a080044f04caac802a080244304ec78800208adb5500002c808e8ee7f80134080025f095a7080c60806fd7000a3c800c0844e6d000134808a08064f1006428801208e78400040814bc00660803ec30036c08042080103903492c800c,
  0x800d2100305c800a08000bf078a50803608082df0104c4800e0803325000ad88010080095f001a88807e08016f700b5a4804a08006f100b82880b2080aa35009fb482120800f4f00101085ee31a36c0052aa5a7000620800fd30010f480480800755002714801c08006cdca397480120800223080024b0162c1001808549410000908012054f2400180846fc9000084804a029bb8002e080605f00033c80060802e39007440801e028bcc000c6f5244004e08000e301b9908012080097100207c80920801fe709ce388006033b440028080f941000dd48018591f6c00065e2270005a19c8b401a6080134300781081320804831008bfc80161fcb6000020f961c002802f2d400060801d3f0f7b0080d818f270019a03db8c03c60808d8500acd081300804b0d0007508012080003b0f608480120366780036044754004208006170173b88032080038b018de4803008020c500153480221d16f00030,
  0x5f278002e0805a77007dac801208b7edd000018800210fbec001c08451db0001bc80f20805d410297288004080269b005e808140080033d302b00802a0804a5d00088485fe080009d02cd90800e083437f00011c802e0801ac9097b4880140801c19011e70803a092031f00002480060311100092167abc0004588f8400b0081779d000134803a08b241b000030806e32c6e40006080269f0006988016072f24001224eb98001a08067df0084d48078863c5c002208003770345f080c00800335013dd0800c97861800140808e8d002870803c64de78000c08002ef0166a080b213f53c00620800161014078806436777000320450ec05800c357c025a0807b190002a8806c080005302c840800a03948c007a0926a8001289b47400ccd665440046080019108002d701ebd1002a1176e4000608003a9015630808c02a148003a087ae9d0001148006d55c88001a,
  0x8316a900006c803e0aec40001e0803c65003f3480040800c5f2005ec80d81c34dc01160801445000b60851616849c00720e87f001f2080247d004274801c09b5140002081e9bb0006d0805a080166d20c7c480780b8edc0078096a9c00b208005e7033c4880082cac280016286cd4001e4a1000003001c320003858bd900010080201b08d810800c069378005c08005930043c0805807e0f00002a02b2400220822d800c008082f9000348800c1895d0008408041bf03f648800608024290e64248018080e2c90024fc802467436404ec080481d02538c818808002d769ae0480820800aab019d28801a08005f31a42d4801604dd7800140800c9502f21080460edabc002603c1280004772d70002008126f700161080400ffdb0000c0800a7b12982880622637c400f00b53dc0082239fd0000210223c0012,
  0xcdb078004a080158f000bec8018080033b41204c802e5892180084051db000200803ffd01e670800a08000ef03639c80120800f29094098807a1423f4006c0804603002bac800c0f0a5400d0264684004423fc2c009028c58c00a6277020007e76bf3c000e080397d000868800c080078d0374b0801810abc000360281fc009c080788b0023e4800408000971205948032080cb35004a30801e080c473003554839c0348ec00fc08024cd065df4801c080319f001704802a0970c800b001e6b800fc0800061036da0805a080144d008dbc80062acfa0004c0805b7900454880cc082dc470005d0804808000ad0668a080122bd48400e00800a670ce2f4803a080002f08002815205a9006e0801147002b0c8064080055d541bcc806608010c9063528802a5e5c24003c08002330a3434802c3560e4002e0801625011d1880300800bcf0e80c8801a08005ab0176cc8048079054001c,
  0x55cbc00c60247f802220c717c01d6086ba7900003881aa09043400040897e3100009c803802a4cc008208000710693488066084c68700017480f8080051bccb21c801c0800a61114abc80560733280004071df0001408069df000718801e05ccfc00660800f590020808156080028705728c80ca080597b00bdc0820458ea08017a1fa124001e080259306f91880200803edb0005c880129ad074006608008f50800925001fb90022081357d002604804a103f00001801a2d0001215e17c0048080396b028c9c80482044fc0028081cf91000774817c10c7ec013e080d9b5002b7882108506880012080703900c1948022082f177000240803c0a8678000c0800b2369927080063671940014080aceb00240480580800611c469ec8074039f8c01de01c0f8036608005cb0495b4807e08409d30002a080021704bc003a0c373800c261de3c0016,
  0x8029d5008158817808001754ff7b880c8032b180054080824500034080ea0801f010317fc81140817333000314803c0802f45003b2c810c0b2bfc012e083853f000058800a080003d185e44801a08377d1000190805487c93800602cdf58010c080890900021082e808004bd085140806e28063400160801efd02c3e8804a066704000a020f70003e2625dc0040080031301437c802416f8b40078c285e4002a08002930067088026080011500d87c804e080577d0036a0800c04ca680078081397b00237880e831303801be0801a510e6f44807832f0fc02dc14c9a4001814e834003c08034ff007bec80ba14084801260805b0f000b9c8030080011b01c2d4801c08013af003bc4801e114e28000808014750022b8800a08000a701a8148050cc5cfc0046080032b08003d101fcc9000c080555b000780806629a51c019a09818000be080428300480c80060800161cb2f38802a,
  0x472da4005a080023943cbc8801c080022d035a908020080006b110710804e0807f3d00d3dc80dc08014a100f954801e56d5a000c2080010711582c802e080035512a4408036052d1c002036fdb400e408180af001a84802823118c0014042b74002e0290e8003c08001070800115027c01001e10fb84005a080a63d004e90800c080560b01d71880140800c83029450803c1000029a55578c04006c288004a17d0340034080001d444f6c803602691001020f1e9c00560838fdd00004080160814c9b000b7c8464ac804c00309cefe4004e0803b1100aeb0801e0800a7b001694803c080faed005bf4801602583000421d571c0066111660003e0720140214080c997000324813e037f800006080485b000354800e080856d003968807e04b3bc002e0804de102190080129ad5ec000807df3c00301c58140006a18ae0003018a000000c,
  0x8025f901cd8c80340809b590003fc806607029000080215c0009602b444000a0800bdd1e3480803c080076104f038808caf7f3000581023c00006169f5c001a08009f5100400800a0800445003ffc80a408041210546ec81ae0801aad06b088810a093a0d700001483ea089c20007e080416b024e84802e08066b900028880060800191080020b06f1bd003c400434000e0800455070ce880d008005f3551328801a5f812c003c097e0bd00001c805a03c4a800160801537055d348072080efc3001db88018109f6800de08075eb018bdc8084088434002085183c00240800ad934a6d480120df6e800b41f22b0000a2336dc018008089f500096c803857d36c00a20800cf10ecab88016260cc40026080049308005ab008891002808001f308b7408018050c1000cc02f2f800960807a0500510c800208007f70031d8803a4f2834003207a4b004b6080045d005a748114,
  0x9540d300000c80260808777000668801c019a1000981000025085fc08046080745d011bd48054080036d0e2974804408001f30071e48076249ac8002624f50c00ca08001250605b8836e040dec01441efd6c0010080a41d00093c8006080e0e30015488024080394d007260806805233001fe0800bb70b9a048078288364001c080049d435714800c0eaef40096080010f218c8880d808000c5080011b01aa19402a0ca074004817fe2c003893c614003408000fb70da8480147def340034092fb8900000c803c100004932343c807229f2b00048080151f0021c0800808002a10172908046560a0c0018228f840056089e0e90000b8839c09054d3000010806408298130000a880420803b1b000e34837aa26eb0017208000f108001150136ed00320802e3903bbd8801e0514f40036080045d00c0a0801e080f2bd004cfc807e080430f00227880160820545000b7c8002080e3ff000a1880820802e250004d48038,
  0x813f55000344804c040d94000c08000b301d6c480020808cf3006ea880460800c77005b14802c075304001e080fa430006f880c008020ff00075880fa081b179001a04826c01e1cc001e0802ba5019550802a586714006601ebb000040800407159678800e25177c002e08001e7008f1080741a18180072045f7c002808003d100540c800e08012d110faa8803a08553f900003c806c08002dd027804805008789d900007c83182ef0f40174090b90b00001c80460d981800301325b8004e080118d000d74801a178858001e09336b700001c80280adbbc00360690c000140800161174338800a0a96ac700000c811a2c03d00096080015b02583c80e4030dec0164085fcab00002c81b6037a9801ea0c453c001208000c17505d080142bf688020a66f11c003a5af780009e080260f000d9c805208032f3000d208134080006509fc8880040807267000450801e,
  0x27040007808592330000d080780f86200040080038f00a560802a01be940014637d44001201bc400012080298700a49c802a02ba0800b4080009d02ae60802408000bf08004bd025e090028080821f00fb28820c0802f4b0471b080480806f8f00c560859a80b55c0084080013701f70c80124ac3c0000496f2b8000c0d09e0001a32062c00344bea0c00240803cbf000abc8054080d5310002ac80080808d5f004754803a08701a100015080183fbbe0001e4a1f5400080719e400ca080e6e3000c0080bc080042d0d89c8809a5829840006080aae9003d68803eb96d04000a5f5038000c0800259009960800e080356f000b3c811808028ed00204c81640801e130593cc806a080017f080063d00a57902ee08002f9013bb480840802e03039b1c80141c3cf4004e0e1550004008098c9004950828e34f284003e2ad2f8006601a134006a080095f0027788056,
  0x5b03c004e08648130000c88004100004f08000c502d3f100080802f270008e08010110700006008001cd08002dd00f241001e0da33400560267c8003c1d61e0000a7d5f8c006e0203f0003c0800fef00a8e8800c08029470b486080645d8d180044080006d068510800c0e82c8005a080035f05a01c800604e80800340a2b700012086c8e90000cc805c0d1164001e4ea3180034084ab4f00009080381106e0001e2b90ac00886d5fe4003c039b64024c06567c069c08003e50105e4801a080092f002648801c080c51d0002a08092b525a4001808051a10004dc8064080358f0008c48024081aa8f0001ec8012080021d014e98800c08091bd00ad40804408028f700c7a88060089e4950000e880640800683106110800e0802fa5001bd48012080380504b9108058519540004a08010850770bc801c4a16cc00bc60c4f4000c0801b55004f4c800c0830d9700028c8006,
  0x6ea24400dcbd19ec00660800283017658801e0243e4000c14f1b4001406346c0012055a08000cbd5f90006401a4a8001a0fffdc001223fb10000c08145cf002cd88022080384101722c803804b26c00340a3980700000c8032080022d00d208803c080366100c6a0801e02a31c004208000a708000bf03586101240408a803de081b38900012c83e00807e61003d0c804c081761d00032480420831c000d2080e1c100474c80308c232c000270a60800220dd91c001a0ea140000a103dac00bc05ae6c00420521b0000c0809c35000c0880c0022598002e0800089021dbc811a080c1190043f8800221a5a4001e10abb800300289d8003a08005ab00285c8002045650001e080f0cb0004c4803a496140014a0806f79004494809208119a500015886e82a6c180024080e5cf003ab08002096f64000c,
  0x98379d00001480660686e000240a69a80018591788005208156830001ec801e0b6e380012080013900c00c809603c55800b60812f3100028481f87c034c005e080031300e8e08024080a5dd0003188036ce2044005003ad140148080009508000a74d367d00840800d0f0b48048042080113907677080240ad0b8006e0a71f4026a4a2c28005a24b70400e408029a705b52c803a080e8eb001a2880320e1b5c00520800049111c00800c130d2800260804b07001ff4804608211870002d0801e08005fb003cb4800c0800b290264cc805a08044a50003d8806c08003ad0e54708080080a2790015508016080010f02baac80080cc05c00100972e40008083c05900016c801c0808f3f00fb04801408033250017d48004080392500168c807802f0c402400801a870057e483b60811999000c80829e0f201c00c680c62800060a7d6c0008080406d05299c800a081810d0000a8809e,
  0x80b4670023bc817a9676f0000a9d31ac001a2eb4a800283caab8000c08037a906a0e08068080080f40409080600829737000af0801c080044f022d28803c08012fd04eba0800608003010f4404805a29ef2000241ffba800e00804e0b003fb884ba0851ded0002c4809cb5ded401e8081333d00012480900800e5704124c80120807d3f007e68804e05a64c000a08082b50005e8800e01996400100800209ca322480209e389c0052698ad801920808c3900e6ac8038080105101ce1c8070080059901a10c80660800d031ee56880c609fa77700000c80262e83d000460b26ec000883326c004c03893400420800af30cffa88008131338005270f92c002a957b7000260800281043b5c8012153040001808ce57f000070801e61bdac002e03094802965fcb34012c0800935041c6c82a00564f4003a080017f1737c08084080008901def88026,
  0x8006490141cc8122080841300165884d8080253d0008e880904a50680012283ecc0098080041b00da2480220886e15000030802a082ecb700038480680b83ac001e08026050195d08024bcaa48000408004eb023520806866fc700064a1e1e8005a0825bdf000144803204ddd0002408002e701ea58802e01fb6c022e080fe03000150807408044090195f880240801ecb01f0408016080132d001ecc80506f39740058088c0e900012c800803d1b400060353c8005408008bf034c00807808243cd000a1080ac08000f10125e88120080125306cc1881740800097185f10813405c258020e08002dd1536cc80380801d711705ac80c6c95c300072080014b0f2e64803008022b7000b54801608009a998f0a0800608030e50029dc802c1b85840024080259d08411c80d625b28800200803ae5005d68805e080159119e33c802c0d58ec01fc08bd1c002cb929dc00369c8e5800ba,
  0x8005270330c88004078570001e084da9b00008480a803753c007808d41400e408009c701914c801e04b7b00002080151f2f501c801625f50000302bf7a0006e0800c9d0200448040080003b3a95fc810208022630014408002080a23100122c8064045774009601cfc80044080014b854b4080b44aab48008208013ed0ed5048002060bf0003608004bd0440bc80700801f67057d1480200800f0d0361ac801c0ce4b4000e04a570004005d45002340804751003198815685bbc4009608c490039803298001b65fa41c002e03af68005603e45c0006080076d0028008028260610009008023d50015f08012080be7f000c8480cec787900004080080f07c75880060f80dc004a0806b410027c8802408019fd0062e0801e07c8c4005e080254b0369d8812e082b03300025480241b056c00460800a57067908800e04d1a40010,
  0x80201b01f638807e08013870090cc8002082e2370000c8800c234b80002808010c101d9d080c067fd1000e0a6655000722a12a4000c022ea4006a081e9d700096080800e162000160804b6d01d394802a0819e230002a0800208001751dda0480460405900024043878000209b2c400660274b8002e081e38f000f3c800c0800f53004584806e0800b7b8f844880284d0658000c41004004b63bccac0260080438b041504800608086a7001948801e081190b0001dc801e08923b30000d0801206d3dc001208ab39d000028805a0270740058080006d08ea64c10e088b78005608014bd00117481a2080055d03dc68803808019930b2648803c080016f0b4470804c030a6800084f17b8003c0800139080017f0a871100160818b530002dc801471f99c00280801c33002a3c80602cdabc00de080025901ab50807408049b50003f885a008137e7000508815008000654a54d88018,
  0x7bb7400400801bef02fd5480600cd10400a4080a4cb006e248042556a6800040801d89079290801808001e7079ec0803c0803a51001ae8802c080161900db7080340208f80014080326b0204a080b80228f0006e3a0c94011e08003c700c9a880ae12932401860885ebf00015082cc0801c4f0012f8804e021f74004c080594d000b348018229af400b40800067023ebc801208000e539f288802a03450c00e468667c000208010a303de6880a07aca78003c08253f700045080ba0745d400c80800119016204805a08066e3008c988078986308000645f17c00180816d350005fc804c04c95c00380aa80c001809b7f4005810001a500a82480960801e250019988584a5f490004601bd7400087183cc00a8080359b00d46c802a1db1b00024080119b005a58801082069800600800be90052088014056e00000c080ae9b0004188028,
  0x6a470003008001b100eeb082120800515005e0c82560800745102fc08032080013908007510103c500301b0a84001819406c009c0802a4f0081bc801e2b2598007808002ef1c6e08805e080170f0f1dac80920804a5d000ec8803c085e02d0000d0801602987400186a56b4006c398cac00623460e8001c0828c4b000060800692e3ec006019cf4400680826c1d0000ec817a078df000520804a8100492c807e1000007501bd0c3d4080018527ce788012080368f00052c80289d4afc00f6080061f00d9c8813e0be1340122103298000c080f0d90004d0800408005bf4ae96880240800bcb002700803808000492e4b90801e8eb2b40018080bd5f00abbc8096082cbf900095880040800427004d10805408010f319f54880ce09736db00002c805e524d3001f408042290215d8801e08003d70c305c8028087facf00014480ba08021130f50b880ec0800071080020b0265d102520fecfc003c556dcc0048,
  0x78daf8016e0800ce3019ce4814802c3f401b808005d50e06fc810e080033504f9a080720803419009334806a921258002408000ef03a5608074244618009608028f700105480580800d690193bc80180f7a4c0032081f5790001888100166cf80018063618004208026b300282c803e10000132dd778809a080045d5b9cec807808002d740b69c824830c764012609f9df50000088046045ad4010e087f9000a808001910800455027ba1000e6332b400060800f1700548880543cf25000900803f4101afb0808802cd6003ba08004bd00dd94802a0e3aa8001eb0bf44000c08004070aee4c800861306400220800e5900567080bc0812eb1000ae8803c0a1a80000c4f89880036080078b0b365c8018080b11f000a6c8042080288100cc2880460804e950006fc830e080722500302081248f6b08012e0b4b74001c060894000802006c001238c2d00010,
  0x80017b0141f080245fde58005c15ae100046080008909edb48084083157d00077480da4321b8001e69b15c001c0800151080020b010465000821eb6403760803a2b000d3880f81325f8000c080931f000530814a07e704016c080490300582c800e0200380016081170500303c80380801bbf00a6cc800a29d3a80012080047f00660c8230080903100040c8052a97a900072080110b1907f480066329a0001208008291ee7b4804202380800624b7edc00be080010f06f708808c08002ab08003550072a10198080f91d003610814e2a135c024e0801a6b00b098808203e3f400440800a7b010f6c80280801d3f002f3480082cdb0c0030136e5c002e1cd3d000740800acf00e3a8802207e87c0054346914002a05ec68001e14da5c000e080011b1d3bf0801e08011d73b477c800408006fb0072e4808408002950a986c802c230084007603780000d4,
  0x22fe00060038520000608000bf08000df01476d00300800cf7096a2c81460801849000ec88006958ef4000c07a21c003a0822a270000f0825208053ab0003b482ae08016a904a33080dc08152ef0003488080080025108003fb00c84900b808005d1421e78813e080089b929fdc800c080ee81001e0c80021ad610000a08207d1000534800e0531a0002a08008db00b66c8034080bb1f0073bc80b00800bfb67237480460255d800ba0a0fd400620800abd0d2800808a044fd400b4080069d00238c811a0a43ead00001080c6080a3090004248274049e9c001a0804061001768801c08007cf0129f0804830f42000120f6444026c0db01c012a04e570002a0807b770002f48038080042500393480040802b9900c2ac8024023b8c001a080607901649880b260885c010408afcdb00001c802a05d1e80100067098006e0803e81041bcc812608c399b00002080ea0800ed100649480280369540006,
  0x32b1240064080502902e7dc801a0800281005dd0802208000e929cc34802690b320000c080534b026d98803a08003b905391c80ae0817a8f00076880380eaf88008209351c005c07a77c014a58524803f00804fcf00c1e8801e05972c003a4a7c78001e0a3017d00000c80180805cd10006e48030080118101011c800e08004c7005d8080181289300088022a400014020518007c23b620003811f47003c40225480054d3998000122f8adc000e867c40004608000d306bfc480060800c5f01f518803027a368002408004bd0d620080300801525001e60801a0801b4101089480d2080854b003ad882f202fb740002080021d080026b03a5a100309ce08000300801d8701df60811a0af0c4001c3bbf8c001e08004d5c66fd8807208024df00183c8042080000d12543080c8061a80014a0a061a70000148016080368b0072c0812e0803127054c5c8022,
  0x800db7010a6880a2080f599002d1c802a080007116e20080460800fd900267c801e074598006008014e72af73880328af124003602795801d401a00000169f4a1c04b008113ef0001d4809208003ad006c70808e0800557177d8c801a0c8c0000165816dc00360829b87000138801e081bf4006008bd94004e0800551015570800e0260a40028c5dd8c001208001a5398640800206c4b400a2b72228005401d5d000100820539000210803008006ad006c3080023caccc0078080038f004424807208f1e800409a9668005c0821c000060801349002ef4806c122f240022080060709a788800c08000df01b480803c0800925baed1880e6d6b22c00b4350a8c02f2c3b550010a091f5f100002c803a083adf50000488078087ffe5000138804e0800061080007f11081500261258f0005e080035b080058f00552d039e080079d0382d88004080026b0438908032,
  0x4ea280001801a0f0000c080b0bf001b088030080bf870001288042080109300307480100f003c0062080074f004d9080cc080266902c758829240d36402d8960ca400820801b6b00e700808c162cc80216080022300b8ac80462fa0f000620fbe64000409cb84700000c800609e2c80008080283d000cc8802a8042240036038878004c0800511003cf0804a7b2af4000a693c48000608000c5162a74802a0800eef0438488002080023314ca74801e4a4e68004026c718008c01a8d001a408401e3000038817e0d32fc049e06e970002a9fa8fc00328a3c08005e0334a4003c08000e501f9d4806008005170092c480ba100001f986d908032080038b28ccc481380800a7f0d432c800a080007108000e908a97900660801da50dc6748014240e84000408012df00fda48014080065504e2fc8006086c98003a0a6aac000c0800aed001704801a,
  0x45ef0002808000bf08000e5280d41000c023298004e082413100018c80ce0fdf30004808050a1003b60800a08006d301539c808c080ec6f0002bc83d8055894025614035800de056d3c000603c69000500c77900022080999100048c809e080af2700151080340807ce5000408803004d0b8000c0831cc10007b080860a955c002426873c009c080001f56afa480480800cfb3637f480f608bd48003408007ed7789e0800cba4d88000613443c001e27bc40000208071ad0061e4803c060d9c002a0750b0005a01a94400dc08003050a8f3c83721730a00270080015d064bc081f81b4fb0003e02dafc00429773900054054bd8001c080064900909080d27f79f400a808010e70777cc80260800ffb1cdc90803c08001e70d7ff8800a08019fd005bd4802a01f3b0002c3e1628000608006f7287b84801808033c1001094801e,
  0xb888400006083b18b000654800806560c003608072190019e880e802557800140359c0004008006cd03fb4080660818325000834806208021a1004750805201d484005a953c88006e3db83c007204325800063116cc004e06eab0006a092fc4005408005818064cc800c0801ba71011fc803c49efe4002a0802af1040110809808009ef00cb6080b80801c4b00165080fc080e23d000348803c0800d5505370080080801237029150805408016550dec68803a062bec001e0802fcf0046c880a42a4f10007c0916bd50000188032080082301531c87840810b4002608001bb283160801208006bb189484803c034d5c0006019a1800460812dd300057c80122248f8000827daf8005a9fdc24002a1dd3d0001c0800083080014b0f63d900320803f67012ebc80161048c8003e030464001e0801a050d0af080d808000ef05e60080fa398ab4003e,
  0x805bf300135c80300998e0f00002480840eff04001a8924c0005808019b5068c1080fc1bedd800c0080430f03eda88050080a3a50002c88178080735b005ef8801408004ff5fb76080825f6d3c013a3d90a803fc0801a2f006610816601ff2c009e61b118001604644c00140800869257f748054819a3c001e1499b0002804c1a0001a08bc18f00008c809a0804b25013f98805a08047a500036c801a08000e30b1350800a1f7c64004801e1d4002402fcac00240ce28c001a0803f3700228880360806d2b002fcc80540883d2b00001c80340d81bc003c080042d080052900d3a50012080071f4006b0801e561cfc004210803004a60806ac1016a84808a443dd0038408068390065a880600800fe9003338806a55dc7c001e102a08003609726df00002480185beb4c003007452c00200806db100020c801e08006530045a0803a08036110056048036,
  0x80022d080041b00e0f101f00ffff0008408002bd0a2138801a08002ef02e75480540807d75005bdc80be03bc100020037270006ca3b518006608008cb00f4ac800a080013703433880180800481003948800c44e710002c02d908006a08001d3030b4c80541843bc00440804d6b01681c80120800ef969c67080ac080026b006ca8808c0811221003d60803008001150dbc4083e808000a70816f0801838c94000441f9c4800ac1a532003840805a5b0083288030080166905e338803e20936c002408029ab02cdbc802a052820001c624dc8001e02b5fc000c8f895c000204c7b0001c0800a39017d4880aa16cc84008208001f701974080080809a4b00023081360802ccb01bc24806e080014b66bd6880300800be124c6f883d008023a70db198800e080ae4d001dbc801e1501f0002a0800d690104b48016080281f00e8b08062080041b003fd4801e0949d000700307b0002a,
  0x80082100a1b8803208001df0c8384805410d1a401bc0812b230004dc8072753220011a07de6c01b60800b1b00ba8080122b7dd4000c1ea484006a08005d125a430800c08266b3000078803027d60800540800fad026eb0801e0a48f8700000c80380800e4b00179c80485401dc005208005db006330801414d6f801680463b8039408000970d3e9080500a0b70000a0332c40006080009d0b07908006081223900210c80140805a110009c480702e99bc00d2af73e80224c863b000b8169260019a08525a1000034806c0df544001297e7d0002204530c004401d20c00108d6bc4002a2c09700018080043f05e08080b40800b23003078800e080156b002d1c804208068bd000ae8802e13d01c00500801795013eac80165a621000e46dd8c800300804d1b0006d88086331a9c02f40815daf00022481420801591001ef081d0,
  0x6614000061e5df40004080503f038424803c02084400600803103000c5480060803b530245e880240802669019aa08014046f78003a084aec007808099c700a4f4802007ee1400460807e710007f88134064ea001e4080222107c5a8809c0800347098e20806e080211300e7dc80460bce6802f00800907313d7880344115d0002a08002c514c8a480420804ecd0017e8800e1b6d940012080a22f002818804e214db4016045c90c02580885d6900002480020742a8001802d748002e080095501385480181865ac00900328ec001a022028002408026d50011b0802808204e90001208074200378001e080a93900035c801808021970043ac80ba456c0800640806d4f001590803601e18c004e080013302f5c880b00e95a800101c86d800ae089bae5000024810a081731b00024881c002c5f800140800f4d171350805207884c0042,
  0x52d780076083dde90005f4800e0495500010277650003e08006fb18c8248054080013d0892b4807608005c90a3b00800c498f78005a6abec4004208003d7126ab080fc08101bf000c48804801e3a80128349e280282080aec500075482a608010e7076f48810209cd8401500345c400a013794c00060806929000528801207b114001e0811a250000d8802a0800757b7b574800c080026b6e3334801e01b330006008005bf08005f30033310006080da0f000114800ec84f08002408009890324208022444a14008c080403100103c801805c36c001008006bb0024248060030e34001e080753b001b48801e59aa44004a080013700d74880400b3c280048081a05f001cc8800e0800e59003cbc82d611129003665ceaec019e0800fbb429d88800a56907c000e180ae8012a30fb4c001802e1dc00140804e37000824808a15ec78012c,
  0x80fd5500024480787e46f4012c0802653003c8c806432571c00e01b1a6c010809451401c8080346900649c800402ffac007e08001750800257016411002cb9d308006408000890a7190801808000bf0308a080da0801e2f00c3dc801c01ddb4001a1a9d40010c0814bf3001c0880fc081888d001c5080240800cc7482538830e32c324004e081358900037080160800445007f5c81ac244f64012ad6a20800cc08002b306ef408080027c4001660800565051c3c801e24a7880024cacc50003208010f3002fa480180800fb3232d2c8034080052f00936c8014023654005427ea6401080489ac01b40bf55c0036080055700a2c0802a0800107a211c4801236a458000c080032b004dd0800806aba000180800281020cf0860c7a604800964bcbd40016276180013e080151f0b1b348036080307d013ae88014081c579001390806c080438b0008188030,
  0x8000d308003f1037c6100b80274b000ae6a42a4009e08006cd0d4a58808201bfe4004a080e8a5000100801c029b380032646d440070229adc005a056550006c02bd88019808000ef04b708807aa27b5c009402405400cc08014e31092fc83e4080609d001b6c8020308924002808001df671a54803222fe28000c0800c61208e408006080125f00139c8018060d7c00247c8b0c012a0c859802306c12c80022080089b00ed0c80080801327006c5c805a081616500280080ac0801efd006168819262706c00cc03a92c003c17b5fc00680800af10061b48066080090518d0188090084abab0003b8802a080037317c62c80220804f2d017e20804408023ad003538801093b8080068082573f0000e880d808001f700b818804208002ab08006d3005535017808034c900774c804a503c90008a042cec0096080684b006910800a3ccf9c0012080fa9900016880aa,
  0x13fa2c00120801d750ed7608030cf4c00002e0800d3d04d3348026080357b027938802e087a4400427319e8022208069010082148584080004708005b3046e8d0066081d1310001a0803a08013870059ac805c08177e90015c48036080340f00a408809c08027c505a89080180c5ae000100802209080dc08024080003d048378805008074ab00ba68803a2e956c002c080029501055c807001f0140078080364f00b5748012194a48001a0801867002ca4803408003130318e48068082035d0001c4806408002399014f4804e01e4f8001a0b2b5c002e503b98002c0800b2d779d2082465e0a7400480802ccf02ff0c8010080157f1494cc8596b41bc800220800c2500681c803c08008a50036cc803835eb74001009d17ab00000c800832654c001c08041cb00eed480540800053080018522ed45014a080194500a7b88014080649f001480801209745c001e7ff5e0003a0ac56c004e080002f0fbd308038,
  0x5fdbc02100805e2d000d6c808289b758002a080062b00276c815c16ab2c002a08003df1c0c6880060800d2d0047f480183b76cc0036080017b535e60805c080cbd5000c5880fa080e327001734804a0802221147320801803e1b000480c3fa0010c08005510061c88002034274008e080060d01b76881ac08007eb00497080c60800685053f748070080022d21e88c80b60800f4f0024f8804c0804223014a6080600800b9b3d6c20818630969c005611e29801c0034bd8001a2cc44c00820800233947790800e08003fb07f4148006d1705800120809acf00d2ec806a0858d35000090805a08003e50052d4809008004090054cc806203923803b46da0f0008e24938400260a9a78002a080353b002a1c80b20dbe10001428fa380004cbe2c000240800373008298802c878c2000ac01f938000e0819063001abc801808069b500547c800a081e880032,
  0x1b3e400322a8e280036100002b0dea84804e0803bd700cee0800c030898000c080081501d570804203cd84023e0802353003f30821602f514000e080864d0128f8800c0801085002810800a11559c00080801669015364803a080ae9d007a588044131590006608000590800191031575003607d5a800f67795ac00640801d71086664814008007bb00805c8054075bec002e080045d0083408014945458007c5858a0002c08535d30001a88070115968004e2d4854003808020e30427e480c403c30c00260aa69804aa04b0d400c010c2a4003c098dcb700001c803a0815aab0020888066088a0f100006c801208009a92e4cb8803008002bd3a5e58800e0832bcd00016480820375d8006e080332b0015d480300803ea10155d480100811507002f4c82165d4110001405195800300d56880004c6f9c0004a08082b10146d4806a77fa7800e6,
  0x84ca7b00030084046859e8001804d2480046080562f002e14803801bbfc0022440b08004208047050056f4801e0805bd500502880026bdcac00420801f9111f540804608618e300024c807a02ecc0003002a0a000ac08012b5013308801408000a31347a080223c83dc006808032d104db64801008206950005048060359184010e080179f2359b0828a8126bc02a6772850000601ae8400f60aee4800ae0808963005e1c80cc06439c000c080018542cafc801e080080501e550801c0801c3d0536b88006081505f000714801417c464005801ff8c0012080003d08002c5217d710036116244004e1b859800d487d9400268080028d395670802063e5100034038c5800540b4420017408021c703d158804e08032f9004c74826408013f318b9c4812c0338c400c60800c250039f0806002f610001806f000002c080025f858848802e,
  0x7cf7f4006c086d50d000054801a080376102a20080060800bcb001cac80760915123000018807a064fb4000c08006118248ac8042b215e80006081c135001d4480040800b2d0182c480140deaf4002a0fdef8002a08025ab0085e4806c080415901ec1c8004080399100071480120302d000080750800036080402b052da48166080018500a1e8814a080102507bd8c8006029e980068080127d00753880307f14f8001c080f0a3001ec0806001c080001a080031d004e3480840800a2112259c821008000613b9a34826a08077710003d080c40800139080029501b4390008094f78001c085980002c09c2c8000a0800a131e947480180419dc001a0802a9d01c5d080180800301013e8080fc0300e8001c070a10003c046a5800a40567d00010080005908001bb3eded100180818683001140804e0c5d3c003c08001258b8bac81922166a8008c080b9cb0001d081ea080159b037efc810e,
  0x2276403ea037f9800aa0872f53000134803608118c700051880040800cbb197f70801212f4bc005c1db1740030080017f05911480661cdf4800e401ea0002020268ec00b008000ad078f1480d203fef800a208008dd00b69c800c08004fd00ca54800a08fbf80014083e8db0001608010080005308000714464c1004a02c08c00a608007bb1d98e0801e08034550151bc80a20f0a2001d6080581500def481cc080114500471c808a4945f80008029678000408006b901c770803c08037a901495880260800049080011946ff65003c02838400183f4ab400a80801b6b0284fc808e080312103fca880cc080078b02280080f008018a705b0208186413b2c014a025380002a0317040002067fd8002a03c2a40022080368f0062108014080c96b0027f8801841e86800120815dd90000dc8048080775f00577480ca08074dd003690844608019990008a48022758d60008a,
  0x852499000034845408000bf238f5c81f2080153700b1d88074435320001085a340000c01d77800140a5100003c080009508003d1030e79003408005773352e08072080064117cf7c806608003a1034350802c08003c7005c7880243f59300028080011b01c980800e0bacacf0000048076088159b000048805c031040004208f4651000014801808065ff001a0c80240816711001c34807808018b3001b94804e0800827010e68805a48679c004208000e9032c0080762d83ac01dc080e57500025c827019e20c00880801a89002ff48024080006108002ef02c455000e080274d049648801808bfd07000038807008003593646c880300904c8007808003711811888002082c72b0007cc8018be3954000408043eb001c2c801a08e1d8700003881aa9474d400a808002bd08004c100c79500240801c8b02d34c8046080013d011640802c0296d8008808109c90022f8826c08005bf00808080700800a67008520805408024d70094c8808a080019906294c803c,
  0x6958d4007247c65801a00804c55022588864268e4cc003414f304006208003fd028408800c08014e3000fd0807608008e904236c801208001152ad140805a02ced4001e0805071005550803008002a5013170806667d96400a228b1e00048023df0006008004e161ca10800e080177b1c105480180800be116f73c80720b9860007e08cf54005e082dba70006d8807e0806c5501506c800e0802c93009250802a084e14300019c80cc0592dc02145a6d74014a2800003d776e88314100006706d840815603d0cc0078927e6c00160801b7306a9f8802abb2fcc002c08034c90009f4800a536d48002c0803d03004b20801e08046010006ac801c0801c4f0056f4808c16c40c00461b505800120800c950035f480540838c95000144801408105a1000b848076080019908001eb00a579000c08010c907f6508020080dea70004908042080008b06025c8028080074f002f1c8012c3355802a2,
  0x80e2fd000c50802836cc600018080067f01e45080121cb024006c149f3400020800655006770807008000ef1dfbb08012080109d01f02c80120800dc9008658808c08012fd0aabd0802208036af0041ac8024080ced700165c80aa080004f07f010809c0802c81007a48811e080094f00adac81ee06fec00006080a49b00097480780800aa9008e94808413ff1c00281346ac000c095135d00000c801e314718000e0802dd3006b84807008006df27996c80120808dc5012528806e0801d87001f0c86042009ac0020468674004028f3440018540f54003808008e1264c048040379dc40042035670005a08019ab079aac800808002e3056c14804808adac00960800283014170810008001250424508050080074b1e9830806608001510669dc802e0d3908003609b308500000c80020808d5f004d48809034f3d8004001c1e80014be0f900010086c2b30000308002080035b1d077c8028,
  0x800a49008d88801203f17c002a080153726000081dab3489c00180c8ee4002a08010930042388004afb3c0002a08015f707b0fc804ea87350003208314bf00011c8072b02648006008010b100347880b41b28a00144023ae800dc080415900d9e08030131dc00030238860005c080259f0027388004080006d0800115037c21001e166ca40030080303703da948294080009d0384fc839624879000c82544a000460c02c4002c176264007e83fcc0003c0803ed7025d7881720802afb0022ec808602e768001e08018df14ac7c8012080026b00e488808e08258850003548026080123142361080520800d4f004944803808000e901c28c801c9e03ac001e0803ee7010b188006080539f000684801a0878cbf000028808e0209dc015e0801f0d003a9082dc8906c800040800ffd06a650805002ac70016208016190057d4827608007eb33f16080ac1b5388002c,
  0x800b1b09749880460817e4f000cfc8072080134518295880ea40d6dc01d408003a111295c8012080ddcb000b58800e08f7ec002e626430000e080013d00c6bc801c8e6b9c00aa080c1bd000a78803608002dd080036d009825007208051cb0090088010080b80f0071588014080249b00b2d0801e0804bcb00ad14805a080044f16322080f602e16c02921b2370012e08014b101052c8004033cb40018087c7890000cc800e20a5e000962b3e3400603262b4002a08001670aae6080d608022870d64dc804208086a500069081680803a510014a0822808007610e625080500800e6b0018d0803a08046430053ac80f24148d800702b0c08000e0ba2295000004805208053990052f8801e5b746c000232bf28003c08000671ac240803c1aa8c8000608041cb00d8bc801801fae4007e080097702d350802808004c1171cc0808c680ac800660b098c001608002410e4c3083cc08075a10007988050,
  0x8170e9000494821c5ba204019008285f7000b9480380800727003424800608011ab05a99880106924180050aa43f8016c0232200012053334000208009a3106f18803a347fdc017a0802bf30069f0818008000b50191108014084c7e900005880b2080139f0101c48102080155f0c2880801e080468d0087b48012533160000eb48bfc0046080018d08001990cdbd900b008043eb0019d8804208069c5022174802e081dc8d0000788068097e68001808004eb0388b88004063e1000b001cdf000280800a3d002880800e080023903353c808a22ec50001e0800199d02e2482aa0800a13004a408014080003d0727e883fc0327e00094080010707cb788054080079d0994b080060829f570000b480860800e2f0154d880d6080e171001d348020080293f001b4480960801b4f00d660800a080017b617d6c80125f7df8002c1a7770004814648000060800c950143fc801820a17c007e19e9e80018,
  0x800a610089f48098080b69f00032c80ba0870a830000c88030052b68008208be561000054805401b75c00122778d80014080312d000640809a08c32f9000024800e237b5003900805f950075d0809a08b3db300002480300800a8b007a0480aa1805080034cbda8000a402a0e8030408001512b9ad0803608000ef04544480061a3178000c08000bf080024b02da2100200e73e0006c281eb8002aadd47c004e080c623002848809c080014b1e1ba0806408cf88000c3e3280003208000e50348dc80046ed564002601b0b8007e08008e1493864802a083fe050000c881c008009ef446208810a080045d08317481783f3054000828429c00640833e9300024c8014037f24014208014d5003930807a1920a4001c03f17400c00a98fc00aa135490017e4b9a5c005421f5c400180800679c73b6c80440829c270003ac80360800be9286678804e,
  0xcdb60007e0802db300e9ac80480370d400020800355099d308004080029500a068801849f7b800080800c89672cf880300801e4f06635881620804297007afc846208b96001b62854fc002408000fb080015d2b15850004047c1c0030949b8400201970a4003c087f7090000c480280d58dc001e080017500a80080022f7e6c00100801b73013f748054080ab0d00b6f480300eac6c00d2052a1000122a88d4008c08084650003d4807c0c3cb4002408000c55ad3a48078080008908002cf0d4c4d006c053ba40078080f5c9000c0c802a080d171001338800c080111506105080320809445000e44803a08c6b8004a037ad405681d253c00e00803edb028d148006496bf8005208005db0035ac80969b9da8005a080051b132f5480129d66200048080687100e970808a080074535ac8480200461a4002808006cd4abd34800803b4ec01000803577002fc48030,
  0x8003f501e40080f641cf5403880800d010dd13c804a08032b704fe508010080273704f2f08014820fa80022080058f0768b48002080032b0f71e0803c08652790000e8803a057414005a08003471de740804808017a5006e10800e01e98c003c095c17f00002c8036080019100f110803408006cd0c62e881582eb1a8000a0801ad505e8fc803e0dcb6800e40800a39207bc08090319ae000060d50f4002810041c00420800bb90024c0801e05f5ec00180aa784005c080059903b0ec8094080044f5b5d14804a1bfe20021008084000344190b800022b295c0028084575d000234805a16b810007208017e10532d482a20800b9900348881a20800b474ed0a4802608b91e300003880fc080421f00046082160264140046080010708dfa880360807a690006e480180bbd34004e0802a8b01d790803693de5400740803e09003f5c80160bceb00042136e540006,
  0x56316c00260800a6f30bf80817e0821e8d0008dc830008024190032f48110488fcc00781e2bcc000410448400020800bcf005578804008001752183b8803608329bd00009c80ae080146b1b912080080cbe30005a022bdc008a0812be9000818800a08000a712b3648014b2af14000a0dc3f800aa134e540114dab9b400ba08003e5012638806c08303a30003d080061dc5dc0072052c40000a08009f7010c1480500877c3f0001648022080017f0145f8806c0801e0712999080c80803091012ca080c0032c20011e080568f0003e480360a0248004808654970001c8807809cd4f7000018809208037d506537480222600d00006aa84940026080015d080026505172900163ea15c0108080031d06cd44836e08004c7038d20809c37e3e800160800305004fec813e0836965000480802a94fdf40050080c88d0037dc803608003b9110660801c08000470506e880148fc2400060,
  0x8017c9002f28804408001fd08002950335e1001e394d74001c08003fb21ccb4803e08f43c900005080a808153b90008e0800c033068006c0801885004ff0807e08011a50032ec810c0808ba3009c848020ba400c004e080052901d3008046080608501056c80322cd9b00016080109d00246c804402c1a4008e080678100054080d208002930062c48042abb5f801f802db8800080801517000c28804208038cf0014e4803416fddc05160e8b00016408012730a61388028080795d00088880920801003004f3480068215b80004070e3000442907b8002a0806073006f74807e0801ec5000c0880300c464800220cbb5c0062035930000c080137b2747f8800608000a72fb85c802e21fbd0003201e824000a080127d08c4a8804ad32dc4007e0800f67009878801e3c12bc00541b35e40004080cca300780c82f4023784000e080f2270028d880120801ecb0ae1b48004,
  0x84915d0002408008082115700007080120208dc003408000a3080023b02726540448e45040094082e83b0000e4834208000ef080015d1cd191001a0806e89005efc809a0803d0d0006a882be08011150171cc81da01f4e8003256efc4000409b34c003e0238f00012080029303afe4807e2162b0002a0800a810020bc800acf42480098087c223000038800c0801387013c60803007c7c0007802b8d0001e04882400420dd330002208002e303042c8044080019131b76c800c990a94003c080562f00eabc801208001cd07963080520ea7ec0002216388001208016db10f71480160800713004c088060027a3800120946bc0014048754001e85d35000066be444001c1caed4018c06bb7402b2023310017c08008cb003008801008003130dd028801a039cec00d6080041b03eef882880800aab00373880ce0c198ff00000480180801999001354800a,
  0x8018d90014c880040800853013f20804201988400020b2a380028cc1368003e15596c0004080229f09663c805a1c0470004a080e3fb0029448102080041901fb5880d0087148b00004880b60903a7500001481f20ef8d802140df020024e05170c006608005f303c7b8801237e4fc003c22946c000a0800175629aa8802a0800425005b8c803e0c15380046080092b0018fc805417a9b40014080eae50003dc80f408005653ea45c804e17ab88003635475c000e08007ed083110804c156b88001e505b3c02580805beb00126c811c08087350006dc80dec45d88007603480c0018c10a4c019a56a9f801c001e0780014d4206000e4080109d2a029881f02defe8001447b93000720870ac00160807c0700834080621bfbbc002a0bb198003a03c18c003c0807589000dec807808132af0005948006,
  0x80b9e7000398806401dd30003608039a1001f8c80260b0378002e092544007a083e4e900057883049fab6001a608029d500bc8c810c0d2b34017aac8e88008c08004c700569080040800db72b4b388090080161b001998800c080007f08000c7177c31002008021130035f0803c2a189800ac1307a0004a82345c007e085680d000070806408004d502e5a8807808008bf50d5b8802601a5fc000c154c84006c0803dc1004654802a037238001003e9b801f408019b1011a80800c0223d8009c0807a0500029080ba46cf040088092c340356080006555430080040800a57136818802c08a548100002080340991c8003813625800123655f4016c711ad401a60881593000080800a05988c006c7663a400b40878647000024803008003550d3b6c8044361cac0172044d60000e5f77040034a4c094001208003590aa6888008,
  0x24d0bc03b021946c00401a6124006c0275c40026080112d2d61488006a56844000408071e101de2c80182d74ac00481421dc00542cd81c00ec12571c0030a2a754011a087533b0000b08036045b5c00220800abd00462080140229d8013e7f1f5c022608006f70c5c108008c6f92000844fbb18001c08011c50098a0804a04091c0012031ee8000a08000c708000ef07eb1d0018080715f003bac806c080175d00861c800c0802add00069c80620aa5700046080082100f62481e0080fbb10000fc82e26a3ce0013a08007ed130454803608011ab16f6408010080040f11dc60800e3824ec001806f9bc013c080063d00624c80ae080013d08007c3010201000222201c002e03606000360810cd30023348062022f3000a606d14c00ce19c4f8001801bab80090133f1800640925a830000308080037190003c,
  0x82494f0001b8801c08a210002a0803d850005dc80a828b9e40074096465100001c80120c370000d20800647196f6480961edcd0011808034bb039c0081b0080163900bee0837e0800a6f00f024823608101270041a8801e26effc004e06e720004608006f10026dc800c042a740080082218f0001c4805208001390bfef88056081889f000154803a0801df5123fd8800631164c001208f2e3f00001880621eefec006c23427400c408003010417fc801808aa437000024806e1f69e8006608001d348abac81ce08016f719d4b080f60800d1320f3748016047dd8005a4ea7dc018e0800283050518815a01aed400e0080083f02d9a48048080063d04e0d480360806ae700279880420801565076214807008032b300165c801e082b3d90005b8800c6152a000240324d8004e0801efd007c4480140d36840028b07d8c000e850678002825897801227cb22400ac,
  0x80ddcf001114801e5fda9000ea085c62700004c82b808001fd07cc3c813208001cf08003e50086790120022ca80010091708500001880b4197220000608006110077ac801e0800eb10084d88014080980b000b5080460811771003d44804408026ad0014a4801e080006b080022306c821022c08000b50415688060080010f08001cd01fcf9001208010f100168c801a08000bf0800137019f31008408008694ddb18809008329890000588006083504b0001cc80960803463008390801c0847c5f000198800c080035b014640803c08012af01ef78801808022db0dcbd8805a0800761016584800e08024850008088028080b465006d98806010651800e63d178c00b20800cc728dd48827c08a684f00009085a24751bc000a077628001e35ebfc003e080368f035a8080169fd344001419f01c00460803b81003ba0804e02def4003e0802f4d002308800608068d700b02c80040802bf300c714801428d294003009ae2c0070080008b080016f06177d005a08035bd0099188038,
  0x4e924005a45b1c000920809a9100396480060670700022059b74002c9c604c001e1ffda8004008006bb033a3880140929a4b000010806644ebbc00ae46fe08006008004ff9c48b880360a7bdc04b64bbf5000180bdfe00010080122b00138080300801eef02baa0804e360f24004e0805197013338800e019c54001254fe9800045f89200050080015b101600806408006ad0046688062080065b01003481d20893bef000090801e12ff6c001a37dda000a8142d30005808004491748a081d608018670099ac8028565d4c002c08001af03d72c801c213e9400060800925019ae880b6082ba830000dc809a080085163052880a80310f802e220358c00a80801e01009b7c800203304000b20801445001944801405a02c000c0805d6d003124800c08df84d00002c8012077560005e08000fb024c3c80240352140008,
  0x8003df0346ac80b408011a50384dc817e08004430150f08074080062f003c08803c0800ae7001570802808001a30141c0802c080281f00375880420811069000c34803408001bb080022300f83500500800c2f017264807263da98009c0c88c000e8081acad000930801a193ae400060800773001eb0800a0d0b540038083b2330003d4810c03675c01b0035a0c0018a18b6c00728821e001b00802ec30029408134080013d06f398815a0973c1700000c801457546400c60790d001aa08071c004c097c72500000c801e080007104eb58801acf952c005a40a1a00048081002b00509080060807c8b0007dc800c08002691739b4806408000df054bdc8008080279b00146c8004080060720ee0c8026080085f0d6d808016080008b047f6480f20475f0001c0934eeb000018804e080091dac8ce483500524240016080001d7f1f70800c0802e19009be8804e79343400ae02bec001e00807a93009f008306,
  0x8000e3647dfc808001e86c00280802d6100b22c803037448401100b49bc00ee080411104c338815e127fb40058443afc000205bec8001608009ad1a3e44800208020e700168880ee080a1ed003e0480500805e13000374804e08002ab0069a0800c01a91800280800fd300c438811a0802b4f000684821608d7c800560803cf100228480a608007d3032fa081200801271010aa080140802a13007b08821c08f6071000040814401b77801b00dd758004c103ec0002a3046a4001a0828a1d0009b88024080c5d7000170802e019f14001e0800c5b0ecce880480815a55000648801a23d6d4005408005f3005e1c80160800b6f1431c080086c3af00190080385f001bf0817008157d30005f080280800269b37ea08192aeaa7c02f611afd000d6080e7890003e4800e084dfed0000b8803408121f70005a080300801709071940804838f8b0004e080029300695480143af8bc000c,
  0xbadbc002415c9cc00360800fa1001f50800c3104e80072943adc00f608dda430000788062080635f000f1c800a08001150652b080248fbd28004a099c2c000a08002d70061e080542f3328002a0800acf0056c4801e317418006e6f008c002e08036ad002df0805a08002ab00c3b4804a080010701a7588216044b640358080e25b00039c80560c3e600112080164f017e7480140283c4007c08024670cb6ac80200801a7b1c451c802808da8af00003c800c05199c00420801855088b90809201a14c0010080025701e474801e08010f10098d080a8080cf9d0001208084689c28008008092b9000f8880847f70b00046090265500003c80083cc644005434c5ac005834df640014080b5e7001ff480ac2d86ac00c004f32c034403659c02e208000e901f2b08016082337d00012c8008080336b0095fc800608719b3000068806408004eb214d40801e,
  0x31bc401800806e4500a8dc830008003ad01e85c800a0804357000e8880960785dc002008b20b500005c8094cd49ac005c0805efd009494804c0adde4000c01d0c4008c08006d931f54c80be3dfba802946153f0005406f228003208072cd008fec8022080294709af20801408025930006e8805e080154103060c8038ab26a400821dabb8001a0fa80400040214a400b0080022d042d94801808080150009d480540863a910000ac80969f42580070080018d098118804a0fe85400240805bc9012794807608020c304008081a001bc4000420800611009c44843e2173c0024608085f9002d7c80760825183000078802c080343708ae5080242069a80046080632f000bf4800c65b53c007e088af650001388006020244000e08001a51ef560803401ab0800188d0bb8001879ce4800ae044b44001e179a00007a5ea3a40004,
  0x800823008fac800201e03800480a223050000088004080ddf5000990804a08036d101253c803a2e57980072080489b01e804801808052730082ec807208021af0e4ab0801a208d9c00180813eef0004e4801608227a500018080060f38f4002c08002830069bc806a0800a570552a880180800e873cde78818cc22e00008c080b6ed0004d880a004c608008608080a500c3f4830031e64400280b202c00120800347007f08804a5f4b6c00b8080008302c79c819a08067370030d0818c08096310064b8804008037f70005e8801e04b90c003c76ab14004aa401b00012080043f0085fc800a0804ea10062e880120805c6f01058480489ec1cc000c2b6ddc00e4229aac00e608007730023788072080759d0027a480220804121004e3080ce34c1bc004c0800a7b0f918c80200bdb38900000480240802c350005fc803408109630001a4805408002ab0cd4dc8018080001f0973d4804808308cb0005dc8044,
  0x91f3d5000018805c0d9ee0021036184000c008003d1024f4080341aa948003c0800821a32ea08008080003b080038f057171018a08029a700630c801802f37c00361f06e0001e0802ee7002fc4807e063528003605250c004801e5ac005a080179500c1088158081c8fd00135883ac1ad450007228cdc40020079c7c00060800745004d80800c081505f001208803c8167100114398df801e608648ad00002c813c08000f1080016f00f12d001e046cf80002083936700004c80460876e0b0001088006080095f11ab7c804291f8780024080497303552080180800049080026b17e77100560805cc302452c805a0800053147a3080403c675000062cc4b4005a0800257080089f006631000208025190034dc804801f544005808026d50074c48078080134f0031d4803e096ca000423a36e40046080029308002c5015bd101b20802cff0042d484020801183000d48819e02926400d005ac3c0030,
  0x60a70010e08000c7047d34801c080283f007b0c802608118810003d0803401a1a8008c08055390014f08028080014b08001510ae601054819ee90026208886b10000248026031f6000580800071080009d05b711000c029ce80080080c15b0041f880ca2c3bd4017a07d8b000020802a8b028064802a39b858002a05597c002e0800dd5001c98806e081207700123480400549cc0018121a3400140806fe9006bcc8048080004766ce5c8034116634005a0812b870006a88038386f78004008008f5001f38802039d298001221d754004c08015f728802481b8082436b000584828e080107306463080760818c9d0021fc80500adbc402a0145eac01fe1e9ea8001604fc14001408007cf0031ac801c031b5400440c236c005a258820008e080b16500bc9480a24a46c0001408b7cdd000088800401f230001e08002e741eb6c800c07a97c0012,
  0x80014b05b7e0800409162270000488006080c03b009f848038022574000a08388a50007088008080b0e1000a488034080023b0800469008bb1000808008ad0023c0809c08681e5000068801c08007450373b080601d85f0007a02e61c009a08069e3002bf8801a0865d95000064801208011390987d080366abd7c000c0801ff3005a4c80300804c0f00fe0c808e08027a7000d5080142885d8004e08f7d9f00005c813e0800ddb11bbb080720ea9ec00b80321240524080b5790004ac800a01e8a00024d6fe48000206d2bc003a080001308001c90bd7e1002a08005c90117e4804208100a30049f8807401b4a000a8080050346793080462f631c024204cf400022080071f0052ec80060802e570078f0800e08004430af88c80100800fa313e5ac80720823c570001b080060803ebd023dfc802a08001391fc5f08014080c2cf00126880464c4bbc000c08011f521e8d48036186d68003e036c2c003696a5100030,
  0x800a9f005490800208000bf0236bc80300802b310050848012080118d03ccf8801c03e07000242726b80006793b3c001208afd80098082a6d3000898809408005110c15608296080067f05ba548304d6d5d400c608216ef0001e0817008001c990800080220a335c00a88e7a9c000e1de150001006c390005a0800d3f00a62c8066080253d060e10806c0816b7d0011588012080024b3a33d4801e080224f01a7d8800201d894004808fc63d0000348096249c28000a08003cb0badd4800208000c7031460803a14499c0020080570700448c804c5d1c2c006818aa84004208000290785008012465be400540862a970000ac80d008008ef0023dc80f2080132d2f5e708016080038b06fd4480260801c8d05a6f8804209592400062955f802b0080009508000ad0e2c6904444e47400042033144000e0802c0f004c608046095a6c013e020bc8000c26a0000050,
  0x212f680120080474b000d7880100800cb9008088802a1bf6fc00141e305c007c15894c0032020ed00042080025772f9ac800408003b9080061f004ced001201e06000120803f7d0034bc801e0814a35000780804e080ca09001a948072080008b0d8f0082a826e450014a1a285c04ce08024cb048e80800c0299a80006082e1bd0001cc8022080039707666880cc0abd80005a0800b8d011bec80061cbcc00018024d5000484ea200000e8658ac00540821a4b000d1c80960800a130064d08028089b25b0000c0800618be2c000e0800d8d0033e8802e0800cf10011ac803008019b110d01c804e129e40008c08df265000028835e0800abd0088d480de088ed1500003080fe0800e71031b4480d681352800bc08018d7064870816808002e7ab7340805401de58005e0826a35000174805080f7c4007e081147f000a4080a60801223007b848062088070000608123eb000b14803a,
  0x352c80002008002bd080044f007cc100a60800095080010706b9ad00b409906c00021fb4b80070069c78001208427e100003c80620198400070080871f0005a0800808207f50003508028080aac9009a80831a08004cd008b64802a1e1a98001c08007b505fac0806e084e60d00031c805a080226301241081540800065080020b037a8900de08006171edf44829485a154000e08005c927ce0880c40800ceb3639008044083f62f0001488060081cf99000c88802e0d374c00060851cb90000f0803e08b0e9300002c803a100002f0800059478561009e0b14b400060865a910000688004ac3ad0000e08012c102a4b4800c08062a500560c8004080328d00570c801a0802aeb0844a0802208012d105dd8c80860d0630005808103bb0001e080fe2a82f4004c59ac54008a08009d9003af882780807aa500084882e80802581005d6882ec5540a00014080380b001598801c0808e73003c008014094724500002880960dc154003a080120d1f92488038,
  0xf2078000a2e20b4001a088069b0000208090108e8000a660665400d80800fad00b40c800608020e3004218805a080303b00416480660800a4975e2c880324035dc001e08008531542e88066080247d034de4802e8f859005be0800283369804814c080aa3b00a9b480160803085005010808c08004a90058288006024d24003427d3ec0026149c18015c0800a210043a0800408001010abbb8801a82cc84005a08059b30185f080a04422f0002008024d9000f508004080049300d99880140805273000340801808015bb160a5080060801ee30dd3bc80760808c89000558800611fcdc001e08012b301ac10800e09a99c00640800ae54b77ac801ac16eb80024021970002208081b30006848006084f49500012080180800e1701fe90806608020c302e2fc801408001671548d4836426772c00326b6530005e08172b7001d34801e7c30c800020559cc0018080040f0861d48052,
  0x8121570032d881360800119080017f19f25500a408007e1078364800a094770000e150cec003a08003e526c28080540c6cd8001208d81c002a08757850001208008550fd00010080005918a530803c0802a650009188032030e8c00720800cfb08b270839408151630001c882220993b4f000024800e084d7a9000068800c08016eb0032f080640800eb1053c28800c19c95000320800d2b0a168c80580802b9701e92480d22588e800a808035e7001668808c01c63000d60271a4002608001bb0218188048080fc790032688030019d4800720812211000a84810c080001f99699c801208050c90255a8806c080ef4d001b90801a5cdaac001e080017f05278080120479240094081912d0010a480f00800b1b002f9482ba096ebbf0000208240080914f0020608054c0651801fe08152f300013c801808001af00b984800a080083f780678800c0784e00024080e22b00043880360800425bc652c8050031aa40012,
  0x4030f40082080b131002748802a0801fa50b1024804208003c707c0b08012082065d000abc804acfef9800ba08000e9013e64807e0800a6303acd880100801a3f02785883c208159cb00187c8046088343d00004880e60800bfb00316480100b16e400360800c83163e008008080010f030a7080780f5f0000127c807c00780bd794b00000480a008039af000c9c812c0800dcd03939c81bc08023b1003ec481560802f110060f08042194ed400440801b05004274801e0b84180042080335b0537f4804008000df03e57480180800a6151d71c8062223490005a01a7ac0016080010d012f30809207c35401a80800e3b29af6c80140931b403000492dc003601f8b8001008000f1240e2880bc0e37d00016454584002a0800de70e3cd0804208014b7001584802c01b0040012080169301a27080585807400092092e35d000034801e65d160017a08008db12e5fc81d80800cb30029948032,
  0x4de878002a081b1490003848162d0c26002ba0800a7f01672c804806095c009c0ad0fc000c024cc40006080006d080015b3b4041004008009890bf4c0804411fe180022048b4c001e3ec1d8001808021f5001d28805c0bec30012a1cba4401406f9004005a0800a97435028829e0803aa90005c480a20771780014080074f007b208016561aa4003c081c37300024c80066f07b0000c64a2f8004e2ad89c00a205a9d800260821cd1000a04802a069758002a080458f00221c812a0ef010035c08053ef0130d8801e0800223012e6c80120800dab006da880160199ec001224f2280086024e6c002a1f1b7800580823a0b0000a8806e080715f00028c80601f198c00660801127355cf08004080011902c4788032087163f00007c804008000836bad4480b6080064708006650024b901e4081b97300015080ea0801147002fdc80560802ff900e3908012,
  0x28f8340040068a8400140778cc000608002e7019898801804f82800be080008308003d706882d004a0801a35000a5880185ed9a8001608001e7208a1c800e42d390001875b8a0000608015970028ac8024080fa7b000184805a061988001804476800a2285b54004608009431156988120081612700145880d80800acf0114a880ea08001b707863c81b2080428500329081ae04cddc00600802fdd06ac4480200849efb00008c80041a48040008d0ebe4001e037e40001e0803437000b6c82040801ec702fe9c80d61406100122086a2770001dc801e08020a10144d080660d907c000608c8723000028801e08003a100f35c8046080035907689080360822fe50000e4804e089e20d0000188026bf296c001e080346d005960800a587f64017a04ab08036208000c5024d048010080011b00e75480020829daf000ad0803a11aa440026032030004802b5200094,
  0x80788301105c80600e974c004209577000180803d1f0155808034c741d8001e3774540084080251308582480da080152500302080340803607003798802408041b70567f080f60812b9900017481e803da5c014a08f730900002085aa0954ecb00000c801e31d19000444345b8000411e500006c08004b14cf7888014082bafb000200801c080b7ef000528800e08009f70276ec8010080001708003d11a016d0062080217d000728800658a4ec00720803d9d000658804c7688400008080033b08003470147b1002808001cd9040e080b6080540d0087a480300802149077734801c08120370005dc805c080e53700029c802e025278001a098208700001c807e08004430139e881ea03186c00f0080040f00b70c80440249440064081b0d7000dbc806e08003d702c9c880ca08004cd0034bc83fc080103925a54480cc5b8954001e08024cd0a5d388012185eec005c01c58c0024083ca8d000064802a08009a900af608012,
  0x811a3b0000cc8018080124134620c8002080020900efc08004d9e5280036186c9c001208009554443788062080169712ac9c809a3601b006d408031d5026f4880f408001a507cb608042cd03d40030025e3c000208007c993fe68801c135c00001a0802f090065bc8024080080f00355c80a0040a4c002a01bb1000f0063d500020c0ec30005a0800ddb2d0fc48030084056100005c80e40800a49005b7c800a0800335005820800208021f50bf87c801608063c10014108014080090501241880100800065080025f02d079000e01fa44003c24fa9c003a29e26000b4021c4800201a9978000465e3b00024b94d9800140db5c0006a080018508004cf01c585000e2b41d00024a33c480174280000737516082a0080118d000ee0822608003fb0da3c4829c09959c000608013c3049c708028080b8a5001200801e08028bd001a64801809b0c4000208020e3003f50804e,
  0x834690001201ce840014080e1cb00584c802a31691000540801499003c68801e02cc8c00108896a4003c096f3c0068080040700837480120800097074b40800a0fdb54002001d6a4000604c9a000162fe7040012059970002608119a5001c1c808e2505a800c02f1d9800aa1550d400760b0478004a059a44002211d2100002080238f028a8c803408949090000548066080006b1126088026080055d002eb4801e080083f01fc90803a375fb40002045dd8000608000a3017d14804008021fb001d64806e08001d3462bb0811a0831e8b000784819e080841300cb0084b019bfa000186eec10006a0803e050021cc800608001e710ba50802604641400460800125081b58803c08002830228c0800620d9fc00240801ad700086480c2080007f080013d71bce9000c0800b15040150800a0b27dc005c6b6c6c004e0825fb1000118803a,
  0x70e7000120f9b14000a084170b000348800c080033700e58080060803347009d8c806e13647800780b8328001e0bb7e3f00000480de08057ef00091080be08043e70088a4844a68ad2000a208003050d16dc80080805e390002a481ea09db925000018820c080025708002ef01e5e100520801c1900084c800e2599600004082dac10004c880247b66900002080001d09a6b480360800fd329ab208028080344502c730800803718000a20800125014d4480301bce2c000c045c4c000a0257d0000608011590061bc80f20ae8c0006a081aed3000b4c80420801e95003918808c0800a6101e530801e0ad3d40054271d5400040815691000bdc80ce182af801e64a380c06280800a3d003444800c8f31b4008a080024b007f8080023da45c006c08057c502b084801208000c106b380805a083105500019c8022094f68009c080163900bc10807a080081500724c8004050cdc0042,
  0x80023b03530880580800eb9046488802c0800167037480804008001bb080042d023d0100360689f400080810f7300062c80761cf938011403c7500614080a5c1001f1880820800b230066e481100800551002c2c810e08044fb0013a880285d2cb800020827d2d00019c80643bca6c001408043e100c3d4806408c9040012065208001e08007270686f4803e080017b0f33a080a808000df08001c90162710024261ba8000a06f4bc002a080010d070620801e081db070000b4814a080079f003ed0809001c230001a7c30e4001c522ef4001a021b500022080128f20fa848002a0746800dc043ad00012a4dc840740a35e14002204ba3800a20818a870000b4802a08001850243908032080c311000124802408010f100bf148052080035f006cc080080827275000790800a0801db70018fc8098080a6490002bc806c0800a7f19190c800a02ce80013a516334001683f3a00008,
  0x9579000300806d3901b630802c080a2af0004e880240c40d000f6202f1c0204084db6f00010480f4114f24013a0800e4b0070a08004c48f4800420ff41400ae091cc4b00001880a8770358017c08003d700695082c40800b5d002e888004080033b00eca080240ccd980024046e30001423f138001008053b900caf8802a0805deb007f748038347554002414104c003609e20a100001080427f9ab400100374c400666edc60002a08017b90010d480240800e6b04b294802a0800cf70218d0815e080022309205c80060801a7b001d4880340df5c0001e08000a32a22a48072178560017a0743dc045e08000bf08000e501b67101126cdb0c01d6081667b00022080dc56d648003808067c1000f28801803a4d8002209c36c003e08001910277b8803a57291c001a0800449bfeb2080060801edd0180c480160805ddd000a68800260f3bc004e,
  0xac50e000228a7434002408006a148798c800c080357b02a3b48054082f61700009c809208539ff000050800a08037f1008304808036c74c000608083a700083084320804ab1013f0480821556e8003c0fc2d0003237d6bc00283dd9f400200a14dc01fc0800a7502472c81d64b98d800ea08003d7057e748012080015b097220800a080103f08f73c802a159e280006080179500168c803608039a705d9c080bc080348100255880460800043bb650c803201cc28000a080184908d324800e080091d02f128801c08015cd15fff0807e082b05d00039c81f4a8ef8c00040800943169bcc805a08003b3127530802411c328003e2c0ac4001206e0d800e8080085300b0b880f0080035b00c648800e05ec640172080006704efd8845e0800a3d12b444802405e274004201fb10001c559cc800120802c9300bacc800e0aff58005a08114df0001b4800a08065ad009e108060,
  0x2f94a80026080ed55001c6c801c7b0804003c4cb15c003e080015b04edf0803c080169322a88880b20803413000b0480b64920e802801c2498007a7f2004000667b1780022b6bbb40032052fc000283309900074080469d00101880540802363005120800608019fd00431c803c08000b508002a1015dc5005e088da000240800097ce85d8806c08040f9001800801a08001f308a6f4801808001df2cc3d484a20800fe9024ee8806c095e80001a0800c9100b494800c08ce4c0012080fff100187080606626b0000a01e7d40018290f64005a080534702ae58801a081b7ed001b64801c2d569400260802d49001d60800408023e3000a98800e086f7e7000074802a080771b0022d8801e08012230e5ccc80de0b9ef002c408001011b5be8811ad5bb0c003001e8fc002805490c001e08004438676a8800c0277b000660800101bb71fc80381d149c008a,
  0x69e480066b166c4005408bbceb00004c80460801d5d027d9880780801951000c7880680594f8010061add8000614f6f4000c02d4d400ce0a7ff4f000008801808002f50683d880420802507006d64802a0801f9901abd0807c0846ee50000a8803c080bcb7000ba086c208004cd02071480b80800653028ca4801a0801e070020188022b6cd24007a080028308005650071c1001e08003c7064924805e080006b1a5a588008480cb8002823ba58002a0bdbac000602b188002c0809ebd000470804c04d6e8007801f7e800080d03a801740e5d3000840801fd3000b7880e4047c2000780810283000d7080280800d2d088860803c080024b023c5880a2162ce400a808008230308048066080bf7b000ee88006075b0400420800f3119aa48808608030ef02c4a4815059b2f40454080073706378c8024080a0df0007d480189d0a4c0032086d8dd00003880060800c2f06dcdc806a,
  0x38628c007e08003b3011e20800601b774000cc957540042089ae8f0000a8803c08014750dbfc0802a080040f111e94804e08005ab00f750800c08009ef0055c880201c1458004808004c14fdb8880b414f90000a6080016f045eac809e6f864803c00ff6580006080135d007cf480400800edb001344809c155e44002c08018430330ec80184dc4f40012081e29b000578805a080ad3f000e9c80760804859004e78803c08003cb01c47080c2129c44002801df340032084447f000058800a08200830011ac800c0802ccf00a9a4800608000890e8800803c0800f25025b48802a08001b768deac80ba0f9b40000c0534a801081de6c800da032674008808000bf162d8c806608005b3003a9885d2ac4be400842d82cc0016c42e10002608e8a4000c080042502aaf4809a080fd970020e8807a13432c000a080105100a9b08066080031d3c8904801208016091096e08044,
  0x2e6480006033bbc000c067ab4012a02c4c0004a9f4e7c0018428ec40096080163301ba1080485cecc001c017cc4004620800293080033d017125000e01c9a0001e7e0f64001208001fd00d0008012080035f2ddafc80ac08010b115f7bc80020855621000080801809964fb000010808e12249c00366fbc2800720831d77000054800208013bb0d53e0800c01ded80034080013d0369608032084fcf70003a4801e080048b01c04080780801b6b0297b080280800a496fe5808036321c6c00561f09b8003a08003cb274bfc800c04bc240056098b70005820268000500803c710183a0805e9a95e400260807c67000758800c080009d07a0c080d808eaf004bc9fec78023a08000e94298d4800a080001f098670800e080195b001d5c81f20800515007970802a0807d8d000434801c080139115d22480606fcfe4001e08072b3007bd8802408004271cf8c08072,
  0x13e0fc001e0800d87005118803008002e36d17488050080085f069c6880a2080078b3bcdc4802a08006530124408058080239504911080c0080014b034410801e08060ad0004a4802a207a800044080d74d00026880889c1a28003c7cd8b00144582c4802f0080a8b5000328810e080024b080026900a5ad022c030c3c000e7551c801b401df100014b2d338005a1035c4003057b22400540ba9c4000a08001b74d8998806208a0d400c60800047065c78800a0856a89000114800c4ecb04007208001f3078828802c08037f10020608006023164000409a9dcb00000c80ae080010708001eb0feaf1001e09be4400420800281016110843ab3969c008e08a83b500006082d02b710000b00808df7001a20802408012730137488004080026511d3f081320803d3f0023f4804e0800bcf0041d08078080cf65001aa080140801357000d18801c08003df25e900805a120444000208002e71165b88048,
  0x9b6fc00061087e800ba0814a6d0034e4801208000670337408066080024b0ad0d4808e9081d800507a5d98001608006d9005e5c803c0803055001aac800e080059f006118801608010bb004e84802608009a3b45c00800432902800600806db10098b8807808000ad04057880d2081d64d0001ec8050080b65f00048480040812491002f64805631e490010eab7abc00540807a690048ec8012023bb800540d9b40001827fb30001803bae0001e1eec3c000c085661b00005c801208150e9002158802801dd1800d4066b9001f2650dbc0174080072700f544806008d3223000014822e0461f801380922e8008a0800fbb044d1c8052080a26b000d20801804d790003c0334f8004a08007f7938efc801e081b18d000a588034114900001201d4cc003207439800222d62f400c0580044011408080ab00a17c801e080753d012750801e,
  0x81039100060c8026080060d00970080761428b4000e0e766800062fe39c001608017e1008040805a6f483c0030084ddc700029480120808ff9003618829008009a90145a8823e0804b4301f1f4806e02b330002e13f83c00a4080ca01000a1c802808003550825e48014080090700b6b4804c083fd390001148038080013d0823fc80480801faf002bdc806c439f7c003002dd9c006a9a1d30001808009f5051660806008005d50c0360802605e154000a08022e5007b00806608012af006b4c82760800463009f78801808000a701b76880200860d9f00011880042f13f0000607c4ac00fe08000bf080035507bf09004e0801fbb002b9c80b2080a5e30055c880a20820f5f00069c802608008f500660881cc08008db004ce080080805b25001910804608011270d03d4803608007b50064f8813817a7380050080079d0059c8800605e5c4004808170530004ac807008021a1001ee4848c0801b23076bfc80b008063410023548018,
  0x7cbb400f2057218002e12426c00540457ec0032080f99d000580808e32697c0230084f7400f4a8c4bc01883a1d4400400803a2b00059480e0081bded000b0c80a60800125014e80828408006f705e73881c6081a07b0000e480087c41ec003a1247b80002292d2c00042d34d4000e068440002808292550005d0800e4d78540006075958002e081bf370000fc80300800c8901ac9480141b2d34004e0824dc30000c880360f22f400180803ebf01720480281c026c00f60804e19004e90819a0800d1f01a65480b20cb9b800c8080135d01a948801e04e48400b40679dc010c02207401380a37c403140876dfb000154805a0a0dc0001c089aa53000018800c081fb0b0002d0809e0801d531a272c80c01250d400180803ed700971c800a0a6170002608007ed001ce48076080045d08004b100cbe90018080004f080008336e449401e,
  0x26191c001e104b1000428d39bc003408030ef01e924806e0800f170b0e78802a02ae44002a01eb20002e080202d000ec4801e337278001212ed24003208002b307b280800409bce8012204c804002806cd1401a402927403ae08006df456fc08008080425b001990803c080c7f9000ea8802a080a1c5000674801208008533d8640803a0469ec000805065c00dc08260c9000354805c38642c008e08359ed00033080ba1f45a402ea080040f004328808aaac764001c0803191002e2c8032ad83d8004e080060d03550480c04b0bcc00040feeec005a17616000740801fe7005528800a086d45300003c80861157f8013e2253ec01ce3952400162080011b52e1c4800608001b7080080f0087d1005802e5c0003c1a73d8003c080006b6581d0804836ad40004e0801e13012504800608008058fab2880420800c5f1c8a448024,
  0x62ecb0003eabc4ac00160800175080018d0312d900120800b15006d2c805a0802a650006f0808c0810a83004dc880460ee3ec004e080524b000a508014080017f01e4d88054080189b2082a0803a25f4ac02000815edd000d4c82e00800097c6d7ac833e080089f033770804e283b1c00360811a73002408801e083bc0b0000ec802808082fd0004a48030080096b0071ac81040818a2b000e9c803a739e0000200f67c0000c0805471009fe8801e4828f4003a0805dad001e7880320802531006914800c080510d00d4d4800a252c78007e70152c000e08000e370caf0802e02d534010a100002f48f8e0811e983424002a08083e70001b086de08000ad0323348264081eafd000cfc8014081154f00091c801205ca80000a0879f1b00003c800e147a70001214ba3c000a08001eb2f85188024174090005a0882e4000203563800303e43c8000601e1e4001047e62c0020,
  0x7b616800e008015b5116c4880720800da300236c809c094c8400ae02830002f81f6d70003829c1a0036008008a50468e0801208004c1046384800c6be3b4000624396800ba082b9810008bc80720817beb000ec0800c28985800160807e2900054c8008080107300b7d48066080166f127f60800c0803517000818804c08000d3080032b01eff1005a08001bb018aec801e12408000a80378900006080069d116b148044132ecc00b208000fb06db78803c080385705ab40804e0803775008c948054083508300006c802401b4ec0140038cbc00de081f9b50016a881f2084155b0003748114080047f0331c4843208028bd015f0880de080098500350c800cda903c001c080493d004614800c565fbc00420829f710004e08014bc1fe800a0aaa97800a20807f31001a7c80ae0803001012258800808006fd00f9e8802808ad0800140808f7100c0b080100d8750001414963800ac,
  0x1d79c0036063db000de080074f02916c800e08081df000ad8801c4deb00001a0801933221254801808bee8900004c80be08007eb42fde080844eb4780012b1b6dc002008d5aff00005c8076080010703652880660800e1700b034801408017cb001f1c808808014e30010a48062081fe8500080080160806f8300df5c8012080074b080085f002611000c05fb6800ae0dfcec0096080125f28485080440264c80028080076d0f77b880745c7a70004608bd24d00005480061377180036080059301484480380e50b400223fa69800320458cc020466e41c047e8a24f000360bb7f4000c0808cad0001a4800c0810bbf00027c807e0813381000c48806e0862baf0000348022439398002a53942400600e97b4001409a799b0000148040118efc0072071e38005c155fe0001c08014bd0185e8803e0603c40018080970f00187c8036080107b061610804c,
  0x2ed148000e08108cd0001c4800a08000e9080018d023f59005a08004eb0373ec804808002b31c320c802a080435704be70806008004498c2c5080a408e9fd700003880300cf8c80040080a83700a608804a080629f0083fc801e0277a800220801bd704cbfc801405650c001608001af08460080360341f400961108380060aa0238011402aa80019a080521f00044c83405c6e5c01ec0801aff00a6ec80c25dbe9000341c90f800a808001c901ebe880146d2c100054068a5800f0080cf9d0011488034abc0600032080c623005bdc800a080013d08002f9051409000e08025cf10948480280800455302c7c805a08009ef03082880609db85800080803a2b006b98809c1336000024498668006c0801ab9124de08010307a4003c20800e7d01723c8048083624d0000ac829408000a781d114816e080c763001028805203771c0084075264001e7d03400014089a68008e,
  0x7765dc0022080290500dab880300802659001a2880240800a1f564330802449aa180062415edc00121c84a0007008000130d6800801e09e6f40290080090501e4f4846c0802b7b015a2c801e05d750003208009a9010d24800a0800eb7002d78801808003130202688008080e5750048c8807e28351c00220800dcd006f4880120830289000744803c080033503f00c800208008410040e8801e02c58400a00802ba300894c813e080009d08001f702fd01002a05dbac003208048130008c8804e080368b00c88c80180800b6501111c801e083401f000340807c0800f5b1b0ac8800608011c309861c806c0abd77300000c804e08008f9173298800e5acc5c012008494bd0000748246080100f000e20842c038638006a04b9b400026f059000400eceb00024106b4800620800cf132a8ec803c0815fd700014c80a68bb2a000900804eb30006c080ba080248503c2c4800827a4b4003467248c001e,
  0x3fc90002c080083f0ba5c881ec0807835001000803c080229d0db208802808016eb007ae88030080e2bb0001388014080274d006d9081a208005030104dc812208001a301227882ee08097b100c5bc820808009ef01163480a40c1dd9700000480360c3238007c4e7c50002008010730080b080645f80c8003608015050340148018039564004e080002f080029504e1b1000e03ad5c000a080289f000ea0803c08031db0111d880380807af90105b88004080023b01089081d008ec900048398f00002a1acef400100804ccd0003548018080040f01686c8060080c301000f24810e01ed80000c080136d0b65f883001b60a80110080052f019348823408004c1004ae080600caee000161130ac00320805b490033d0803c08010a30032d8803a2a3bf400020804d8d026560800604afcc00225e7f10001e080157f03128480060406680090170d48012009544800800c32180156,
  0x8c4f90003008000a308007d30199b1007a079fac001c0800427080044500daad001805a684002c314d7400402b2aa4003e1e45800040080a24300030080140801cb7047d0880280291780060080010fc6349880060825a47000474800c080152501e504805c05fb3c001c0806c29002fdc80121cb330000c04d7a800120802173040ca4802c0808bdb006f1c80a60801763200670802a43ba8c00a208011d700c798800ebc170c002250ec9800380801af3063478801e01a69c00400800a8b0221ac83ae1216b0028e02d77400740829e210000948184086a8370000fc802a0800aab1234b0812c0803ec500c9a8800808058d30173a8803c0803db500139080246c438800040226200002080006b08001014c5405001ea8e860001269dcc4006608050b7005390810c08000b50f30788008048328003a294d74000e3c02c8004c08001b701062080503e1c800028,
  0x82080100012c8054081208b0003b480367c0cf800505999980334094e00003e08002dd080067f0074cd030409267c00800f035c000c1b355400120823c0004e080070900f7fc806008008ef012374803c0800fa3015c94801208021b30010788024080135d062800802a08001a508003370129bd006408014e70077c4800e051e18000603b68c000a080047f0147a8802a088348b00008480080800aed00323c804e2e69a8000c0863bb1000050803609768ff00001c80420801f9103d22080040800ce304bc188006be3c8c011c080acd900310c804221b51000040800d85006648802c08056d501c81080f608000fb053b0480281d27640006080269f003a9880180803aa5000408801a08004939b68c4805e080003d05a9a8801406e560004e0801069004ce4801c0801afb00120c8296937be002c4081a7fd000f2884140809a7f0002508058334380001e073d4c00380808d9b000464801e08003a90804888004,
  0x8004b10040cc804c10d46c032c0805e9f000334801e08002f90058c0805a080157f0d62f48034088a94002008052970003dc8064080047f1000bc8054080033d0193bc802a080cca3003a208080082356f0000e0806408017bf00a128800e080264b00592c800a4081c8000608d45c0024ca93a4002c08a4de300001c808e08003f1ab68a0800801ef10002e080059527f69c8012036870000811a1c0005a080007fa49df480be080059f00b6d0803008013ff0b811081940800167130378829a06f39402700806295000e6c8060156acc00180232040024080040fd09a2c804cbdb87400c83a2f2c002e298d58002a0802c9f0118ec808408a18af000024803032568c00326764a80070080017500ca6881c80800923014d4880360800abd008844803608001e7010c5080029cd394008a0829fab0000b8800c1ea460001c081e93b0001f8800c75c5100032082706d0002448028,
  0x997cc001e08e5eb90000208034028578003e0802629001afc81a4029f6c007603d248003208e925d000014818a08012b50021308042085b22b00003c80085f14c4001e0f4700007c10c518001e080230b00360c80620803a87000668811208009eb76f35c8012a635c0001408000e9080042d018e69002408696b90000d082ca03effc0208080e287000aa480b008007ed008834800a0b9a48004808067ab016f088026080153700151c8250080107907bb4c818803089c007008006f7bcc2d4801a44ccf8005e6c950400120801de10023e8800801f978001c300f30001e08234610007d4801408005e71302d480460f9a800024302aa8005a5958b40018053484002a0800017080006584e401002c0883693000098801815eb7800fc0800ef949408081dad0f4a403240803209008cd4800c080003d08992c8004127fa4006c08000a70b583c803808000fb014fe48018,
  0x8007f75e315880060c510c0018082220b00072c801e080eec9000150800e5b231c007008034a506255c80120806d5d0002108002080150b085a5c804601af40006608001af0096848008080020b18f61480520807d8f000840801e080732b00a1dc8092c2d0a0027c01f858018c05d43000161d123400063424f8005408001010a3d70803008037ab0037508054040638012811dcf802f82ea0b800680800fef111ba880f6100004f3849c480300810e07002114802e0610b0002c08021af0c9a48804651585c00183d2c240084196b3c0006048a0800e008007db00bee8805e4839fc003c08127bd0011f4803808018b907c1848072028540000608003b30080e4801c03c71400d406a294004008043e10162b480563111c8055608003fb0068c4807ab9e1f800521c1ea4004208032c90875a0805008052a50079408004233058000e,
  0x91564023e25122003f635d54c013208007130c5f10800e0801db704265c807c0801b05011304801a0814ad90009c8801ed4a0640064080139d01206c80060801e2f0165d880120800c07039ec4801e52d058003e01a59c00240656e4001609fdc8000c0803acd0045f0800e26e744001e084f3630000e8802a080244d09e23c816608005e7030d9881f80c4ff800260800b3f2a4b4480120810c03004168809a08000491221fc80021b6580004e08013df0050a48048080fbf3000574804e15acd801cc09492002e4080019903da0880120800d7900116c80121c9d90002408200f5000c38806053f7280090089daab000058801808059f300acd88066080d0130045ec802205cf28001201ba140024037b3c002a084040f000078803c08029470089d0803e6a112c037227a57000d20768dc00049176f40002080055d0623e080700801d89001380800c,
  0x80001708004fd13f0b1003c104a78000c0800b6f068e80805608027c1001f9c84380800067025c04800a0830919000390802a08007f702aa44803004a70c0036080976f0010b080240802fab001f088188042ab8003c0800c0b1df560800c0800fb300635880280804e1d03ae48816445e2d000820bab6400d208c6ce50000488090080009d080059501d329001208000b55d3054800c0800ec3009b0480143531a4004e0801b5904c83880048c8e60013e02f22c002a194df0008c0806571010208800612104c002a08009710397b8801008becab00001881b80818a4900009882a40805d67007140809c0b2098008c826db0000a08000b304ccd48068095c86900002c80f60801b47007ee081180800223627690800c08001fd04456880e6080164501d6cc8030c3894400180801d53027094802e080253d0965a080ae080230900cb948036080153d10b0d8804a0805d3d0011b48042087f4000ae0c02d400840818f350001648060,
  0x8007db125dd08028080016708001a503ae010006080017503ab84802483a7bc001e8bee1004520c95a400660800f0d4af0008028148d1000420801ee3001e54805608054fd00038080a808000fb080058f02e21100a09fd590002019c69000109ea930000208054190032a4801c084047d0004ec809e933338001e0800d6905c974805208001074df9b883ce080512300ccbc80220808a6d009d388002187e8c003442198c000208676850001a88022080191b02d1d4803206404000460fd04400320800d0f01bc7080400ed0f0007408016eb000e6882be080649300e54c810c0800ed50017f48284083127100016c801e7c829000165836d400240801795000a8c802c0b79f40004099c86700000c802408036110142d48008ba56fc0064065dcc018e36740001ae080055d00bc348008080374902ec9480d20905f0004803d5e0001608023dd01493480060832471000198800c,
  0x8064670027a4806a2cfc58010ad7c1ac00301d8f240016039af8002c08045f70221e0803c08000df1c3ef8801008010030048a88008080136701323880f6202dcc00e4080016101d3a4800aaa2dd0001e0af56c003c080006b088d0480300858d1700003c80aa080357100bf6880ac05eb9005780809c4d001fc08174075d1800043b067000241c0668002408023630102c080260801c4b0baab4801008015c50107f4801809521400060801565001038800628350c001808008c30022d4801812bebc001e0801093006b108018d53840000c08026cb01daa8802c0804253002d10803c1dcb88000c0804f91003ac0800408017f30016388012080028d00aa048048080002f07f26c800607672800187de90800303a030800240800133408720803c0257b800a2080d86700047482000800b5d00514c808413c21c001e080063d003560807e2d7724002a,
  0x804ce100b44880a4087f541000080806a08000d3324c9c80d80800fd100378c803e081d12b000b808024155fa8000c0800815085ca080480800ad913a95080520807e9d000624808648316001ea083072700068480e637544002821cdb1c001608000a31d9f108014038e18007808007c90349e880c0100288030003ab2800340821dbb0003f080260811f050002ec800a10fe300050055f7000100800f25009e1080180708c0001e0802fcf000774804e066198004e0a26f6700000c80360828c6f0004e08008094cf00004083c4810000a880420aad0c0008517ccc007e186da8002204bf5400f6080024100c888836e280c0c0132cb4538002808032b705f4a880cc025fe0000c08876d30000d880784160880018137538000c082e4270000f080680801bf7007040803c0801d3f04c4d8803c096c1000b4081251d000148810003ec88009e,
  0x801139001558801658db44002a08001150ba2b8806e036b84001e0807e410034f08010080396b00057081d608008bf00655c82dc8e06fc03f6021040001c0b0238002408010690135c0803808001f7037f908010080049308e170802601c99c000662c558007c0800259010b60800c0486480002180cc4001c08027e3004ca4801208004cf3cf1c88168080096b06ab78808608168430007b4806a06d8480018711bb800120237e4000e109c78002209b682100000c805617474800120800191184e5c805847bfbc010e08314bf00016880b6080159b0c6b5c81182fafb4034a0803055006e9880300800e1d0b9cc880061b769c005a1d32a80004075db003fe1522c400460803703000b5880ae08001070293f48002080004f08000530c7449001c0425d0005a0ca8cc00063a28d0004a08e8b5300002c80525d5958000e5db014000a,
  0xf7784001801f084023e0801583001fb080da0203b4018008026f5000e0c819e08001cd009a00802a08002390110e4803433900c004208000b323b740805c0ecba8008225f044004e241a88002a1b8c1c0084081667b00222c81640800853008c6c80480252ec0082080072702517080989c5d80001208030950029cc80ee0803491011e80800608006bb255c54844a1ac220003c08008f5002b6880b612796400541f451c002419eebc001c33bc1c001283d150002c0a1e8800284b4338015e17ed24005a051a58002e08049e100e40c802c1b848c007808012b50cb4a481a808002ef004dc480b6080d51f001298801c08052ab001500804a81ebb40030080179b1d6f14803005dc2c00240800fa118f25c806c27b68c00421000011080002b40590941060c2de4009e02914000040800f7f08e638800c081242d000120802c,
  0x800f07635b38815e080888500061c80e808000e5015504833e1824a0000408016390e5878801408024850067f0803a2b7afc001432ae44000608060f5000358802808003a9016278807811aac80014086e257000020807042fcc00086701f54000a106fe0003007884000060803c710296dc802c02abb4000c0800e710019e4806405e8fc016208007f700259882b4840850018009912a30000108274080d3a5004788802a1a74d4000e080044f01be788018d8ba98003454f1e0003221118400061d96b00036081fccd000fd48018080d15700028480a0080055d00b58c80060812eed0009188006168ce4000e0800a97008c20802807bf9001d0080028dd7bb5080241d0d38001e18fa64001008025f902fdb4803208002dd1ea5c8803a0803ed7003fb480060800a991c3188801a0945781000014801e0800359004bc8804008002870075d8801258f8e4005c,
  0x800f670a9b3c806e080025703234880129e4a3400b8093edc002433aa34004a20fd58008a08002cf080046900fd35000c0aa4d4003a08001cd080020b046579006c03d20000180801a2f00615080120805107003084808c38a5540022abbe5000780548a001040801a51148648802216aebc007808329b700027c823c20f29c00c6033f2001ae0800dfd00303c80060800313549588802608134d70000bc8016080391d03e34080080808c17000830802408e6a8012408001b7ad886082de0800be182fbd4812608007cd002398800c080013908003a902cd81000a02fbd4002a0801e2b1084088014659270001c080384b00ccd88048080101f12a1e88014080010f030e008082080028307fe84806ea5f620001c4ece88003c627e1000de039cfc00c884a2bc00a866d76c00460232080108080085900a1e8822a08004250056e4802a08008dd00aff080760be584001e,
  0x673c80015e08044ab03385c80581fae14000e080395b00059880369358040004080f80b001bcc805c08002a509c6d480420800301008728812c08935001b63128e4020208001e7025980824e637984001c0800f7f0015cc804e080031d00567080741e630800640801b91000de0801808001373898b080420274a4004e0eb47000ec02c7e8005228fbcc002a080033bcce4c08038080016f064b5080040380580044082b0c9000140801602ec440020081b3830000c480760801c551d4888815603fe4c00920e2ec8021a112f5c003816cdb4006a0dfb6000bc387a180034080022d080079d0099c1001222f8cc000202ffa80022bae9f40018080023911f604800208002810210208072080723b00842c86a8088dcc00a0089f7d9000024806608009c70018608002080e48f00083c803a221b680098334a38002a0ba5fc0010,
  0x8376550001f48016143328007808000bf18754880200800c0757bf7882ca0857f730001c485500800dc7002754802a0800f4d00528080309a4ee00048080033d011a30801408001bb02d848802a08009590b7a6c8066077ca8003003de08002a0837b9b0001e4800ad53480008c0800269080058f0063c9001c0800ce50413d081400803d6f017b90801c084808900007880200803941000428802a063244000a0836ccd000570801808003f508526080380201d00166080155f0409ec80c81765dc00069bc40800880800c9d02fc58846808000ad04eca88314080003b087dc0801810002a100af70800a121854001e074ac000060800281011f94806e0dd3d8002a0ad2f40024080149902dafc802408042970007048010132c0c005a085f4070001e0809e03da84000a080007108004c7027cf1007e08046330003548006081f4990004388008019778000621b194007c1b396c000c080187d00d6ec81ce,
  0x22df401b0080016701769484b6080398b0004b080080800313cb75e08024080a5cb0025d8800472d1d0001a0807dad0004ac8078958fcc005408876c00060800a1f4b45988036142754010008187af00009c80cc0800c5f02426480361f306800140800d8d7bc220800a08164390006fc80020801cb5003448801208be33d00005c801008156d700054c802008b2f4005a0800a8b00ded08036080eec100047c801c080003508002a1185425009808026dd00e7dc8040afc08c013209847800600800a9f0026e880b60b83201000004801e036e3001eac1f464023c02ba9c01b60873321000058807e08016d304175c8016080069d0cf210803c0805f65000438801e3612e4001406fff4008a080080f006460805a0800185039f8c804008001b70130bc80300418d40138080dfc7000b6480120800647003c78800e090a41d000044800608014d50408d08040080153d0f12f0800e080ebb1000ca480100812bd50007ec8038,
  0x8004b109da04801e08005c903ad108060080038f041d3080560214c400600283fc0070283d6400120800047186d2084401df4e000b4080050903a9b88010080021d03f3a8803c13e7e000561ab68400720800815046490807608029e900690c8186080238f03e29880b003ed3800160801c8106b97c8008080220306ef24804c3de5f4004408146a50007cc80a0080c25d0001d48060034c44001a0878b3300009880284131a800063f0d2c000e8a3ad000cc146b48002e08002410aa7b48134080230900104c811e080011921aed880060802a8903713480329ddd88005a0fc3bc001c,
]

theorem S0 : RSFrame.seg 52065213000000 52065213997642 0x410400010510500114414114500004514410014514514514504104514004015515505550505145114104555505555545155151114515554554554545555455554555504555514555554555555554155555504514505555555504155111504554555515554155515515555145555514554555414115555505554515555555414501514554554115555515544515555154554005515515554514555554515554514541554505155514515544540555550555555554550554554555555455515544554544555554545515145154555555555515505545155554555055555555555555554555555514555555555555555515555555555555545554555555555545555555555555555555555555554555555554555545515554555555555555555555555554555555555555555555555555555515545555555155555555555515555555555555555155555555555555555555555555555555555555555515555555555555555555555545555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065212991808 0x0 D0 7531 = true := by decide +kernel

theorem F : RSFrame.finOK 52065213000000 52065214000000 52065213997642 0x410400010510500114414114500004514410014514514514504104514004015515505550505145114104555505555545155151114515554554554545555455554555504555514555554555555554155555504514505555555504155111504554555515554155515515555145555514554555414115555505554515555555414501514554554115555515544515555154554005515515554514555554515554514541554505155514515544540555550555555554550554554555555455515544554544555554545515145154555555555515505545155554555055555555555555554555555514555555555555555515555555555555545554555555555545555555555555555555555555554555555554555545515554555555555555555555555554555555555555555555555555555515545555555155555555555515555555555555555155555555555555555555555555555555555555555515555555555555555555555545555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065213 * 1000000 ≤ n → n < 52065214 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065213000000 52065212991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065213 <= b) (hhi : b < 52065214) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065213 52065214 RSData.cov b hb hlo hhi
