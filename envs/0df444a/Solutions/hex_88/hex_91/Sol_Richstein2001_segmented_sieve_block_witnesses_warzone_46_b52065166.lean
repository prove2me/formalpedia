-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065166
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:17.561535+00:00
-- url     : https://prove2.me/submissions/3eeb4c74-dad4-4579-88da-b08c009470cb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065166. Every even n in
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
  0x2140a0008a07d534007e08082610008f080f409b18650000188002739e640046021918002c38dac0000a03237c0014087a8d3000034800a080130d002550800e519a5400280a335ab00000c8042080006d08001a50ba78100ea08064c10022bc8012080a5d9009678803c01c2f0004e08001cd00a3ec806e080843b00b648868a0807b5500e64480a80800a810017fc8012080036d010df0804c080191b0145088024080007f080044f070cb1008408000c1022188802a08116db000b64805408023e30007ec81be080079d1de330805a0e4554004e1eba2000301e50000004080020b0e03b880120819cd300087c800808006ad0027748028d6700400200807e79001c548010080015b014e8c8018028eb400087af22400540800cb3001d54800408313130009e4805a080751f000db08036080266f0ff8c4800c032ed4002408010250439a480369848b800240af050003c096258003c0802f29002d009604,
  0x8005993e788880060804b0700c54c805a05c4d80084052260002a4634ac01920864a8f0000d8831a0c7ab8d00000480040435fc000810000b50a44d4805208017b900745880200800bdd002438803c080357d006800804e019aec0052084c9750000c0810a09017fd0000148012081ec3b0000f8803413aa60005c08025810af58882e208000c7080021d0441c50144080033b3a9b2c8076aeeb500002080017b05ec6c804c0802c690308f4802a0800611017dc0800608c3559000084805a0800f59005880804844e8f0008008f270001608001cf02b5fc800e1048b8002e0868a5500003c804808346ff0002c4800c0800bcb0016148036080580d0013f88042080052909af8c806202d1f004a4417f5802fa825bec001008029ed0192b48024671c1c0006080003d0800071039e4100480801ec101a910802408639a30000a880de08004fd006b94802a0800cbb117108800c08000e301df4080187c7430003205933c0006,
  0x80016107bb2080660803d0301915480122a9f70000a13929c005c820244003cc68af400dc0803b21028b54805a01dc4000a40a15c65000008801c0800185080055100bdc100080800175056810804e66967c002a5d64c0014201ea7400e6163750000a080340f00fb34802a192e880092080042d08004cf004ead003018c8cc02080800493027da48014085c74300007480b80805683000ad480de07b060000812d1f0000c080030111aab8801c6392400008644e70003006ac90004606d584012e0800a75227e78831608004d575bebc816a08625ff000098806408000c124486081d402b908006808135cd000788801e01a2dc006a08018c11daee88002081fd3f0000c48006080040904b818802271b73400080806ccb001504807608233830000d8812808000fb05ec28800608026cb092fa4801210ff88005e4a4c84005a08015f7001638800808a2f230000288070,
  0x8032090005f080de0807163000d04800a05ac60007a0808891000734805e080024100c9f0800c08005270037c8805009c068001c0803a87017940803808038530100f0805a08009eb4c078c8004080521f009ec480780804c93000f6c80200800d4f03a2dc801c0800db7767004802a080729b0005288284064f9004427f634400c808000df011d04805e08002930079808002490d2c002808000830d8e64806628dd6000240800c7300cac8800e08006ad042d94804c080a32100768c805054a4b400720800ae7003ce08016080207d006e1c81280807dcb00e984800405c6040096080a1a50003f0801a080636d0093948016080eb39000390806c070e18000e0803c6b035a64801c261cb40026086ab2900002880a2049d3c00a6097281700001880d40800059033fe080a8081b3a10003d080d808003f12f9d2080c624100403d059268c00540a1c6a100000c811a273c48009001ebe8006635190c0026,
  0x8021e5065af88016080003b0c7a4c80200801607006fc480be0842a55000330801e08007ed002e44807a0bc1e000a8085b03d0002b081e675159400220803b9b010980810409d51fb0000088052099c84007808041e700081c8054144a5c00720f2ef8007e080025708310c811c08001eb080046301528d007e0800d8b002138835405ca8000d00801115001260800c080028700d9f8800e0815e510003f4806a1852680030080033d013c98802a0c42fc000201c4600042cfd93c001605d75000260a2d34004608001b70d1a18811c079f6000760868e690000b480aa71eee002140802113000c1880ec08001eb03736080b80383d0001a0800679004b2c802e102ba0006e13ca9c024468d3cc00300803d9105c124830808000ef158c6c800a13b558005a092b2c00141f58d4007030e27400140800509173554804008007d301ddb4804a080004303af408048,
  0x8004092433e48014080721100088480ae08036e900474880d202294c026a020c200148022a100026084c58500007480040a7835d00000c804ecf13e00014084f2370000c8808208001c1828c3c8390080114500d4648048051114000e08124070002d8800608008597a4f448006d5c730000404e0a8005608157870000dc8016080ad53000210807408030a90039b8808202d45c01b2080433301bce081fc01abf8022837b168001a08651c00180806c5b000a348006080720700240880283a8198000c080003d080023930570100320801147003d5480220d5708003687395400560800161267a40803c047578003612ccd4005e0bca6002d2080011918a21480960800a3910e8308054080030104347880b8606d38001203f0840030026274001e080074b00c438801a080657d00023c811808178a3000354810808033f101185c826c08005931e58cc8006080259d0025608054,
  0x8000c504bf3c802607b3d0000a0806c770003548020dbf95c002a080af4f000d58800a08006830b37fc8006080501d030198802458a3a0004208000a348e70c8050080ed5b00049c808e08003f58ddb60804411d5c8007805ef88003c08007c9016d50801e0196f4003a0800823021540800c080014b01a298802c080015b013c70800a048fcc0080082bc5700009480100289a400428127d800260803d2104a4748010080144d08d96c81be0800581003b308004080136900cc18800202d85c001c0b0d8400de080003d1e7ad0806c0800515139ab882a274888c01b4129f5401bc0c6834019a08001f700b600801c080024b08003970109c9000e03f91400360da2c00004045cd80008081c47d00039880220810f1b0001ec801208005271a94c0803208190a3000134801c0659dc0050071bc4000a080de7d0011d0807a08001df080030502dcdd002e0f216000980825a45000190800a,
  0x800b8900c088801608021b3000da4803ccfc564003802164c002a080021d006c10805808005bf0212a0801408000d3414e48803005ca680040071ec800560882c9100002c802a080215f003958801c0b5260022208010250070ec8150080078b00369c802c030f04051a08001e733e55080e6c10ad400be0800ffd00d458800808008ef45b498801e080928700104c80060809133001010806008008dd068fb08018080817d0010a08090080074f0169c0800a10000a30382148042077d780080451c7800281b4758005608003770050a4803608000a701c6c08096050f6c000a08022a3008d0080122011ec0008080597b0017148066080062300280080527cf3d4001e024ba000f01029c00078080067f043d70807e0438840470022364039c080032b0acf24800c08000430967e4800a85863000260800b5d4143d48034042a2c006e49e580003605636c004c,
  0x8004814a65b0800c0afa2800ae2578a4003008005510230ac803c76d184005a434790001447823800120804ad503b54c803606e828002e080019908005cf00adad012e0814be700056081480800d030202b085708d80d0007a2cea2c007e08000a307f940801c16ae98009289036c001e43bcf8005e080cfcd00015c803808006fb075f4c801e0800e5702cfc08004abe058008c080076103d3a0800a08008a500b8a4805610e520001c08009550498a88042080043f0366e480020805eb70028a08022090ddaf00002480380a59ec0048021a94006008004c701fad480be08011f50125a080ae080128f3c7734802608003b33ca1688022086063b00027c82ac29216404ac7fa89400120800b9b399fa0801e55ea7c005812aa3400205fa0ec004609dd37700001880c89342b8002eb1c3cc000608008270099f080380808675001040808202ea7c0002,
  0x801d99001df4801ab55a18000a0804207002544805c080061f680224802a0802e2d004a98803a08028c1001f8c801e24c85800240801acf0789c0800608002590286ec8030082293d00132c804e08011d1002148800e12ecd400420800ad90161488046b7348c001e5d88b0000c65707800420e0d9c008420826c002685b8600160a909200018031e9000147c4d0800c4080038b00ce40808a0800bb900285c801a56e628004e0291c4000a0805cbf0221b8800c080e453002b50805608004cd48119c800a0458d0006601ed7400f60808fef0002e886e6261d9c00061800013400ba0800c127b88001008002410800337006409000208002a50105048022111f60001e080062f069594800e0829c150002d880224cbce4007e0ed2e800e60807993000ed4804c0802da104bf248032116f000010080ba2b000d208020091420007623e3bc0012,
  0x803a2b04ced481840af3d4002c08070ed00031480461b09300018607a40001a08028f7002aac801002556c001e080029316afd080140802c35031e98801608000ef080014b160c1500560817627000110800c351178001c01faa0003c0dc78800500fd5380408081de8d000208809a0827cad00006c836c080259f08d39c803002ea64004202c1a8004e0a9d34004422379c0036082c70b0003f8803a95364c0056070f18002e08004b1025f8c801408018b9270fdc8058028d4c00020492e0004208b0f4d000064800c164ec40010080807700543c801e103ab8000208dd459000014807c08004cd018f54805006497c002e090c90002a0ca3a4000c347d9c000e16db780070080122949234880020246a40082080004310e480803e0e089c0030080134306e584832a32a7f006a203de140016128b20002a,
  0x800fa3305a50835e081057f00018c80a408a6e8300001c802a080036d007b98800a080009dd4de4c801ea32618006801bd88008a882f04007e082411b00077880640df260003873b65000188afd0000520800eb73400bc803008047890006b480060831dc9000330801808000e504d7c0802008005990cf08080160835a3b00053480449c40b4000408011d7014ae480240800017080023397acad010e0804c2d01356080e00e40a001840800251018fa884020f090c003808000591f92c4800608046330113c880160802f290a5a2c800c2d8244007808096a701017c801e05d948002c0888c6f000070800a0811a3b0001148050080025f010474804001c47c0026080027701a9f080ae08d01c0046043128008a080059300d98c800608006a31aadf8800e6ccfc4029a0800be90068c88048080469d0015b881f25f509c01d857024c000e0254c8006c7497e0008208000bf0389348140,
  0x8034d300160c8016082308f0003008006a23744002608008510026f880160802add000f3c803208001f704611880b255bfb4005c046a3c001c080083f3b10e48056080213502568880901fa00800a20800577006acc80dc08000611ad8948194cde2bc00100801d9f165c24823a08000d31b9cc0807208012790011dc8024080017508005e701b06d00320803f0b000af0805e0803491000534808c0853c4005e08010af001e608092068714007625fb90001a080e1b500050c807208001fd0071688010080a24d0005b88266114574012c0af79c000a08014d50d45e0800c081292f0006d8801808005b3151ed88014080af430001f080a208002418ac6a4815c104b2402be08001b708002b302c5d900180708680022080022302f43c80361ea818001e083b5c100014480482b9c5c00061bb70000140801b91025328801608005d5023034804e080011910e2d0800c0800ae702a798800208008bf020c8c801857175400ea,
  0x10d4d4001cb9f9f40006319e180012080481300084c808c20db6c00420d5158000c08338ff0000a0801c080244100dd8880061c056c000ec8ef40002e0800c830040a4802c08979570000ac803c08007d36e01d480540874ef700002c82e6a99920004436bfa8004e0bb7ec00540804261000d9c8022080307900e4308042080ce2f00270c813e250230003c2954b80278080038b099a7880b80801d3f005bc88108081413d000b5880a28d72fc007e0804997000618802ca1aa70002408fafbd00002880160803dcf00f51c8020080f5470014d480960802c570991908018525380020a083a64300008c814e0800dbd00441080f608046cf010c5c80120800305015240803206c2cc00284b51fc00fe0800dc746d810808e084addd000354831401ca3c020a082f2810002d8800a0803be104c04480062af198000c08002a10ea480807e081423d0000fc8002088180002a,
  0x478f8002008116e7000118809a019fbc008c14335c002e080028dbdc900808c080099b0102988180123e0800b80469c8017c051280005a08038990006bc80040403a4000608001d300f0a8801e076c5c00420800a9f6e3238806008011e70038b8806e080546b0288d480c6080a5a70013f0802e5bfa1c01220940a5300001083f008002ef1b48d08006050fec008e27cb58004e0802fb3055be48050085a5c900002c80160218400048d60c50003008005f3290e5080fe0e0c2400100800b8901ad9c8018174204001a080c4610025d0808e08009051145dc806e04028801540225f0018e080051524e03c800a0aed800080952e8000100de7e00042100000b08000c58ff7b50008081a93f00037c803414d17400322e9f0002340ab1b49000008819608000b30fe3948324bc057400326d87c000282873700018071c400002,
  0x8005572017ec82f4080116f023b448056080cf0700050080120804d9b000c04800c080218500841c805208053fb01ae208038080a40f001c30800a028fbc002c0803cdf001a24810628e738004e08092ab0029dc811a0801d7511812883a808000bf292908802c081d1c5000740808208017770c96cc8050080df87003d8480300800329293dc4801203815800120801b41013ec48090080686300261480162a73c800da032c5c001e29a538000a047cf4004e0800565080074f004e49002603898400ac029694001408009a90a9484800a4a8698003e157edc0078028784007646dbb00174284a78002608112ed0003ac80fc0cb5333000004800c55cad400ba10b00800a84019c80070080064901ed9880720801fa507caf4804435a3dc01ba047d48002c083d45700007080ac08000a301b64880b406b2b0014c080b43d000bc8810c2000003d5a840c00c08587290001088060,
  0x35ecec016a03741800a20800a6300e26c8018086af40004082fc710009cc8006051c0000420821cd10002348012052de800a8080127902b72880a4084baa9000040803a0807edf0002f48084080076d16815c801879da0c006008150010006e4806c080016705f48481a030b9bc0024128434000a0800277376e6081040827980040347ce8001404e95001140800251153988822228b4b4013e0801e4d002c788126080052705b624800a0a621800060461ac000693d4d0001e09b5e4b00000c807808018c70110ac801408002230800355008bf501d42d7264004608002cf01e13880126654540008202c3c00540858d4100028c80e208001c9048ac88060219c48002c080d2bf00895082340802911001898806a0a4bd1f00000c80901d31b400560bd0e80042794fa40010023604001e08024f50146b8801e22c19400300800f4301218c803c,
  0x81d8010000c48046080033b01c5788014080235302cf20808808008bd0046508048080006b96e640812e08000d305df4481de40d538006008025f701e6a880200803fad001888800c080092b02b1f0802e322eb4000608289db0000d880262e171c001c58ec9c004e0800427017808800c141630005c0f75280006053e04025e08005cf011e3081c00844141000450805c439da8007608e674004402e96401cc331a94003e0800295080033b0168b1006a25d274005c080013346f924800a080281f05e830808a324564011a10411800de0856b25000054802aa8fdf800308347c8001a4a82640022085560004208006b9039eac823609816e7000010807e080037100aa8c808a08081c7000560807e032ee4000603a3b8003c080019908003b300eba1003408001c10095e88002a955d400f408121d50001ec809008001b105e1c4801408001151e5f44818608420800ee,
  0x904110006c0454c801221a9f2c0052102cf002c0080d58b002230802892b0e000180227d00036080187f00a77c804208017bf001740808608bcd0b00001c800a054a2000060809e4700330c801e06391800560849df3000044809608382bd0002008018094ceaf000010801004a130001803cd8000b00bb420040e21418c00c00b7e8a7000004801851ff4400100800f0700d1048006080004f08002090314e9003606c21c00300806689000d8c807e080076d01296080140827d7f000148803c080085f0304c0806ab9ff340168080b2c70017c480320a8b68016c0800df3014e20812208005810c7d5c80220800139023478800c0d4640001a0800af1017a5c806608021a1037fc0808a0199c400520800071046e488024080993b000240801e0801337370e54803805ad4c0060141ff40034105ec400da0805873000e38823a37049c03a6d368d80032,
  0x80309501d6e080062cf6e400060800cb9003f0880060801f97005744801e254e000046080007f08001f309dbfd005c080108500c434800654a930000a086eca7000054802a3a5b8800140800f9500a46080300801e0b0128c08036080017f01f0b4804208010a550503080162354c4000c08012fd06306c800c0800ae700321c80142118dc003608059e30023e08028080008903e310800e08003df4ea31c801e02ee88000c90aee0003c080058101bcf8802e303fcc005c04af1403126f3c10048008001b1032d70804e0802ce10135dc806036898400100443040018069fe40006080f1e7004a888050bd2ab800b8080029300d7e88056702254003612535000100806b110004b0802c0808285000a18807c081c54f00042080181ef1b0001e0801445009354814008070f90014cc8028080038f08006cd00743500bc0800e5d00175c8012a7c42800460800989002b74802408016c30c39548042,
  0x80332f01d30c808e0429000014080cdd900174880406c52680036037d64007e0804f25005f10802408000710306d8802c080025f00a090809008006ad117c50801e26cda400a60509e8001e08051a300977484041ae9f4031c08001bb00b88c80e61ab6a0000c08429ad000118803c0800529022ab080523ed3cc006208004bd086f38803c8b6cd00082090f6f100003c800803d97c00106190d40024298c2c00aa0800a851f23e080821b095400540879909000174804a0803ebf000b20801e7ca3d4001008161f9000ccc8018080033b00ae0c8032080325901ba70803601fc1c000c01ef5c002e852e10000c092688045608013d90013a484f20801dd717947880364fa3ac004e01f860004403368800422e6bc400640800b890182348014080cdd300377c800602dc08001208001a305306c802a080133700316080780c44500048,
  0x5327c00028080004903d230802c080b56f002de880580800de53f9198800246096c00100f3f3c000e0802629000fe8819608049df00150c853c882d1c000c01fc0c0004261b0400180f39cc00367abff8000808001eb011eb88034019890006208001250b1db4804821f6d4004803f704000a6a2ee80012080032b03e5ec801208087dd00f0f080a2080007f045474800c0974c4002408001a5026bec8002080da290001d88048081d41f00018880120c118c0412215af0000e8bd00c001e080155f00a2c880700c1f98005a080004708000490bd025000208000c1080010d01366100120801609001a2c80d2080044902c3f880ee08009f7006ef482fc1606b400460f9288000cce4660007e02943c00264a58380078081bacf00008880160c3564003e080183700128080060806467006d5480480810ccd0006048054050e04001c15ff9c0074,
  0x4a4eac001208000ad0b0f408032306c7c009a6631c801d608231af000d248178080544900927c8030438a5c0002486bd803422c087c000405e3ec003608000fb08002330a98f1002608380b10000dc800a08227c90000f0810e0371f4004a080653f0054e0803a153444000c17669400ae080013d01ffc88014401e30000c069fc8005808502bd0001f8801a0818707000fec80c606d9b800700802fdb006ee88030026e380032abe644002808001330b78c48164081731b001fe4807c106df40060080474b00063c86f608233b300061880bc06bc9000340807c31010e7880de13a5bc006e0839d930000d0801224dbdc000c0805419001d2c8010080e63f0001748042102090001a0c8bcc001e03ade000969f28c4003008008530045f4803608006cd00d658800c080062b775a908006056cd4002202388000b00801d7d0128e08030,
  0xcd0840001e5484ac002208001c90561c080420a5ef4007e2bfbc0022a02cedc0082080327b01f75880140805bc90010c0800602d1b400460f12d802660d4c4402da08000b51e3ac88002030c6400480801ef70033748028080305b00b57480aa16f2d0002e08001f301806c800e0800823002d6880282ce7e800260802fdd00094c801e080692f00d8e0800404969800184ab4b8001822f9f8002408d406b0000308042086285100006c801a01ed4800b40801ddb004330800c0ae2dc300000880168cd0b400a41670b4009acf6150030813b400007e1c3b0400b4080e5a30066d4831208039b304ac68803021b6180010a34bc8004273dd54001208051a70003f0806601a61c002c0a6664029a080642b001298805a93f904001808246a10000ec80040bc79c0018425e74002408585f500006c8018,
  0x907591000044804627d0980042080006b22e5c480860283280100083ce4d00049880421eb7fc000208018a70d6940807e2e6bdc003c0809e1700093480ba0849b590000f8804e08284c00b408cb3ed0000448010080886700174c801a5b0e8000940f05880078085a5710000a880e4080cf890079e0808408016c3000cd8806c4059c0004a026914009c1b367c002a0801b230426208166080444b026ebc86261ad548000408082150022808002073744002a080b26d001ad88006742b3400780813ad70001b48040080529d009abc8002080fee90001888054080077905710080100704a0007861a8b000800229900156083576b0003a4803013c78c003408168f10000cc803c0802a2f07a25c802410d664006c08000bf173fdc8018080009d08001a319584d001208b0b00012760eb4000608011fb02b920803c0805a1300e7a88050080f1fd0044f88064080abc500198080e0,
  0xb971800600802a6d0155b880a299fc6c000c08055c9003a44803207f6a8004c0a73a0005c0e45f800163fd9440054542814003822bf1c0010080002f080006d536575001408022bd00f94c8076835d70000c080021d1624988018069e280096050754007408014e70018ec81ce08019150043b8801c082fd2f0003c0806803e9b000945f25d800200215a8005a2f7f3400601592e402ec11412c00200800557106634802a03bca800948a660000181234b000d2039714001e080081500585081987161c00014075c28003c7f1720002a24a87c002208000490800377060f790006202dc4001e080001708001251ad841419aa2199c02620800185028f088044080094d14bc40806606d5ac001c185424001e056280002408065ff000eb8802c087d803000020800c0809f2f00293880300800bfb001eb88402,
  0x8085db0106d8804c080d5c10032708056080550d006e9c80960800d1f061fb8802e04f1dc00540f54fc00060235c800302ca5280002080025900e114807c02f46c01680802195142efc82606f08840166200490019a080021d010ff480ae39afc0009a215d3c016e0800685061fb0800e0817825000fac800c08000c16e29f4803a0801b41007608801a1c05dc001e028868007608077e9002fdc803e13ad5000ee06b6dc0014080155f000b2480100636e4000eb0173000644a2cf800f83f914800640801b2f000c30802608003fb0039348204080538100031c8010080044300396c807a389d08001c151cb00014526ef8036008601801620800cf1032ac4814a080048b8c5e70801608004b101dc0480480435540024080150b000ccc805a01ef48000608007c9002334805a080085d03ae488062ab90a4006a080005908005270972010024,
  0x805323009404803a0807a230009d880260be7e030000048022080e9b9000318806c08012470467d080206f8770003a01a96400260800d791fe350801804ee000066080108500ba44801eb372f8001c0801c27006fc080d2081bb8300060c808a96f9d8009806d91800480803a3105e2f880300802ba3006328805208013570154d4808603a55800ca81fe34001e4334880008080003d08006850589490084080013300faf08004080125f005c28800e080dc93004ba4804614c520002c0808dcb0005d8801e6984740084080050b0169c4817803771c0008086b51f0000d480040801a170110c48048209d3c037e080e72f000cf082900800dd30591d080300800223024a30802e08014d5002de4802002ff44001c0b8824005008031a905980480487eea140048080999b000d0480426a8778000a07d5ec00240801dd700449481a40807219002e4480742d3034004e080c7cf0088308054,
  0x287a84005632612003700ae90000aa709d5c00580360fc000c08077a7010e548006080058f08c028802a08004ff36576c809203196000f608184150004648058080094d0243cc803845454c025c1d76840002080543700891880220636cc004808387a300030c80140528dc00f0062534000c0814cf5000494806483c2a40024772c14000208003a9080046900b811001e08c53fb00001480a0080004f08000ad83a9b5000208021350b35d080167b531c03c6080c685000168832c12b800000c0d3988000a0804ed103561c80b4080098900c45c8014020d4c0006119c9800160801609006834808c0800a13b5af44804c086f8c300006c80320f5a0800cc318f20002e09c759f00000c809834b50c00520a04d00074cde2d80048087b61900002880b4027dd0005e080e84b005964807208010031ded1080b40800d4f0e119880d80654a805c6,
  0x8001b719f71881e008003cb0a4de880f0028718026a9396ec004e0800713016af881f2263594000a64b060002408001a50298f8801e080056523ff048006080481d009e70806c080092f03007880360812be30000e4802408063d900167480600840883000114800802cc0c002408006a302576c80403314c4001208495c1000078805408001b10589e08024080768b0094988020042b38009408051890022b0801208000c1080022d01491d00500817e970006148010080051502889c80720803eef023508801e08008c31ee2448036022c8000664d7dec00da080023b3cbc0081de08000490ef04c84b80291a400720800185026b70802e0802861011064802a080013708001bb030fc1000e0874fab000044801008038e10031ec803e059a08006c0801fd301a6308012306944000a035c58008c08014bd073720800a12c8c4005a080069d002658800c058980002a916ac400420804b31001f38804808000290d5a9880c6,
  0x3a9e7400340802c57024c3c800802cfe4002e0801d9905b4d08068062b4000780803215004bb081920802f410226c4801e03e230026202a6240060080275f000e4c801e08005cb019410805c08000a702c338801c0800503004ec0801208001cd60cec4802a13f3f8001e08002d7013e84803608076850003608050124e80002208026d501641c81dc0801e0100d49c824a08008710b559080de08000bf08001253872050032080044f00b0b0802a87db5c002e080003d0754e0805008001a31db78080a242dacc00240800e870010b481120801afb08fe5080ec0854c730000b8800c0807e790029e0801603ccb4003c12774c0002080b7470091d8801008041350083b88044ae19f000ea01995400e20800397082f688036080058fa067f4801e0801b25066c90806208000710a6c348054080061f058ce4801c787f5c0012081167700070880080977680052100002f7aced4804e082135b000a3880e04197880228,
  0x39caf4007808016cf12318480d0144ffc003830713c002a0879cdb0000288040080060d11bb788032080c70700040c800a22e270003210ad44001cb95f2c01100b518c01628fd55000d808035b702b28082ac0eebb80414080152506a100804c0810df5003e288024080fb17000120803608026690cd9148006080a60d000c48800805b9580048059d28003a2ef0440050080060d02f93c80841a869c00040aa844004208044a10033608024082d32300007880200a6828000a080139d0024fc807808001df04395c803008005d501e6cc80840a6014004408033c100071c80c60801e07000c288078136b08010608007bb0b23a480840914bc3000024803ea3fd4800be1f308c0060082ec5b00012c8084080ca75004a04813e080016700e358800811fca803a2080276b009c8c804006c8dc01c4080015b01432c8004059cdc002c08d2cc003c,
  0x148d0400320803dbb0018b08004020d4800440800a3d0fd420803408025430016c880780809a4f007848855a0206b4022e08683f9000188817a0800095080033504660500842f8694004c08020c30037a480240228fc0068080335f01c10c800c08011f509da44800a0800b15013920800c08098f9000948801ab692c400240a5d6c002e12b01000200f8e1000520800dd3162c24801e080855d0014d0804e080145900bd3c802a9347a0002c065288000a08005b301e6e480020809eb30007d0801e02f6840034076a7c00ba140358000c0582000048081193f00015080d208000a725c584808c0b663c06dc080cfd1001d0481740806dc3002274800e0801b371fa4f8804608007cd00251480560800de7001f40804008000df08000e51e1ec1000806299000162449bc00860801d410013a88004410b50001406d0e8001208002f5038a7c800408001bb60f204804e0800029706e008002,
  0x92a0d800200f1c18006026b268000c08009ad001ff08046080064d0eeefc825e080143b006a988348080043f08004b100da59000c080214901a2208062085ca1900003480522c0da8005a021804000c080022d8ddf14800201b268002e93795c003e035950002401c70800240810d9b000440801e09463c001809b9a4002a080023903bd8080be01c2b400200800a2100dbf480460808e250008888012080250106695480260b6d58000c24abd00054080cc4d002078805408001f3080020b0142a100360c71bc008237533003c8080132d0316a0805401cb68001e082603b000a3482e80800097080016703411501aa4cf8980024687b3000040803b9b0006a8803808019c704df08800a08013490d776c804408079d500699480402618f40020090bf9b00004c80421fe7580004080044f65a390804a0cf35c00be0e4360005a6b44ec00060800db708bb608006,
  0x2793400668e2c280058080038b006d38801412ad900082106fbc00200837e8b0000bc8010adf84400060842ca100006080540800709003738801803475801460800d8500253c80160883b000482e830000425b004400380b31d40046020880000608096310009248066039f1801040803a1300356082da08013bb0112d4807e378f30006e0801b31000e548186080033b095ca880e8080009d0367688138081a64b00013880240800737009780802a147594002c0f78a4004003cb9400207c90ac0084235574002e4e99f000140fff68002a08135590000dc80762799780002082fbfd0003d4800405a0fc008c08409850002ec800a08002813dac10803c0801085001578800e10001071bfacc80180846ec003c080743f019a5480469828d800380801aa700120880521bcd440162dba95002420cfe8c0082,
  0x8063f50009a8804a08040f700b8e4802a481c40002e08033730694ec81ca080293f002d70807e301f6c004e08002a104d0c880962b80ac02329b524801dc10000494fdf30801618435c007409958c300001c8004da7da4005a08054350028e0805c0a706fb0000088006081319500076c80b208007d30140b8803608016b50b2b3c8006080189d020e8080cc355f08001e02229c00381cb02c00520800b5102d25880c20f3b6c00d0080008908009d901cdad000c08012bf001f4480c6025d10001ea620e401140800ae7099a74805601ebc0002e471b3400447eeb9c02261b48f000063b2e2400080800c2530ab148016080c18b000b28808021f50800a608023dd002d9c8042080095540a4188038081a34b0001b8806c0e5130003c031a9800663096ac000a0819f03000168817008eb5b5000038812c0805a1f00052080d213cb7c02461321d0001e,
  0x851173000030801208030d10075e48134080763d00db048130080078d0343d480d4b703c4007608000f1080028d017131002a02a12c001a06f42800280342d8001208005d1003cfc803802cee401803dc79c0004080d2fd00054c80080807e9d008a34803c340c9c0046080307907ba98809023314801280800751005758817208011050017348342080035b0f76b0804a080e95f001174800469df740062080038f03f4d0801c080074f02b8488054080004f02fd30803e080236300301c827a24e8e0003225e614001e5ae840001608050e30008348044575efc0052022b7800cc080064908006d90029d100181691a000381a5ff0003c080113934f9288102080013d080018d0327d5006c08012d100312480520800e6b0186a8808a1bbd5400f808016af00dc7c80100831d45000054801e080020900dc38800819eb0800240800293007f00800a080010107f2b483568ea5400028080153d0cdcb08024,
  0x8011d12dd1d88118179058003c082124d0005a080fe0e20e401261e9aa8023a06f094000a06447000240479e8005476f860003e0b890c005e080055701b04880260806e4501867c801c368d3c0018677ebc009c0800d1306327c801e039e40001e080004308006f1042aa5000829ba74000c22c9b400468e48b00048080071301dac080060800377080094d00507d005a1b5280016808002ab0d0d7081e214b16c004608001990664e08044080169f00207880cc054140011a0806593009d3c820e046230000e0e269c007c4320fc01281a18bc007e080609d017ed080460801543003624801208000e5016fe080060802e250025ec80304a1eac003c5223b400440800f4d00305c8022086e5000120802327009a8c80620bd26800f0b398b8001616941c005a0800151018a988002555e6c027604b5680094,
  0x812fb3000a5080140800f0b0cb54880042b40400006116a0c000c080121d006ef480080801f6700323c802a03b3c8002e04413c002a4db278002a083387b0001d4806637ada80014024ec0001e0800649909af4809c87484400520ea138016403272001f6081c89100030c80cc0c21e40008033b8c001205a39800640803143004560802a03b2d4000833395c00fa0802905064668813a0801709008dec833a080079f0398a080960673a40014080240502191c801e79d33000520800bb751e66480320801b9100df88800a0a2ce2900000c800208023f311267080301fd690001e0861a400120800065080008b263271001208010b1003ca4805a353618000408699ad0000308032080f58d005ef4803403324c0012d3ef6000a2051d5c0062082463d000928838208000c50229d480141a089c001202b9d8000a99f32400b6,
  0x15f2a4001e060ae80016080007f08002590cd795007808008515502e4801e08012bf079770809008039a10361b080a8080b6db001020800808001fd00fb90803c08001eb06fce880b40801697002ad0802808004099317a0808008007eb0d23a08010082154700018080620803805061f4c810c08e77db00003c81e2226c6002be968ec40202080100f00d920804a0800e2100bd8c80acceae1c002608006550057b8800a080650b000aec80080332fc0030a5f82c009a0800c0b1b40b0802a0800e1735dbac8012080122b00e508801a084c663000254802e080099b71575880260805873001d2c805a036298001c080128f109410800c06af08001e08001f3028d948030080013711f184805008006530062d48034093f55900000c805613baa8013c08036af0488d0804a1aff9c03c608055e700b1708004557688004a1db6c40088081117300015c801a0b485004e61f602400ac01ea14000c5e41540012,
  0x44bc8000c11f850003e19061c00300808ba300256c801e448018062a042c1401540805c7d000594801a08002f900c65880040816c61000720802a0805047000f3c80020ae8d8001c0800101080041b03cc31011a08000d3016824805a23044800b6023fcc0054280f4c001008002b30419ac806808c33a300009480223d0e6000240800469040f9880182b30f8004e0e5b3c00480801229016e9c803e080229f001780804202ba5c005e0800161046ec0806808025d9011f9080040809cd9000b588020080b377008af8803c08037ab00103080121964240646080047f4d9a0080024780c4004e08099cd00022080c039f260005a097617f000014801e08108d900023080123f6d4c00523e032800f802d54800662daab400520248b8005a0803e3300ec1c80060811eff0002e88186080022d008c7c80388f08340018080151100e50c800608399cb0000b08036,
  0x80048b006d2080081c811000a6088c7d10000e4803c08009710c08f4805c080025f00b98c802a080055d084f40804c42d4880002080389903d874801808083a70020ec80604409e400280805bf30021848012081f55f000540800e0801f0f084644801008238c01080259740014046dbc001251a2e8001e7af8b40004080051501b6548114081ecbf00029480b4083def100003c8192080009507f6b08024abc948070208004fd1e4a6480420800e75178f208006167d84008c4561b4007e0c4cc0001e080268f00844480121dfae0001024a74000080800c9501c21080420861ab300004480041095e4001411374c0064080271700063c8002088a3490000b080181d00000066039a6c005e2ee0a80032087b4400460801ca5014268806e6f736400220801c27194928802408041770006608032154ebc003651f910011408232070006288130,
  0x8096d3000794800c02c77400240823a5b00082482a008266890001cc83ae0800443297e48803a07deec0012370bf0004201ff5c0038080010f0318bc80166a0e900006080cc8b00060c803611206800d40802a65006470805e0801e95037224802416e174000e038bf00016080183b003ffc80ea08001c908002ab05577101b819be60000a5cf8ec00360800c61005b2080140801319001af8804612ad64001a080006d0800209064cd9004c080008b08eda0804e080005306b3c4801815cedc00d80265a4000208269bd0000a081d8272f7001b86df54000dc8c66b8001ec74664008008000c504225c81cc080010701bf6c8002405590003029fd10004603b394004e08003d100568880cc9b7c3000ec019cb80100439cc800380800b1b00246880720801421004da480180fe19403940a1b5c020c0805c2900d31c800c08030d70044d4805e,
  0x3969800ee09b43ed00000c80c213cca8006408003b3a915b080e44f24c80270080357d059f28814008096fd0002c880c60801c450f3a0480ee080002909ff60817c0800c2500683880b808035ef07bd9880721feccc0018080085101ce84801a080473900a4f0800a100003bd17a1480205caae400040800bb700884480384c2d5400de0ae71b900000880964acf5c005201f9380030080c437002c28805c0800b473f448082fe01d754000e084cc7b0001e88090061e38004608000bf03f42c801e080008b09a6808204084323b0001388074be681000480800493004700801e3460cc04d8080100f06f294800201c690000408069890109388036021f3c002a0800d6901a958807e076494000c080002b08002f93c051d001a080259f0d6f008024080abd3001198807c08009c7001bc0802c0a931800120b94ec008e08e7175000018801a1639e4016c03882c00e4349f2c00c8,
  0x802cad00255080147586c8000605f1c400ccabf64c004c1ca1b401161ad2200064080c1e70005b8800208008052a233c805e080116f00d7e8801a2ab17c002820fed40024d342bc002a07522800d2031e2402780800acf39d57c800608000fb015748800c080335f0005c0806c0772b8000a080026b047694802a080021d0800709006f01003c0de7680060080004708000c1839d79007e062f0404980800b4702e824800204db18000a7ff824010a04acf0005e02ce74001a08001bb0800295059c810066a28384002218fd50001a080086900260c802a7cf318001e08ca59d000034802e0806c9b00cb10812e0800a7b6caebc80640800da3009a7480b60800fb50019c08030039760017408038e3000418800a0815fa70005048026080157d0292488028080094f043008803008004492f39588024080747b0004e08026080319100122c8060091f4c005a0485600084,
  0x1c2a88000c4dd73000040800337080043f00814900540809b590039c0803c0801e3d002f2880020802e03002e5480de08007ed001c18803009fe98004008017cb000b5880540805aef00090080180800dfd013c50807e01c13400062101f80042081002b00209480367b79980026080cf550007ac803c5282d4005a080030500e3208082020d8400060856cad00003080240804c4b0003d8802c082f02300013080400f88b00006080010d00d5b4803608019b5062a788024080275503b6d0804208004459c9954803608024af0c1680801e04aa0c001a08015830c4ab0803a25d0ac00260800d1f1036f080e808013192518808044589378009422cb90001e08015c10131f4824e4478a800360812e6900045483eab30f18007e0a9b14017202f238000c06dd40006c080061f6db9d8806c08016071799d0804217124c0080081437d00032c800694e980000ad2fc24001e,
  0x46953000809c04d0021c04370800a80800dd3001ec882161505e400ba5e21a8000a08197c90000b4801e081732d000348800c0800209057360800c2fdd380018080403105a978802a0811087000b04802a05b5f0001204cdc4001e08007d38c799080127c370400a403330400120801655001040803a0ba24c0050074c3c01b00800f4f013d6c80ae0808d850002f081c6083058f0001ec81d6066fe80010045ac80012073c5c007452199c0034366e4c0020076f3c00880bfdfc00c0080a691005334804a0d9040006408168ef00091881b28e4804002208005bf011a90802408055c90011e8800c080d387007350803c01dbc800548d2670001a05846c001e03c6e00082080010d080016706a7350098080191b00103c80b43fc454000a080048b004ef0854e0800e4b00cb0c80780eedcc000a08000c101ec308044,
  0x467b7000466cf174008a8f87d0007808007c303b40080fe051f7400286a6af4004208006797c8c90802abc9d3c0018080dbcd005dcc80a4080d8cd00010c80180803dbb002d4c806c08052a50009ec806408000a3033fcc839861f10c0072424e80006a0803df305db4c800c0871dc500006c800c083180100068480a40801df50648c480100801d7b000984802c06c34400364cba70000aa685f4039008003e50093b480b00d3b44003c084a23f00010480940866f4002a1640b8000801e08800060ff8a4000ad390f800266c84a4004e027970004e08018eb02942c80600f4e8c0012027d700088080033b0061e0804a083a12300047c801c08000df0428c48080033bd4034209f33ed00001080781c6a2000520850d3700009c804a0d3c28000c08000b304f510808e080285b000774802047d44c001c02e5fc0066,
  0x4fdec000c080022d07eb4482281a9ef4004e821ae0001c0ac4e8005408000a74bdbc0802029c38000b2080084135fa54803008016970016bc817404d75400c843733c003a078a50001408000590bd6288004080556700066080860c4a14004c0b11a400620282c8004e0297ac002a063c88001c08003cb8eb3908018415f200042080050300459c83b620f990003a281c9400d21c1e3800020800dff00139c80488c1154035e086ac730000a880800872c3d00006880f608587400165b1fd0005c2b44280028084d0e10000488020216958000615aacc004e080033d00ce808018b4ba70001203005c000c0840d4700007481720803d1f001710803002cf100026058f6c002e08020ef014b38802c08014e3211fd08090080074b005a10806c3d0a18010c3b88c000500810f750001a08048,
  0x40bc9000185d9de0004801d7f0001e0b2b84000e0804fdb001f58802207d754001471e7a40060080715d000f44800c080074b2b242480761a0e68000e080014b00ea1480582b500c00481d8adc001e0803e810011108066080059f00717c804206d1a0004a080085301630c8166080cb99000300802008012d101fb408004031ed80066080166905ee8482e8080006d072864c35a01e8b801a4022e6000080911b95000050800a55cecc00320800347311ca880120492bc000c07c9fc00186f5d44007e030f70005a08029e300c36480542ff7140040080835d0009cc801e193a2800142109700022100010d044424800890c25c00120abb9800160800a6185fdf480a4169e34009044911403ac1676f4004a0803aeb000638806a0345cc001826e64400a8047acc003e3d58080042,
  0x6ab0c0068080564b001ec4804608039af00060080200800bcb06964080b4080406102e018801c08029ed026e208056085fcc0042080323500df70803008057e5003fd080180800be90240a0803a08001850282e482663513e003a8080035500edd0819808942fb0000e0813221409c00e22869c800267bdd54002e01eed000600801337002a308044126b08000a0800ddb11460c8018799f4400020801169447040801c0802bcd000fa880264201e400280dc80c000c0800281005f4c80504ad4ac003c0a34b4001caae43400120800175010e60811a0800ae5012bc480121618980014100007f05c920800c02dc58000408004cd15c24080a808000350acd70808a080582702c4fc80c808d3f19000064880a0802ba900056880240802c0f0504d0800a031ecc001a071638004e529154000402679c000c27bb8c0092080056504e9f880160813c9100063c8006,
  0x1b8208002c1aa0b000180810d1100040080340800eb10017e8805408245bf00027080363df05c006e93ce780010190788000e0803419000ee4805208043f9002e6880d408004cf0078e083c0080e3fb0009e0802e0801a6b00bc1c801e080c8ef000cd8800c0800d557f3b9080da080cd9700298c8088080055d002bec8050082906b0003f4818409c9fc003c2ac4a4004e080229f00e7908002080b49500065c802a0805297000d188004087f30000c0804f19001068801208013270b87348068075d9c001003ba3c006e080d48d000148804808020510bbf58803c0800b3fb57c00804e0c0f94f00000480c0094a8402260801f670877f8824608005111814ac845c086962900005480020800b29005c30803a082253b00014480065dce7000120800f25353424801a2bec98002e043cd4000e0e2700007e080b1f5000e84801e66662800360db6040060080061105b364804c080008308002ab03de3d0054,
  0x80046902b4ec80400358bc00020310c0000a361fec001208018df000af8804408001d3200f80808e0395f4001a07ce10000495aa0800480dbe88005016a4f8027009057801b4080012505b2f0803c080c1bd002cb8804a1e4d8c000a01a97000180d97a0005a0810b8b00026480d803785400380801181024bd48004080011b08001c90b8eb5003608003a90b947880080504880018081ed670000f8807c08068d700f420803c0960a8003808033ad005c68804208001610bf93c80ae0800685901748801210c16c003c08009a9087d64822202739801262e8974000a08b0c800301fff68000808ce89d00006880dc1800025144030805a030894000c3cac44003e0f9c9800280800a850483a8806084f8e8052409086c5000010802402a058000408b09470000c0802c085dbb30000988010108eb8001a082e4c0046,
  0x8012cd00d608800204008400300652b40046d9f488002a080035927c20480ba08031990107708008044680000a132294000c080031d067ee4801e029a1800a408021d704c850800a0800c7306e88c802608040a300ac9080b408009ef001d1880960823c95000c34824408008db031cec80489e4504008c08003e5060e248118080619300051c803608063770075f0801843c3e0001a082bb6b0003ec803c06ebc4046005a36c01ce022a8800184e1638001408035a1001e80803a3e27940008080055d0f4754804e0800f070036208034054c1800120c0924001a08076b7005c2080060801a2f00229c809a08403bd0001208272548abc0022382c38006e11089c005806312c0056080020b017800801808001f7010970802e1e534c014c1a33bc001e08020650438a08348080002907fd50819222655c001602c1c000ea08364c0014,
  0x80201d0a0cd48140057394007c13f23c001412d99c000c080166d2146e48042081744f000140801e176aec0058080518f00b304800e0d4678003c01fac000840821eb900044881360a8ccc018603a44000620805beb0142cc842a277998001803ca68001e15e64c005a08099af00e38880b40944a0002408038b700325880380800b2370bf8880060810691000eec801220e6d8000ab758440002080300d0096a0801e0809d310039bc806c10000d346f3b480e808007cd28c9a480509fe41c006c29b604002e08153a700013881400212d8014a085705b0000348274060b64007e08003a94d8890805a0805323008db4800c08004190be0148098080496300b0148028028a1c053a89e59000020803eb903038c800a0356b800320a4914003c02b0f400666992f000240854e3b0002f8800c0806703001870801e08076db017cfc8046,
  0x8007d3002bd4802a0800acf009d508078da658001820af9e4006a08053fb028308800e0de73400a2036128000a9b76fc01f40803509036d1c81a8080085d0418bc80e01f611400b808019c707f464802008540c100020c83521cd328001a08117670000dc8048a62bbc006408001cf08002c50182dd004290640800020811509001a2c800c081195f0044448066080011506c4f080ee0801cb500270c803c081068b003f3c8024081cc7900054c806808009a300f544801001c62c003208000d304d00080105c96a0000e08024050031f4801648811800120d3b3c000c080035900684c80c82b474c00de080013d30e63081360bed0401f2038f4001c20800b6f9c930c80a81564d401c837b0e400266921500024081c2770004b88006176654007e9b03c0005e080398b01db44805a0800e7503cbd0802c02abd800463dddcc00200801a8908fa5c8058,
  0x85217d000194801e08271010000b08078045320007c074c8800e0becb5801b4080006138958080c00802173003c00800e0800f5b0838fc808a24053000ba0827e9f000ddc818a0f067802760804a1d00b2a4818e08013f3010040800407c9680024080005950f190808c080410b00da4880760a3fec00566776c0006a080003512ef94803c18bba4000819c9b4002e0801bd717b5a8800e019d8c00060803ad500a2e0801208030550250cc81ec0802afb000b74805a08057d100617081d40800397016628804277d4fc003c080061f02a73c801008024dd00147c80060802e010311a0800c080024101c8d8802a0801b5903df74800808016190027f4802e298bd800ec092adb900001082749338280188080ecc300027880aec7267c01180800ed10094bc800c0800be10056f480aa0814c65000140800a0857e4700012c800208fb89300003880300d88d800160a839c0060081a0a70001ec800c,
  0x25b74001603b9e8000205a784002e0802a250479588006082c897000174804e08004c7d5ed90806603855c006804f814013c080048b00e55c81da080385f00196880e608016390c733c81ec0354bc037c7d576400320800e2700a408802a08015410c4c1c801c02b8e400020af8e2b000008801c08000ad08001cf01d8e10084080044307c3688006080003b040074807a058d78000a080033d0264848026d4e658004e0801d8700653c8016043ad0005a080013d05832c802a2fbb4800080800cb302915880180dec08030a080366d01ca1c808008027e30017fc808a086812f000040800c08065ff0002a8801c0803c85002a90811c080733d00030884cc085533d0001e0810408003c700a8e8800a16a5bc00140833a8d000514801c080008b5cfe8c802a0784b00012080012508002cf01e06d002408086e900ae6c800e08287290006288004127a40000671e1040036091815d000018801e0805363000c0c8020,
  0x2db34014a08001b7335fd0803e77acbc006a6efdc0010e080006502925c800e080033b0328d8801c4851f0001a1fcc0400060800581003c10803c080ae67001b88807e080d489000c1c806408070c3002b5c800e07823800543af030002407a04800464268ac06360307b000380800049080018d03296100180556d000060800cf714c6fc802a080043f1a8190803a01a9dc006c5b3f8c0108717d44003202a1d000760800fef3021cc800c08005810ad3dc82c6080002b080013713c78100061697ec001e08039290160d8800c0e01a0002a08019cf00287c800c0ad08c00040835f2d00024c80f00800e7505acfc80420807b17000df880e0d5f208013855c558021c031e20001c08008530392b880f20805707001e14805204c560007e0800f25003a2c800e01fac800060de52400480801ac90022c4808a0af17800340496b00026,
  0x258f400ee08003c72b2e1082a20802285000e0c81723ce598001208024d70073ec8024080077300e4e4808406228c002c08ab6b30000348006080226300109080180804c2d00040080300800aed0db7a0802ebd4824010e080002f0800053063319007e2865b40078accd7c0036a305f0002c027788004615449400f00800b110042fc803808017e1004304800a185838001e08000b508004ff02e1f500500801e13006674809c0808a490004cc802202bef0000e0806f9b0058dc808408079010083d4802e0807151002df0807a06abc4007008e9bc0026bfd07002bc080254b0023e881dc08002571e66e080160808eff00f12c801801fadc00188cc13c042835233c0052080a4630087608062311e0c00e808095350001ec80720816fa50005e88002080018501354c8028080cee70001a480200801471000b7480420801229014890800c08019930093088066085e80b000074804808005ab024f34801c,
  0xafd7c0044095a5c00d8080275505c8ac81ae0800713005298815e0802f8301d5f48006036a3000405e95f00006080041b668ebc803808002770e473c802211cd900030080028d08003a9014d9100780800683bdc1e0825a08029f308ed748030080092f0d52fc800c080b50f00075480069e72a8005a16a29c002219ef90015c15ea18003c080009508002f9062d01000808004cd0c9ef0825608013d500161480e0a23d04007608017c9004a88808c0fc58000d0085e1330002a0803c08003470180a8801a0dc25c00120e64500012080914500382c80a808107a1000124808808028510009b483ce080097102c530805a08016150608fc80280801fa500735c80ae01c05000ba080a2af00318c80660817689002a30805008018d7002990801268bc3400600803be10672ec802e0baf90008401b2b8003c17e890026c4acf38010e0800515017be480340802335020154801a8067e0002a,
  0x81cfa300169880020800407542eb480468d42a8000e080aced000fa4809a0800a31042528800619b2f40060088db7700003c801e08000493dcb60803e080832d001e04804696a7b8027e080016108002d703f37d005e08018e5000de0801e041cdc00ea080018d74b1d080d84ce66004b8795070002e025cbc002c080015b00b854801204f71800340800d7984ccf080d41f6c58001808013ed001a7880361f14c4001e03ff50000a089c1c000892a02c00361a67e0004008019c7004e608078860130000c08002cf00f258800e085d46d00016480280d1d0c006e13bb300166080017b00c12c80ba6b763000e62d85e400360ad9780006086481300007c807c08006adcadd3c80c603af98027e080025908002b300a00500360800b6fad0ba0801002afc0010e603624019e43cd8800ec0c259000ac080075738dee88014197cb00022,
  0x8611c300016c804ca9cd34000e0807f5b004e38800c081b11f00148080606e9ec00096100000b726c948084411f5c019c0806e95001df480860800c5b004e58800c0806cf50005f080340800a570175388002080b327002c148022080dc3f000480807803123003e01ca3900048b77f400114081b2f30000e8803c0800e210054e080b8144b100042081230d00036c803601f8c0005a08097930069cc801e0854eef000090802408068710016c88038080060700744880a0081c6df0000d880bc080007108001070486a100066c409c006a127b0002c6080303b01eb8c8012080214f0038508010080683f001710800e14e234000c080038f02c3cc80460b41500024080013348b868806808bd66b000068838408012b5006970824a0bac84006e083c7cf00032080160801ac90066cc801408001c102ec1c802a0804ad5006b788004080f1fd0001508018063000001401d3c800160325d4001e2e31700054,
  0x25e2c007003defc01c221a740011ab86df402c608043690005808076027c6c00080800757081e0c800c0800f5b1fbaac801e34bdf0003c111608002e0812adf0000e4800c080012504428c80502dc92c00ee08035bd00049882900830c490008c880901df078000c0624d000960818a7500017c8012420f20001008001b7025b00802c08001d307680880162b398c0014031eac0028933dd4004ebfc2980146080056500b7a4810e07c3c000c40a9d58018008004fd00da2880800688d8003c08003e5068540808205a09c00207697e4000a03f078004e02634c02c6087bf8500004081600804a8900a680812608000a3025494801a08002e7006800801c0806e290002e8809e0800083c47d0480181fa32c001c247d9400a847868c004e0801eef00be3880e6186d24003419f8fc00082b96c40054,
  0xa9755c0096081e707000660806e06fa9c003a02841000cc059898000e02cc14004c2f0d9c006c0800133080017b0109d5009603c180002a08003970557dc800803556c0058089549b00003c80320800de701af18803a0806c7d0185dc800e080feb30021c88034076cb000080a9400001212eef40034080082100711c809c04784400a21afce801e81179c80060030e1804c00fcdc80302080008b078244801c030bf400361c56c0000c08000d310ff38801408005291a6c00802427cab8003a0805c4d002964801e2fc3e800140657a00022080013d0b3214801208006c5d72c38808608002771ad014801056043c002c080a6d5000674803a04698000380808a230008f080b46db3c800c008059b1001888809a0802a4f00519c80380800a7500772480401e96fc006c4a082c001a080dab3000958800cc91120001e,
  0x80197901433c80100903ecd0000548014547c9c00ba03626001bc080aca90007288318080139300e03880280800095167628803c1761f0000c0803ffd006078802008007cd0aa0d8801c0842a0000c0802a5f001b4880420800ceb05867480020804b65018d408300080009d05a64081542a9888003254cf04001c151254001e0806221011f408048080277f00555080180802bbd019380802c080217d0c6578804608014330028a4803608009eb0930f08050136e7000460cf23400300800061080011512f5ad0068020764000a0803f3b000540801808005ada36ef080480800d85001e0081ec034c98002a06702c001e080035900a008804a0800a4900ecbc80427b7d80001e0674ec0018099ed7900001c80525bac70003e080025107892c829a02b9c0005a027d7c053e080c2b3007170800ebe778c003a08090af000600801a0cd0c21000004800c080092f001e14801e047f180016,
  0x801bef003bdc80202ee26c001602a5a00008bbcc9000b8080079f002a6080360816619000324805c081a101000104808e08001b700cf60808c028eb8000a4623cc001e019ba800140808ebd003910804625c20c00620801a110026c08028164a90000e01da64009c0802225001c8481cc080149f06fc0c82a2274dc00298085ee3100003080b608008270632a481180800e3500210c80200800c6d00158c801c08196210001a480e4292adc001a080058f028d00801808000b501d45080362096840024362c8c005e08108170007e0800c0325f80006080080f01e1a4800c080163301a22c801a0800527031310805a03f43c009ad5670803d21ecabc00780803bb7002d3c80fe70f538007e5ab2ac006c1769ec002e12a0f8001209747a500000c8008237ecc003cd8101c00124e6d48002a08016e1006554803003f9d40054,
  0x2f454007a0800ffb1d2eb88058080003b08000a72c698900020bb200f0000048046080aabf005148800806876800ca0997a400320801885004a80849008000b308003f10817e1004414082800846bdaf001f807156000940da7d8001e08080c90078fc80380c2a14006a27adb80030c15df800080807dd5006c98803026fbe8001025cd88003803b5d8001e080018d034e7c801608008bd9d2d50806c01eac8001255524c001e08001bb01900880540966300032044fe400e808005b3074334815eae6f20008808003050feb5080020802e03003e8c80100810f690011dc80020c3f280046b31ce400120801a2f0027a8803c0a1c40003c02a138009c0661b0028e176c34000e1566c8001c020b200044080a0df0002688028075708001a0804c010038e480420802a2f0622f08120023e70038a1946a400b8,
  0x9382a4002a080060d0096008032080219514783c803c1ea604005a159cd005e808001cf31a0e082a62499c4000470e60c0050080474d000d7c8036217ac00010080d2a7000c60806808095bd003ef080245f5418003a080045d036d1480120806d4f0002d08008056120007e92beac004c080029302ad14805401ea2c0036028b78003201ce64000a0d7ac0003c0800bb700aea88024080434f000480801801b27000024dcaec00dc3661a4004817f84400660804a0f011e3880600800251037ed8805c082ec090005c080700802923050ca08158050ef0012c7aeaa802be0800e9b02d79480d202f5a8014405d530002805ec2000244cb738000c080059909a980802a081076900444c8024080079d096924801e0802b31002aa88014080a0b5003980807008012b5001620804e08005db019884801e01b198002a080402500411c815c,
  0x811b370000e080b20a7ad9500000c80a208017f5029868808a10e534024008003290be65c81440b5b2400de080006707b120821208014b100632c8040080027704a0ac8084080159b0010a4800208021dd000fd0803008030710009b08084080013d015148802e080fbb10020648050080aef500082c804208024f70028888054080421f0007a080de080151101039c802a050990004c0403680002080062f2d1e148070b7aefc004eb79198000c08674bf0000608050020c0000122acac400fc71d574040611eff80278080206300ae9880403acdb800381d97880022080108528d34c802a88c7a0006c5dbb680020429668002808002690a7418802a0801cb700287480de080127d028ab88054080357d0129c0802a059cf4002a080144d30334880083be4f8000a129a44004e08002e7113aa880c808064c90087588060125678004e5ad1b4003018ce3c001c,
  0x801b590271f0805225b9b4000608001c905e08080600a4340002438ca48003c0803a1302490080500800269078320801c0807f870006788368081b4070001b88258080310300192882be0804115000af4815a080146f00a128801e080f3fb00357c8038cc6ddc00180810805001c2480220ea7980008097186f000028800a11d6cc000c08351d90005f4806008048ef0353c4800c080a60d0001a4810e091578005c01b370004808002d70261e0800a75585c0014080235900084480120800737005f80800a080241903e21480380801fbb00370c816c7c61ac00fc08038210004bc810a08087170011f882aa02288403aa080102527f790801608001070202bc80320802fe7004fa0803408003e5052f3880803ec0f800160802bfd00903c8030892eb4001412a25c000606e0d800108c0778004406f550003a1d840400200557fc004e0800371004c40801209e45c007e,
  0x80763f0003e8805e2b9af4009608012b90012f0801a080c5fb0052e480460808c27004a10801210bda4000e080098508053080103c7b30002c08007f70170d88010080047f0378d88066080059300c3b4805008000bf03a0fc807c06fc6c0006082513f0004388026080585b02dd0480366ef1b00016080599900bfdc803c0a7031100000c80720800a6300283880780800a85005058801e08052c701563c8002081672f0000c8800c0800dcd079760803402077800328fb07c004608001d305b7888126106dac000c080747b0008ac8048081eb0f0003b484b048ef4c0272208c90003c080f3af0013e880661dee1c00b2081ab6f0001f880d808036ad000828803208024d7000fa480060800f6701f6588018080025f09c3c880540810a41000590800c07c588000c08005270aaa408076029f7c001e08111e9004308812e0815aab00032c804808084f70005548012082d32b000128801608001a3058734804210ff680014,
  0x800e9b0347f48006b17e0000540800493006fa88002086c39100010480222aaa10009c63085800625c413404da08034130013608058182790003201d4040042080258100257880100803979001c98801e08002f90053ac805a080a295000168805c4b8600002e0800b65167b448048080074b1c014c800c612e0400c60800c5f018e70805408004ff9113e8804211b5fc005408172070012cc806008003f18716bc80020801c990398988052080030500510c801a080025f080033d0104010070088f429000120800c280f98008029fdb8005a0b0ec4004208041e7012830805e080326b00095480662619d800cec05c240004032a24001802fc6400540bc76c0078096c66100000c8344080100319505c82e80844c170000748088076614001e022bd8004201b1a4000612af98001e08000c701fd4c800c18db240056039bf800341c67400014,
  0x7d190802a403c9300122080040900a79c80a606b460000e100934001608ca78001e0800107080013703ff0d002a08030bf000fd8807a08017c911f35480240800151053c3c8018d3bd54004e041680004c08014b72fe2d880c808006532a926880341f52700054080589700289880060806ff5000bf4803c026ebc0036a27f08001e033a74003808078790043e480360801d410739c0800a081bd31000204802665c86001900800dd553db40818806eef000880800bb900b22080da50aaac03c00800bfb0138048036080568f002000801208007613b34a4801e74342000a208296b10000ac80e408005810182a4801c0f126c003e080014b2121e080f41534080012080eef100186c802a30d080001a3d543c000a0800fa700151880ae08050530111248018080151121686480561a7100004623297400360821c850001c881084aeb78000607bf5400f0,
  0x800f5334c910800a0802513006f8480120800a1303937880143f5110005a45c0a401f80811489001d3c83582c577c0048080024101536c80561980400190cb286000c80533f000286c57c000540804ab1003a688080138b98007801f6a80034080023303bac080f6056cf401080838dad00017480383c1fdc0006043a1800184083680004055350007e04faac002a0802f0903e94080500822c2d000460809608004270afeec8216081d9ab0000e8802808000e30113b880501ecbc80040411ac8002a0484a40152080eec900386081f8097605300001080de13822c00060803e330022d880220f0804000608049df0006188014097090005408001eb0a4198805e0808cf30030b4800c08037f30004748084040044011403495c003808021a1043294801808001e796b4bc816c08008a50743ac8066a3efc001b808003d1b55350824c,
  0x13f10c00060802d490026c080220807877006eac80620801b4f0ecc3881de0800517023ba4810e080008902f76080c808001f31bfc10803ca406c801ce0800e6b07a78c8046027b100084214e48003c02013001641872e800ee0998eb300000c803cad63dc013a058ee000120803fcd001144801c0800277080035f00f5f500500801087001e1c803c0845b4011e0804d510047d08012080258100087c800208070190028a8804686d7d401f27603f800d22ed19c000c0804219016194800e35de80005a85718c002a08005cf002a0880040819115000630805414056800c8054dd8019c433500040e080b6570063cc800e08071d10009088006080d925000194801e7f3b80000c0ab338000a08001f30210fc805a0801b31006ea080120818a490006b480ba0800139080025100c10900142a2c20004e08085cd00028c800c0474ec007e07df50001608008c31547f480aa,
  0x3bed00004e0800c830f42a480047d4234002608009ef0089f080fa0800bfb002c7c8030318f6c002aca23d8001208000c10e739c801408010af001e6480f40807edf010ca480325abf30003604af8c00c41170b400380abd4c03903ea064010e0bbab000421fe1c4005e0a6fb0001203db6c002a0816ee30000d880320982cb300001c800a93ff00001218a4340014080224f000c448022080433700c09080e408002ab00aab883e03b12d800900cc028007008121e1000528801812523800060813163000bf4804a0809c65007408803a08a340500009c808a0801b83005190805a14b0a4003608005ad22197080560801357006f7c80dc044124000e0811cf90001d0800409a09800360800cbb0055a4807e40d880007490e128008a0807f6d00078481c2245200004e2dd8a4005a082b01f000190806404ea98000e,
  0x819e230011e4801c084a1a900011480e608003fb080041b004ac1011e0800fe926fbbc80720800e1d5ceaa0802aa1e6a4004e080062f00e2b0806e640e7c002a0b6f80005a09c7fc000410e174000808004a3007754802a080010f1afde080a612de3c0002cee6d0003c080b8f7006c388210080102b00bd388034080006d0731d0c0200c397000ba038f2c01da0805077000a8880d6d0d94c009607b5d00020080413f010bd0804016d9d00060023eb00140031c9001300800f430085b0808a08188c300033c801e0800a21007e60803c08002412f1f1880d41ef8000006080975b0036ec803408000ad18f39c807e0806efb0003f0804a08004630cbb94803408003d728416c8062409f3002220b7c1c004608000ef6cf000803c05cc280036083ea401ec0800185080029305e89d008a04e6f00098080972b00310080902b616000ae5c8acc002a0634300198,
  0x800067068bc8803e03be9c01e60802d610a8b0080a00808411002ac0807461fbb8021c150ca000f608011ef015c34800a080655700f960800c09fc71d0000188006079fd4002a0804ac50017e880269760fc003408004690238d4807a094280007608d3d6900003c84a608001856d95e881a80807ed3000a68802c9b99e0001e08007c918e8248018080311900c1e4801608003ad052308800608044d70034bc803208028f700584880229f69fc001e08046b101063880360a0c5c00aac5d008002a08003d708d11c804808004c708ddf480520800d1f3a893080ae0807faf007d3480964e6168007e07c5540012ba83e8003c0810519004ad08122067934002e0800e4b0c76b08092080f7a500140c8012080010f029818804e049bec0262080206503289881085eba9800da19672c004c08366e300014480420805c09004bd8824833329800ac0b496000080801d5d0011f08066,
  0x8003d70618f0801e081023b00198c802c08005d501760c81b60801a5101aa1081fe0cc94c0060080385f00541c803438bddc00a8080268100942c808446c92c00020800685061b10806409677c5000018803e080052700b2c4802e0815cad0000f0806601cd1c001202db40002a0220bc0024694cec002a041cd000780800bfb1103a0825a0811c0f00199c8006095b78b00002080341000005541848808419bf30000c080ea7d000c1880aa01d41c008208002d7018cc0816e080024b08003df01296d00120e63400078080280d005790801808012471d4ea0803e080cb530001ac8054081b18100029c807208003d7083588801e0c18ac009617d2300060103cd000d605781c02301f8e5400102596a400500800aa90015148006485fc8009408002ef0104d080bc0800be138a06880340800b6f00f030804208007b5004b6c800e09c15db0000108034056448000e4c0e5c0052,
  0x8003d107c134803801f7b400040800d132c9f048014396344002881608400082ca16400480594c400d820562400040804bdd03615c803e1949f8005e0803929005bd48014080187f0a75c4805408003710ed9dc801e080114505a220800c0203f8004608017bf000a44803007d4b400c6080033b04eb10803291c10c0012032d58002a08068e100498480640fd674005c0814f390020a4806c019ba4001812ff4c00ae0806e29000790809a02d89404ac08002b302ca5c80ac033fcc0098119c6c017a0800e092fc58881440a138000040804be90031f8803601ed8c00ba086e1af00004880180df60800480808ddf0007c88006979adc004a080018500cf988082080033501ce8480062ebcd8001408000d308001cd09a601003c0d97d80036157dfc001c080134f001b0c801a0829d000160807321000d5c80300800f7f00eebc802a,
  0x80159100df64801608007cd1834e0803cbd3be801ac58bb300330023cb0002e0800ae7001d4c801408001bb0143fc803008006fd16f784804228b2f80028080060700ac38801e080094f13ac34802c0803dcf00055c804c080468d001764800608014450021c0801e0a7724000e0800ad997cee8801c080030106a11080f208001fd01bf1481500ae16401560800f0707cc00805808017230d2690815e080588d01eba480341c7bbc000601bde00036080220303798c802a0800b5d003720800e135c8c0046080ed55001ed8801e08025bd0c9a8c801a26e7080004080002b08c7c0801804f530001e022fd400320aa8d0002e08007611bc96c804808001a3019794809e08a1edf000068800608159e3000164804c090c0c300003c805008001cf0872e4838e0813f250003488054080184901fd4084989217b0002658117c00060c8768002e23472c008a1acd78007e08007737c017c8030,
  0x8018fd000f6c802a080161515f18080b67480b4000a0f1200007a0c5a640076080040f46272080840801093093a3881681672c801340802a65003e20803c08002dd1680988052080005908000c11fdd3d00a408030e500a28c832a080139f0038c880f602b7d4003a0800de7003be8807e3317f4006017def4002412b2a401b8037c1c015cc768040016acf71000120d0d4c0054085ccf30000fc801a0a133000280835603000060803808002931e12d0800408001cf25e7f8800e021d4c00520801d7b061848801a04d15c005808003e50883bc801abbc930002e0800b3fad7f3c801246c2900018080122b14d120803202b3ac012c06199c0058084e79300003c805409f24c00425e4958014c0801a23088b50800c04c8b8011808005c90084d88224080018d18bc2080100801db70063c0803c133cf800060639e400f608258f10002d08062,
  0x8004e1024574802431808c004e3707c0004e0c342400160805b9702728880b002aa48002e26c2ec001e0802add023d00807808026270011108018030d20014408006df020dd8805c057c2002c40826bb70003b88042437f0c004c08010790ced548054608a540024085194014a9b1348006c08000172c92e0809e0804f7b000334803a0804c0d025dd0807e15d76400420298b00138109800007808000e90800133043051016e70914c0020080019908004930096150036080039700ba58805408190090001a0809608401c5000134801e042a88002e0810061000534800e08025cf015100809acbe3bc006c13a5ec00f20d9cf00210080017f01f27080ea7d854c004c0671c40018420804006c08065210249cc80da09ff38015c0804801006f1081a8098f40007408985d90000888010328e48003c308340003203d8040004,
  0x800083a51600800a080201d000c84804a08001cf0800239014a6900969ae484002208062510006a8815e01d29c022e01a950004801ccc0007008003c70382e0802408008e9005e3880080a8c38002e06d6a40006063ba0004808022b700ccf0804e0a48440012044370002a0f14dc01f417cb540244080b0cb000924803208c996100002881600803fbf01ff38803815026800e2088b45f00006c80360800097050d78802c125d5000660801d9500a31c83460802c87005448801408001e70097f08006072ea40052080035f0120c0805483db88004a81cf1c007c084ee1d0000e4802a09fd38004e1cdb2c001408006235ef53480ee080004908000c5088f6901ca080025f009b4481aacbd250004e5f6cec001c08002ef083a54805c0249f4002e9539e802a06c6d0801ee1be33c006c44764c006436c174006608001f300b1c0800e,
  0x2067400880801e95002ff4803c08044f9015a4480362dbda8002c505220007018660000620801ec1014b9c800a089f571000048801208072d700173480182de46c001e281d48003070969800240abb700014090818001608000c1549bc48080080059f0177348126127c90030008032ed00efb0801e08003df008a3483600801f4b0129348088080080f012bc4800c3a4eec001e0fc450000608005a7008b148024080d2fb0033e48054080086940e9b480060456a8003608044fb002c94802a08009250073c8800208089db00457c80d2080102b042580807604059c00020991d6d000010804c5f2488000c550aa0002a08077a70059dc806c02f97c003e01aa88002808012b30d3cf8804408032f9003020809609c7a5b000014800a1a3a600008080096b00c1d0807eacc954009a084ebdb0002a082a208002230411bc8186376bb0003a34c1dc000e,
  0x800d13005e14802c05cf5c00100800d0f2ba61c8024080026b0fd1648026228d90003c080028d83eec880d808008a504628880a2038a2c050a0d6e70004e0800f3101f1848376497f58003002d6480006080e3d1004f2c800e076ee0000c0800611098e88805e08001fd00d014805c0803ff100eefc800a0802a1300c3008020051ec0005808006538151f080080810a2d002e0080280800dd55b389080f224edd4000483bcbc00720800acf072c60800c51b238001e371d9c00b6080860f0009e0801c0804223001e7880360816c49000234800608001bb02ab7080140dba88009a0801d4b06078c80320819fc10023b08018c56680002208000fb0800139013c750014bbd27c004e0991d801c0045e8800fe0802e2d0048f480303fbc2c004e0802231000700853e0812ac100099c8032080d6c7000e60800c01a2b8008e273d440026021560002a0d31ec0090,
  0x800295248448809e08005c935aac4805e083019100054080140bab6801ce0333140006080010d02aa308016081e5bf0001ec801a0d0690006a080189d000c3c817c1c36240102080195b0089c0803401f638008a07d13c001a0800d3f001610807c095f1ab0000188002080038f33364c8252c28eb001f01b29100024080ca01000438805a08000e932265c801e08005c9004c68802c025a00005e0800f4f006d2c8038a6f9540012050950005818000170c6c00804e281ebc00060801c8d079d588008960c2800ba080070900b7c480e208122ab0023d081c20d3a3403b4080082700273c801a6855d0000c08013d50978388030080ec7b001be880180a12d8004c080194901cb30808c0d9538001608017f500155480c811eb44002808128d50013ec801e080001d08005ad0e8ad1000e01baf4002408040db000f1480220800565665598801404b880001008002e7016da08012,
  0x80b23f0009b480ce137a68007608014e3000f9c85e8080016f080019100b7850026096ca75000020800c08030950019288028080044901df888008370d0800400800283012d38807e0826933000ad4802a080035b0699d880e67a9d4c004e0800133228b3080060800a3d001954805e0c29b8004a02bde4008a106940004e080b22d000b9c816c0320ac0032080043f0943d8812a0c8eec0068086010100005c8078080450500160c800a080069d0e5440800e5ac334000a04d190000c080009750fe3880500871069000028800423e4d000560ce84c001608001f71921f880b619b62c004208c2aaf0000288034080ee09000120824ec0d78c006c056c8400d608002b302460081aa07281c005408837c7000024840e08082fd001a88801a08047e1000e0c8018086d78d0001b4802e080052906f768800e23d39400064cab00000c0888380084080036d0ed520800a080c937000234808a,
  0x80a913000e88801428c670003a08000431f323c801e080445103e340800c0800115080064101c819003c08005955e0fb080300a65f0007808001610164a0807a0ac8140012029ea8002a03b9840022080009504a6d0808c7225a800a02cc0e800ec0800fef246f8080b20abd8c00181a6964002608023270078a0801808000e908002f9017211001210b64c001e0800fad03f1f08178080008b05c2e080de080070906ea3c8108a18b24003008a927f00009c802408021410009cc802c08003f500556c803c0800779015e2c8006d42250002a08001f7011b8482b00fa5cc02300878f010000ac8016080050901c6b08012b68c2c00aa082cf7d0000f880e8165fa80110040e88001c080178d145d708002080a6990039dc802804701c005c1743ac0054340e8c004235afb8001e0811a3d00030480dc222f6c004247c3400104040c18005439bb900046,
  0xc56464002808025d90c10ec802a0800e8708a3c080e408082b1010098803002302800620802a4f046994800a05394000240800d2b006678807e088634500003c80bc03701c0462080dc4900104080ae08120b30009d4800608030910004d8807c080001f08000c107c861006208d401100001c80100800c2509963c8066080055721903081400817dfb000b90809601b4f400040831a99000114805a0824e7100046880249a8a8000c00800679237000801e0800373080045500f15d000c0800071039b0480d2203328003c1fccb0006008015d7014cd0800e42b5ac000408534e30000cc8014080470f008fe48040abd26c00321b3ce0000a080094f039eac8024061a64011a0e2b3000140802a890099e8809008007bb5a57e8810c78b01002cc1ce0e801f60800047093c9c8018080018d009dd4805408002cf051c3c8014080357b001894804008d1d4023010002e7113c148082080b7a90003a8816a0801945002dec802e,
  0x800175018738802494fe90000232774c00b208005e7002ef88086085f8cd00002c84ba080013300e3e88062080a9fd00ba2c8030043de4006046c3cc000a08d29b9000030803c08001a5b248f880360800241c93174801803f56400e4035d54006e0801c13196a18803a080016708002330beddd000608002ef006a38803c056460004a0803e0f003314805408003c70146ec815008018f50148048084080722f01345c80160f2e50000208383a500043c807804d474000a0800e21003af8806ca74510019808000e308002a5010e01005a08302650000b4814c203b6c00ac080ef71002ed480e06ea99402b808046cf0111ec827415216c001e03499800500800cb505c888800a074c94000807f77400221bb40000f008000490800137077ee1002617d094001208018430eed90800c08160250009088010080247f00c6d8800e09c77c0010323184005408008f9055194809808031ed0745e48300,
  0xbbaa001be080ea19000e2c811809c17400320801e8f186bb08492c14eac0094172a34002a020e50001a080854001e0800083080017b0acd01000a0800e3b038f04801e1bbd90006e078a3c00960864d0f000028802208128a10007148012771fc000080871191000050800408036e90015a8807e029874001ea54bf0000c056958001e60ddf40026047ef000d2019eec0078080bf6b0001cc818408014b10580ec8002080399500fcd080840801541010c58804817d548016e0800cc70bbd1480b801c0bc00b00530d401fca6b39c00fe1fef9800420805afd000374802225dd30005a028404002a0d1ef8001408259d9000080804e1c706c001e33b588002e03dcec02d208090800be0800c610047f4801e11cf10004408004bd15d6a8808e080033b1199648020085fe9100007480060800ae5073d008004,
  0x1a493802800800199080051700a7590194068000006a1102ec002010ffe40114265e640004021774002410d1e4004808067bd00bd9c81bc080236b0ecfdc80c6aad0600002080c69100023c800408058d5002b14800e08002b31fe4488012153704008a08001cd0800223009e810054034e28007032f1480014081dc6f000a90806008b25fb000050809008055070007f08028081a1b90006608252504bc4046284b868000e5b0f1c0046056fd00012da44d4001a2fca080018138a18001208017e1020d8c803017dc8c0018866764004e080565f0050c8801c945d8000203005c000643635580026080a85500065c8066134de0008e01aa9c0032081ac1d0001a0801ecd5d64003c0800cf10011cc803acfd1b8004408063eb0016908072080034700b5fc80120800527143548803a18726c003608cd1e30000188114,
  0x84b0a700014080180842c6d000470802e03627c0002080055100743080060800a6f002eac80780803f65003d34804ca017b400180802c87075534800e22a3b0002a0bcbf4001896dd5c0004023d3c003e0a87d8001c08044d701d0708150080d991004110801436fd4800be15e13c000e080019108002d701a6f1000610c784002a01f450006606be6c002a080bb69000a3080820f726c0008086404003c083779300007c83580819ff70002ac835403ff8400140800ffb006af48012080003d080006708ff0100f4080023b02bf688020188728008804567801020825cc010e01f1e80090080116f027c4880a2ab2cc4003c08d45af00006c801a08128ff000398806c13bec00048080c28900023080120b9efd7000004803408000ef516f6c800e0905c80046080077900c7d4803c1c46040026080151f01152880d0975a6800026933bc01b6,
  0x80215b00c288803c0802a010005a0809608014bd02c5ec807808006170098948026d2c248008433b7100064080007117ec3880322b1c540030096574000c080b2130019dc800c620ec4002a020360000a766adc01b80255a4023803e2bc04680809ba1002094822e607e00003237df4400160816ac3000a5080540800d3d01a238803808d573d000028805e0806f17008e1480181ce5340020080006b036614801208f58b7000058801602e914002c147a0400060802e1f000988800c58fa60003008009a9059600801c0671b800560d8dcc007e08008510024e0801c0c19c8002408004cd0064e080860804eaf00426480060c3d58005e0801f0f003a74801a0807357003b48804c080327b03ed00808a0803ca701430483a2192f780480080002b38d1c880260d315400160801459002a30802c083b04b000068807808004a924183880d85791a8003c,
  0x166354014408010250be10c816208004ff3c4610800c0497c8009008386590006988010080322900052880545b995000cc052ba8007a097d24000a080ab1100ab908012092d6c007a080048b054cb8804e0801cc908f18c80f408039e50023f4803088b24c000e0807385001b98804c08001b10250808194cd76d800c608013bb001114806014522c00160802e5b0079e0804e08016f7262dc4801815d644000c08116dd00042c806e264ca001c60678fc009608118b5000a38800c08000610c99f080966c88ec00324f8940019c0c99a8008a0801db302d8ac83420800cf733ce108078192900000e59a2bc002a08003cb052850801201a5c40070080405d000924803290df58001c0800b1b01359080f60803a4b004c14800608012290a18388002080017524a42480420803a87009230802e041a2400423bfd30000e08008e10433c4801e9b30c80010,
  0xae53801b629c824019c0827b8f000a14808007b884011e4640580260080bbb100365881a2d837a4002c0dd61400405a0cb4000c8308ec000273a6600034648d980050024e98004e07a944005808000bf37bdec80c608000fb275940803e057c7400360805dfd0127a8802803c558000e08032ed040c1c80640803c97000b1c801a080008b01d57081a81823a00276ba17f4027802533c0012371b60005a080636d001f1c805208000610edaf8802c4144d0002e08065ff00099c8084080d88f001074803ec248b0009407789800ec4160f000cc413128017208163c700032480240842b9f0004d4805c08218dd0000dc8028080a4cb00e1b4802c04bd7c002e028f50006e0cac9c002208004d593a890801474495800240803ab7012e8080160809ba700039c801e09102d500004880ba64730401c4,
  0x1591c400240801cf304b634805a038b7000280809e2d00252080b4080e2cd0001f880920bb03401c013145400780892d40002080a52b000260804008001390b66a0800e080017b01248480640803b1b002ebc80060800191400d70800e080230900bd64810c0800e952673fc803c0803ae500e484804e0800607010128802408002ef08a42080360850ee1000174801451263c0048081e461000104800c0800b2d0d063480421abe2000724e6e140424100009591c2fc821c080034701049481d40801c2d06c3cc80300802f83001efc80360833d0f0000a88014081f4ad0005e080600804207000ce080241513580072080139301bb148052080099b038c70801e0800a6f01c32c804408012470b8594802a0800f0d12fae8803a08009e309d11c806809878c000608004491db358802208056d5012dec8002080071f065ba0803c19acd80042080066515366480120802a1d0387808016080010d11ba348008ad1ecc000c8097ec005a,
  0x80033501fb9c807a0800df30157e880040800e27046770804a62bbf40048bedf0c00221eb2c8002c0801a35011b1080040800185053c88801e080247909c78c80660801a11102f00802408032990070088032080085f5897ec8012081a8690010d080100828c610009f0808008f3085000010801608002bd00c294801a0e6c300072bae554002e080fe93000870801804b240002c0c1bb80108080009d31884883640768900338c003e0001c08008690643f8800608083e700020480ec09d63c0004080450501aab4802067521400e48feb140042057fb000540809a610045e880ac080013306ff908014080001f2933f8800408102f50036c080500802a5f03b9e0800408020b9014b0880180800a67001f988012027bdc009089f70c00120a6f80001ed96434000808000e5025f94805408042890032a4801c0800049210e04c2240803aa900157c803a39b838001e9103740338,
  0x8004a30f4858803a023db400740805c330038e4805805aa74005ab08cf8002608006174c6ae480280802b9900cb34809e08018ad177bb0800602b9ac00a608006f71606988216a510d402420800f5900b908802406ebc0007208008410748ac8016080032935853081fa067804016204f378011801ff9800360809ce30002ac807e08000715e1e20801e0865a0100015c8038094b21f00001480160800ce500da88803008019970353b8803208004cd25b5fc800c026654000c0805b2502758c800a080568d002700801a080015d08006d900c815006474bc740020084b547000044804e08008f901ca98800a080230b04c98c815e08016251248288004081a5f7000330802c195da8000408034bb015ff0800223be2c001c0801d71001224804801bbf400c6cf6a08021e7f417c023e08003130328e08002060c3400180804e4f006ea480f42b3efc037405e25c006a01ebe8001e,
  0x80305500db7480221729c8000ea31504009a09460800240803d7900bfd08066080169706974480f8a37eb4004c082204f000d8c819e0800ed501e9c08056080321700326c80880808b9100021c802a0800d5502b290843808004a3052a408146066afc01140800b152d223c802e0ca8f00044080033d00504880420801a3f02d47c8022100006d3635a0801e081631b002bec807a041c30001e0816949001504800408fb56100002480920800ddb52c178800c084195d0000b08012080130d0026d480580f0a5c01101b84ec0004331b5400d2080041990d230801457633800a60b1c240018088f8c039c08006790034d481bc02ecbc00b003755c011e0370e000620800dc9001bec80240804c1500079c801808001a508e69c80060f44f800340801327018c9080f808001b1060100802a297944009008256c1000b9c80c40800dbd094c148048080038b005094800c0236c4001a,
  0x8013690db0b4805003205c002e08005950065b8800c51fff000240802429080cb8801802a168001231effc001808006a10045fc803c0802527003f2481a4055e3c045606b1a80038094543b000028802a98609c002404229c0028080144d0d70348174045c54017408008511a0e4481020833407000078807a10d71c002a080043fb4704080a80803be1000b5080060803ba50011b480282408f400389b0e94003c02416400040763440054080733d004f5c80560808843014110805408053ab0032488012d08914004803200c00280368ac027c08006ad004e2481141a40e400623ad440002849fdd00050080038b00a430804225e3a40052080001d0800025b08f39404403c0e000de023d34008408008db10df0c83de08076210111a080e42560e8001e03bdbc000a08000e308007d30151f9002a0803235000ccc80263635a8001e,
  0x80468b0027c0809c08004a30b359880180800257072378801e2800003b3283480920b3c00b00000880040804f49003db0808c0800af102453880480960b8001c08002d7161970806e08013c300b5ac801204a470001808005a7bde0e0809c198188002a084ab8100019c802a0c65000018108b9000406a1b50001a0c7684001e511160002e0800a7f00d86c80540800bdd00573c80d808000b558e00c80ce138fd000360802be7001b648012080d493000700803408001bb07b97881f40dfc700252219e3c00220804e9500568880780801db3005b988008101f08001208034e100081480041cca04003008023ef012d2c802005863400d81c6c1c020a080037343875881920803a1300176c80249022c4004203a4c8000a067dc4006c085c0bd00006c80060808e7f003510803608031c30622d480480c76d400323319d0005a0265c400420805e9f00e498809a,
  0x800065485bfc80583c97d4002a080164f0030c0802608192110002b4804c080018d16d1b4800808324d10000d4805879557c004e0802e37010b0080020807f790083a4801c08f3ac00a2080003d0958808108080002b09735080b0d7d2f004560800209080028d0337fd001c0802e850023048018080177700d5b4804e7dbc20007870b75000a4a8cc68005a08042b500284c80581b78fc0024080061f130c44800242fb08001c032c40000e07fb14001603b5c8001208164a1001c8c80382e92a4000a08002390068d0802a08007bb01566c806c08001b1139ac4800608071ef00c6a8804e055f5c0030080003508000b533e7e5000c01b84c003208000ad080074f025f610010084de97000180801808001c10eae10804e08002e3136adc802c03069400cc08077a700c52c81ae088b9e50000d880020bafa4001c036e1c03980285a4032208563800c60803eef0007a480240801d210073d48012,
  0x801b4100e68c81080a2a4c00ee080023300c8108032080dbeb0001ac802e0801c8b10f530804a36f80c00ba08032b7024898806a108ffc006008004636c870c82700800e9504d6c4809e08004bd010808802e08003fd111d44802408253f700009c802c08002cf61ecdc8036baaaf0003008002d710eb90810c0806c3500058881f808cac55000018812c08029e9000630818c02dd3800020bf48c00540c6923d000004800a080120d014f588056080a0df00017c80121e9a28000454c7e000140f810800120800049080022d2d98e50018080e3fb0013dc803cc27afc0004308e2c003208053f3000e808034080020907096881ce0da8d4007a08031b100407880a808094670017c881e65a1dcc02a008004cf0800713004485012c20fbfc001c08020890041948066080c881001ef0803c021e5800200805ddd000ad88016047e44011408009890077c480a4398a04003c080240b00cb8c805a0800fef0036508006,
  0x502f0801ee0bfbfc01c61170f0004852b2a0002a0206c4002637f780001812d6700150080007f080013375715100cc4c43a80010083f82900007880662c556c01f40275d40166081522d0019c881a60aa174004608002a502d360803c342c78003201d0cc00100800f0d002a9c809809f254002a9b79a0020e080026b9bbf8c80980caf1c001e08267670004888028080078d0421f88012082b1ad00015c8024273aec00260804e17007810813872832000820800751002d6c808009d93c003406fe4c00360808f69003d088048080015d396e58801808038d5002bc8802c7caa50015a0801b73006294827208093ef003e08805a1a109400a208010730041e080300800abd07ae408058cef370001a1ed774003a1a716800ba02670c007e080050901a3b8802408003730654f0805a02f18401920805ba30180a8809e,
  0x804d33002ed483e61a1d78004001bee80038080730d014d98802a08147a10007c480063c5828012658a0bc00fc0a0a8401200c6c4c01540811eff00096c806e086c8650001a0801c08059f5015a68800e0809043005504804608009a9aa04c0808608044f90125bc8010080017b095d54801408006fb0fc3c4800a02eb78003066b658004e08147e300396c801215b178003840b6e8004208011fb000fdc809a01e6f0003c08003cbcacba88008080050931c538803008006df02bd68804008034e10020b88224080962f0025a0801008000c71ce840804a0802add00059c80ee08ceb0006e020ddc001604bc48003015934800fe0804d4102831c830c0ee894003603d19800e208001c100c69c816268c2e000b601b404002805193c001405e1b4007020aeac00120eb398001207260c001a0804e850030e080b40802afb061ee88010,
  0xad0e940022080016108003b304aa19004208214870000b4809808039010012c480c414fbec00e60949dd10000108048080422f01a180803c419c180004080021dd92f00800e05603c00a6034908001408007bb1aa830800a02c9c4001a080ba290001b88040081183d001b18800808000c101ce88807614508c00440801885001174802e032bc80006080035b080049300f2950090080238304de5c801e08000530edf60809e0a63b4007e08004190426c8808e9f94bc0026102740000c08006d9057a58804805990802680a7cb80150080259f0201d88144770220001808a510004408005cb0030e88034080281b00240080260cc3bc004e08006072517388022080d50b000204800cbe49c400a408004d500ad9c80961275e800245000002cb047cc00a0800281080030502c7fd00e61a3960000a09f5040008417ebc001c08653a500003c80320452e0002a3fe39c0064,
  0x80069d50586480beb1cc48000608038e10603b4801a0800f0b04c798803c08006bb0047e08036bc19140024080023905ccec80ee052950021272b0a40070077c7c001e080040f0cfb70800e1bbec4009a0805fd500c480801a081f81900010c80880802665008afc801808242bd00006c825e18489000080197c0005a081bbef00083c8006080e4cd000580807608085d300045c80381aedec02800800fa307cbfc81f4080e2570002fc800608001a301df30802e08b4c7d00003c80300800a990baf3c803864cebc00c40b0cac002ad110480002099255100001c800a0807aed00201080500800751049c30816808273af000920800401d9b8000c080008b08001912e3381002c0a53af9000008801822d8a8000a546ef4000e03b5b8006a039534006e0800dab001598803408004455b63508176178c24056254660000780c80d0003e516eec006a1190400032,
  0x57f9c00080800a1f007b5c8030080c3250010dc802a335ef000ac080a05b000858809606864c0060083f85f00006c81ec0255e400900bd5dc0044080015d05cc5480120800d0f007aa8801e1d92dc003431484400441a8aec002a0812a4f0020988066080045d031dec82d00bb126300000481a404db640004080325d02340c804208006490033a88012080dd87001ddc8062080001f08001f7612381013602c0c40002080099b2aecf080060e5d2c005e080069d002298801a1241e4005212183000c0080258d000db08008080139f070120802222854c00060801d3f13f29080140800eb70061a8813e0a853c026208008e900703880680803d4300ecc88472360f9c00180269f40006029748002c0800e4b0467e08006064f3c000a3a0d4000d208005bf0044ac807208004cf014e68802cd7dc20002e07179c004a08003770b47f0800c08006797e5ab88102,
  0x80064923c3dc808c0d640c005e772200018e080189b0bbb148318080028d21e284813608061c90004988056ce435c000c80fca4031e08011d70133588028080013d04021880088c585800600a4b123000008801e0c6fec001c0804bb300bd0c80127be850000e067d8c001c0805f7b021b94804201b2b80054053f10002a080100f000e64806008d8c4000c0808da700dfec804203b9a0004a0801fff008dd4806a080420500db78851e08063c00ea080078d01374880102d1fc80020d199f8001808004430c7a98801c08094e700f7e080600800a7f03b8e08020ad76e00016080c2b300026480300913cdd00003c809608001e7608da8805008003ad028e38801e08008ef77a40c8072028dd8004c0d8450003c751bd8001e08002e7008c6481b008005d120d4a4806638643000f808233b30010c08030080582b026de080dc08001c90aac588014334a000016,
  0x8020b1003138805a0800125076c8c800815783400220584a00060080007f08baa0805a0204fc004a092bdd3000038800c74a70000040800ce51c4778802a0d40940026111cb80022044bd4001a0800641006620800c100478000ad8b9f4002a08749750001208008080090700d750804e0800757003364806644e7d80004034320004e0800a390016a480920800fd1002aa08082304f2c00060809073000d5081ac8e87e8012a080034702ac2485d6080142f001a28806c3a2720004465eac8004e0260bc00160812079000ff0800e080e4a9003c5c802208004c7551eb0801e01c9140038bfdf8c00060800115080038f01c779006601dc5c00100800a7b0b4624803e01a9f0000c04ffa8000a080a65d002cac8002080003b080004779886100040802b8d025b78801e08025ab00aca48114253824000e080018d02d7b88082080349101b03c80380808e79000eb48088,
  0x8022e5000bf0808e0810d3f001dc4800807843c001807dd8c001cad882400721b2478005a080768b0027fc801a615710000c08dbc2b0000388030088edef0000288028084086d000078805433f3c0001429b3b80006080123744ef6c808e0803b8900993080080801b650b306080040800f43012ca880120800925009414804e080001d08003f52a28090012459dec00180807a27000c24848e080238f0045f88214080033dba1080812208028bb004f4c8028d0311c008c0a7a4400ca086670d0000c0800c080068300cc78804408004430072a0804c080006108002e3060739001808017cb012b28804202f93400141e1ccc000608007737e1ba0802408abffb0000288034d679d000e408002330206e8803e0800da3019f9c8006080010705dbe0805208000610b9e74801208025cf0902e8801a11a49c0024082739700006482dc0801a2300cca4859825ddb4001896e52c00720a4b2000aa0804e050020cc80b2,
  0x801549001e1c801e3d02a0004604e45c00260a0c88003408ca18300006080300818b4d0006008030532aa00026085f13d00011c80360234b8003a01d5ec000c0801c4f0070ec8008821cd4003c0814e2d00053c809467eb4c001e08012d1007830812c3970c8000c205800000808063f5008330802408005fb00335880228465c4018c08c7f570000548302080ba5f0099c880f40824073000420801a0800119ba7fb480d88ae4a402080800a57006a2c815208000c71e63688046080138b003384802a62c898001408002bd18c2c080a20801b9d003934801e080247900c7408078082dad30004f080580818daf000d20802a020c040026057d0000341bff480006080006d03d9ec80240803509083ab4803802b3f402c8080074598fb4480083af714003a08135d70039c080aa162b54027002e78c03b212a7580018080298702461880022cac1c0072,
  0xd6b7800026080011902987c803401ea14006c080010702ed6480320880f0001661533c004801f23c00120800ed502c79080f22fc35c017a0363580210182be801420b796c010432092400480c1f6c007608000ad08001e7043cb1037e080e02d002754803002f58c00380825d650000d4800c08025730010f4800408000df00fe1c81285b3a74001628daa8005a080480b00b55c8006d096f8003808064f7005138806007415800a20809e2700447480480802225005af480a808018f500145c801608001610a2ca88050287fd800060800e3b0800d480360800e8f0012d080ba08049d3023cbc80301edcac003c099b14002a13d53000120804ad50011ec80a21ca2280072083ebab0001dc81f0042cfc000c08e7caf000024803ebf1910034208000671a527480e85817cc008a2ecc0802d209b398b00001480400801ff30625748014,
  0x80f5c90043ec801e08059bd006ab0800c0801a2f0257288042052a9400262829f800220804de101ddb4804408008050200e480f406981c02b210f2f0031a0ea2e40052229ea8008c080001330e080801c355e78002c3b0170000aa7cebc0044082e1270006a4801c7ce2f400380802263002f548058a81ddc006208741f7000118806630a7740094cf993c01700801b59004d748018210784004e044188007c031e60000e3e1e540016096708001e08001391e51cc802a0802b4b001ae8808c080139d02dbf082b20a27b403b493bb240046082b28b0009d8806603d8540084084947700018c8062080094f46c64080162614a4004e080004308007c9037e19003c08368630001808032077cec00ba080a9b1000ff88004277020004e08000b5d520648014080075716a86480d2080552b016418801c08102ad00450080ae08057af005f348012,
  0x800095080037104b18100660801d8700aa64804e0800e6b0048488024049830005013955000c4228af8012c080007f0e8e90800e0c4a740042055af0004e05cffc000a08000f1b2ad00803e0800e7102d58c8040080006b08001cf19adb503ce08018130cd17882760801145002b6c802a0800dcd3f4328800a082abbf00012c803e080395b00842880121cbac400ca08005ab00c06080480800c83049950806c08001af137538802608001b108001f70a8ebd005a08001f3032d9880521f167c010a04534000f60803ae500557c8094bf616c002a09a1943000018801a27400c001604996800067e1aac00240800a1f00d26c80420490200014080010116cfd880a008007790c58c8801e4f13ac006208d931f0000388046081146100039c80020800b2d90e40880540800b5d00ba8080780805cf90007f0801c1f29d800801cb128019008031a9001f68806e02f1d4008e075540014601a9fc0004,
  0x80026b0614f4806cb438dc006608016d90172c88194080b7a900287080ba0501f400ee080011ba92840800206c19c0040080015d0a6f748396a790d0034e080079d00b3dc803c08012530034ec80483706a4000208115250009b8803c08001a508003a90100710006aace1c0060081f33f0000c48004082c6ab000abc80a401f2a4003a02d5a00044080044900daf8807e0416d4005a02b418001c462bd0008417a5b800080e07980028221ce8002608002814660cc80280800851005dfc8086089ba0002e484734002c08000a78ab32482520801d89002368827c080d7a100025083dc60b2f800d413ba30000604775c0040226fec0018083470500009c80200c8e9c00160314280020080044f020d88804c08210dd0004b08050082846300055080300304900010080076101c7708012227ab400240800d1318a98c80cc0805a950013bc8006,
  0x8003b95d5610808008000ef02bb708018083ae6b00004083e450d518002e08051cb001ee4805005ad7c019608048b9000690803e7e590c00a008028bb00069c805c43fc1c010808004d50099f4816c08001bb019ddc8002080e84b000250800445ab18005408d9c0002a14604c001405f464004608002ef0948a8801209abd1500000c80140800481003f1480162d684000da094ef400060f4480000a09c547f00000c806e31e23000dc0679680020080122b00336885400ed3f8006c3308c0007e1bbc44000408070ff00039c806c07bbc4002a112ad000ce088c4c002e080089f84dab8801e08009a9151d0480780800e59001efc807408cf0b3000014800a0824b1b0004b0804e07938c000e08012290045c8805a08005f30155b480161fba68001e08045310084fc800e0835f9b0008008010080240b086ca0800808021851321708030404b10000a,
  0x8492970004288004028770000c0801c271207f8800e0d93c40016053610003c0824b0f0009d88072ad7b4c001a08009490129808082080040904061481920800067053f5880c00808fe10003a880140330100054082a8f9000068803608d57f700001c80840dc06c005a0806fcd0084e080228858ac015e080091d1d5a2080280800935004a70800e08003770108f483ac1a0ea400e60800209010d908048080375d016fc0800408000c70202c8807e08348970001ec803808087c500e434801608006fb0382e0805008289db00008080120241e4004e080016106fec0802464e3b8004c0e64600018023070006e080d459000ee4807e080173302348882580da09800ae080b1f10039f4806c080078d65ff0c802e08005b30f02b8801a080142f00b49480040802bf30186fc80320556780070090b28002a0809eb3001074807e08001f7009438801e12e0f40066035ac0007aa5b17c00ee,
  0x39811800180800de7002d48809e0736e400ee035ca002de0814b5b000fbc8030024bd401e60803fe9002528800c0800059080032b0399e10016095a30700000c801e0801e4d0e4d98800608009e3090174803c080019907b3e480780995f4003c53cf1c0036080366d0283e0802a080062bb9c304801a080060d12bfd8803c08000df08000e90d502100464a90ac006ebe412800b40800925007d508064224d18007208210b9000d7480fe2ca758004808006530031d880c055224800c41b9930000c08002e3084fa8802a08025730017dc80666adaa801320801849000ec4806808009350361f4802e080138702785880680800305071de880f008335570001e8809c080049301766080d00800241a47d8081d0080095f94cd60812a08000b5080010f036b6500084224340046019ef000360806ff7000e0480560c1aa8011e08043ed000da4824e2c21000072089a16300001c8066080062f003110801c0705d80050,
  0x82a0bb000150802a080007108000973832a5000c431964003e08000650261588010080a10f00afc8804a08001990ab9f4806a0806fbb01ef00803e080536300255480120415a0000a059f4c001e0816e050004b080626b04640046080a0790006c0801a08632ff0000448024d4aecc002a0801ee300afd0801c080654b008a48801ebeec540104cece6c00280800bc30048e48294080102b15695482340800e71001b9c808c0879ae900005c808a12f2d8000c0800a9700a5d08018080095906e420801e08018fd00110c801e8c24f8000408b764f000060803803b7500048080ae1300122080360801237026d3480ae080c36500021880d66ea60c00500800d3f004724803495b83c000e080010d080035f049f190006a6095400b8080014b0868d480c80f24c40022080359b0086b88006297d5c004829502c0044080112d04d32482be080d5910006688078100011901ec58802209ede4007248ab00000c,
  0x24f0400a2080bde300815880ca03c5c4001a08021410cb2a0803c08000df073ac88346082d85300018c80200803b3900161c8016080018d2c96d0801e08021e907a1e48074080279b001ab4804008007cf08a48c806e107030002a106d84001e0824adf000ee080180800bc3a251b08048185060010c080004708000670f14b900ce12b71c000408095b9000a2c807a082bb590005f0800a1bda64001430145c001608e24801862c01e402d2209438004001d4180036080616f01587c804e08207530002d08014080143b26f048803601a85400608a122c00040807087001764802608005bf15f7d8800a0396cc030c080060714d684804404946c00c623f738004263555400280800ae710faac802c089f9770000ec80180801615000ea48030080378d04ef348064080702701a43c80b60800e2104eb48807005650800080800dfd2f1b78806c0800f17001630801c08011ef0019688384,
  0xbf065c01962453a0004408efbdf000038801209e28d900001480541855f400060800c070014008072081381d0001b4800408056e7000f0c803612bdd80042022af4003e08051a10013d8807808066b90005c8806408001d310c2f0803e10fc240024080078ba7471c8016408300013a0806d2500359c810c082af590000548042087ab0009008020650052b080980e8e20012a22cb54014001f0ac017896324c004808000e308000e90115450030471ccc00b029e684002212256800364c63740062080130d00a118803408552a700015080f25a24dc0042086e7b3000118803c0800e2f031510808408032750645e88012077ccc002208000ad790e6080500857829000040803608007eb00595c802e8d4f380036080b9cb0043a483a8332334006201a128004c571920001808002bd0c4d7080200824f00006021d7c00160af1580026,
  0x8045af00654480360803e77001d18809c01dc60001c073338007e03dd6403e0080003504d13482804001dc000e080e42b0052108004080dc4900202880180800f95047fe880a2a97a6c000e0804a030007e880240803745000e3080109dadf0000e0804faf0046fc8076d62f480038a308c80016080013764fe9c800c0801f1b04d22c803e0bf7080018088954500003880ae3b52940030020abc00ee0800cb50198f085721195dc001c08000597ef5f4801823b05c00ba7ef9f00068080d50b001d0080540ce198005a0e48440022081517f000120803803d1f000647d09b800140800fb3019c00800a080041b237444805608002813e03c080b808e0b000849ad6e8003e0808a49001de480ee01a6d000440a69e8000608000b508000c10da7a5002e080007f080012512318100080801777001b7080880800025741060804a08004a9003ddc807e0b8f300522,
  0x801ca30073c8806e08007c90bd2cc801e0451a000120c0556b000004807e080298300c200803a088bd1b0000e480382dec1400d81ba9ac0012080296f002a38803408004eb004e60807e080006d08002ab02cfc5003208023b1001b80801808000c52358d0801e0b5c94004e7c05c8002e08397e10000fc800e080285b00c400811e0408fc003808009ef00b07480280800a6708d6848042080091d172c80805404ac58002c0800377012f80800c080005318e9a8801e0800329038b6c81c06bd5f403d8080078d707e4481d608015c11bb290803c08018850139d8809c1d90e000180811de50004708042080c39500358c80280800ed10b66f480a201cbd8007a08000df080013909aec5008a08001eb4763f080d60cc21c0008b9527400ba0800c11443f20800c091fb730000288028080139f004218801e0815b8900099c800c080079d3d2c0c80129879c0005454ece8000e0435740036080babf004df0801008013af045cf08056,
  0xa1b040004c08010a32bb0a880428e3014000802f44400ca47f400020002c800001c3d8678012002bc3800481c4d7800545b1bb0001a08006fb0054c4803008029750028fc80240250b400061732e8002208000670773f4804402dafc001009a7dc00ae0800c3104dd608038075fb003ea1cdc8400fc4fe84401320807bb301418081ce01e9ec011a084a57500035080482ec2e0002238916c003808003e55b3804802885cfa4000808008dd01078c803a087f78000c080130d0a068080240805c0502d19880545cbbf0003c0c44e8002032637800d63fd8cc00240800175080038f01545d0054080085910ca7c80560800e1d1732308010080038b08005770066310066dc188c00f8081c5bf0000dc803a4f8b400006069f5400d23148b0000e24d5d4017e0800e5d0723a881380319380468,
  0x4e6b1c002a0800ab500a5f080120800d790026f480029f1ca800340800419845e208006160c2c005408001a30d26b48026250120001203f4dc002401e7b400a813519c001208004271b328080288a41700018080042517fa00800604a40c00c008005f306a404802a080524b00126080060804f3f00198c80540afecc00120802197026c588080a44f98004e08007cf01298c80e8080ae6b000834817c041b04019e08315670006288486083712f000074807e2b2620002408eb5d1000038805e152c04007208091f1002e08804e1b6cb40030080af330006b480200481ac000a43249800a208c9ac3000024806e02cca8006c056450000a27a3bc001208010850eafa88036080015d08005cb01350d00303f1ca4003e8721b0004603ea2400d2059ac001e008000ad017a0080c008008dd0a548080300800b1b020e20806e17f2cc0042,
  0x930a1700002c808a080b46b005618808ed83f3c003ccc62c4000c080038ba95f6c813403227c002e083b13500022880240800a75002cd0802c7816e8003c0804751015260805408009f5206f08815608016190abe9c805e08089950027f080745a7a680064036c6000380813873003bb08016080377504d85c802008013ff00370c8006080095500255880580800097179448802a080df6700099c80960819007001248803c080356f0011d080c808000a30800355029a4100a008002b300a500804a19d5f4002408000e908002870cce8500281c857c00120801fff0007b0808c0800277080058100a55902fe17b5cc00541a634c000e09e0a800ac0ef580002404c338002008004e100519880120877b2b0000dc801c7d8bcc00380805e130008cc80064182a000340800853004878805c1a3200068401ebd8006c080005308000c50362e10070080189d00114080084b0af0004608009f59b904c802a01a3d00006,
  0x94e2e8003c0820a4f000330803208007cd0c60c4803a08014bd006378802608282d90000dc80400cb1840074b464dc000c08049ab009544801c0206340002086d2eb000070804601db74003c8bc6d400300800907a30a3480660d2fc0003e080139d00a9648036081bf8001808003cb05acb8818407242001f8080320904b330800e08011830017ec81001738a4006e080262900b73883b20806aa3000294805c320ac401020818f8003c081f733001360801c0801cb5003b58806802c0a8001c1c2960001808000e9018e108006bb05e4000e080198103f328801c08051470008d0805608011ef0015ac809a080b8c100045080261dabb4002a0803c5b00be108010080141b01e9f08036aba854004802c52c007e2b4d7800e00dfad800e210881c01080869ff70000e481ac22a6cc029e0802cad01b8d0801208012b90563c4802a0800577589218806e,
  0x8434c9000068803c148600009c106ef8001008001bb080083300b659004a08000610a5eb4800604e958002a0800e7100325c801208001b1050e1080580801871002fa0804208094010003cc8054080448f01b48c804a08182a5000160802a0dc84c00d8a2c4ac069c8fc3ec00fa08003e50588f08006080da7b0014c4805a9bbf50003e0807ef700481c809408e71c0018c3b094000824a8ec00280292d4003064244400ae080037104fd40805a0929c4300000c801208430390000788012768d2c003c08be7b3000054801e080009d0689d0802c08005ad00f838802a0827e4b0002ec805e08008db0ec4a8802008018490aa8488016080e63f0002048002080914f008c38800602bc3c000c080202900e044805208016cf0077d081346cbd28006602354c01c608001853bbdd085f6080169702b1bc803683dd28000625883c000a0800419003738803c080100f011dc0801a080040f01cad48022,
  0x717d80006031aac003c084157500054c805c080019904987c81ba08014b7003648805c277ee00040191ca003b00805bb1000340801602c514000e08006f1021a588070080a10b00034881ca08cf51b00007c808e045c18012e080150b001454800a080263b086aa8802a0800dff0149dc805613ca68003440c4d000144e4f48001202074c003c05e2a400040800611012dd480ae080cfc50011888014083440001e0ef98c005231b5a0002608161f90007b4802207a1f0001a457154000403c39c00ce0803ff10085b880420e73f401fc0800d4f105714804e0baae0015208037c900695c82c808011f500738c819e08004ff00a110803602d39c000208008830a3c00801674102400203d4be400ba0807295000820800a080050b25f92c8066080025708002f503b34100440800c11004ad8801e0932bd700001480a013dcc4005c1d51240006,
  0x8023e301d920802808017b309f3308002080356f001a84802409f2e401d2029160024e01d14c00220800be9059dc0809c024e88002c8efa90000a21e37c00cc080072741e2b4805a085bf21000090802008001eb0282b08012080655f0017cc8010362724007808b84fb0000548006bec650000808000df62e540802a0f826c00f00a5f1c007208022a3005e788034080001308001d32673c1000e0803b81002d2c8028095ce23000024802c080575f0150c480460807d03003db0805a2d8814024866ffa40528083d73500012481fe1c78a000240802867000638800c081458b000280800a0b4c6c003c08068c5001b6c80080800b29001424807c0c782400d2021738003c5baa30000602dfcc003608005033a62d880300810d8900025880088752180006080959f0034cc804208092c500bd88802208000e5080014b040dc5007265aed00006080649f003f3c801a0800db7006c708034,
  0x8006d9028108804e69e45c0058247254001a0803ec902502881da29e89400640ac1f40306044ee0005007e8c0002e08006df00306c8002062660000a081a64b001cd4806e08003050b5270800a253cbc047408000670db81c806c46beac001a12b698001808044ad02b9e8803484c8d0005408510eb000138800808016b500ab98806c08002ef35f5c080701337a0001a3b1b8c000c08039dd00de1c8054080114502f8e4802e084715f0000f08014080007f2220688084080260501b6a08030240b8000720292240076092b267000030800202d92c01080347bc00220337c80020080026b020408801e08e994007208019a90008d8800683a81400120806c5b009418803008002c505d548816608000c50abeac80180800bfb00330c807402f7d4001e0800e1d003ce880241cc600028607614c02600432f400160ddbf80014,
  0x2bbe5c01ea080254f0fd7a083200810d1b000aa083702d03c000200800199027680800a0800c6d043884803e3fb7700082080148d000cb48120973974001e081f8fd0007508024025c68000672c03c001408003a900658c807e6cdbf800480851f8001e088177500002c8012080af8b00098880180ad162500000880100b074800021110740034080f4db0016d4801808017d5000eac80560800c5f0019d0812a09325050000248042930f18001ea5c89400241cf5b40054080067f00adf48032359e28001843332801060802c2300dddc808c0810ca9002a5c827c100001d080003d1840fd02aa080374f002628805c0832e4f0000d0807c14830800f60802add0a36bc80ba080cb350016088020080028708004d5015c59001208001910e6a148046080005308001df037399002a1715ac0014042c2c009c0800e2700b72c804208003370865708046080377f041a5480120801ea1002880804e080010700f744803e,
  0x81fbfb0000a48036804b6800c008002a50083f883e23c668400c00802a5f029ff4800209bf90000c698f78007e030e6c0048080101f051b0c803a0809e530081d8800e03f8b4001c08000d3080024b01d09500ba098e50005cd4e1a800305741980112080151f008184800803f12400040801ba700507c80084c98c40058080016100bff482ac08127330011dc80c808087710014ec8012054490002e502a340068252a7c005208000591bc720801a03b86c00283998c4005a425ec800200800c25021ce88070081050500316880ec20f3f0005e080016f0864e4800e052dd80082c565bc00060802f4b0009a88012621da4007408018a70c13648060266494007e080002f05bcc08034088b0e50000d88032080021d08002770147150024088ffc00280816997002034800c080c827000294800e08000a3077e88804c08001016b0df0804a019e1c0024,
  0x1bbe940172125e8000180d749000c8080107320e4c080120800923003154803a03a81800200800fa757bf68801c0800b89004650800c03df380396a7cde401263d57e0000e0888abf0000d4800c3663d4006c0822315000ae48004080c7310004bc803e24bb10006a2cf574003e0800f5900614080420802ea30121dc8132078d280268325ed800f20803fe900052480702eab5c00720801a3f0076e0802c03f628002a08034ff00382480400800d8108339481d002272401560813b1d0001d880a6411edc00440809acf000344800a080040f00e5808006080c3470003e4805a01cec00014026a880088080024b1967e8800808426b5000278800a496af4000c199074003c0800fbb034b0c80720800185079710801a09f48401cc173acc014408007c903cf0c81160c69b0005808004190f30c080cc5f4eb8006c521d300056,
  0x80051b015770802218b48400186a27ec007e08002410800727006301001a736c34009002996c00a02fc61c003009732c00780800f4f01eeac818c080071f0800815002cf5001e08017f50bf7d88074080085318892080180fc29000240800955d1dfc8802e174bac000e126cb0008a18d47400ca08003a1004bd8807e0f7ddc001e0800985102ed081f8081e835000120847c0808c390005a8807e080e189004ec4801808d74eb00007480961528d0008a08002930dd824801608009719aef308038357d60002a0f503c005a0801c3d00999880163232bc000803749c0016082c435000330803808061390003408034cf8b6800ea080023300b28c8056044d68000aa6197c00080800ddb01b6f4806008339e300004c806c08024dd01caa4803a08089f50009d8801ecc135c001808001c908002590685a5001e769380003608003e5003f3c80c209e64d500001081060800abd0032c48290,
  0x8003a900731080040805a9500109880320d52d4004c9e46b400ce64465003001e859000be081bdf700009c805a0a5540002408046c700058880380287f8004008027d10512b8815202403402320800a970085808018d00410007a08000bf08001bb03ed150102292d0800780a3dc9d000008803408003050e2e00802008018b3152ec0800a333edc005a080055d00493880300800be90018d881880800ed1149a28805208001cd0a818c801a5a6e50004608004a90d17cc80c807718c005a0800239178720801611e1dc0008883f4c0012085fe130000808004080203308a5b88084765ff0008a04b66c04ee0802029004a80808208010e7001674803c0a6544500000c804208c28000cc4dcc5800260d47ac003c111d0c0096081f98b0000e8814a08028c1004dfc80a00b38740026077d08001c59e9200002082a8b1000424806c0264d4002a,
  0x80006d08000ef0cc079003c0800a9f005e20804e0e7d5c00c0035dfc0060080205100792c8032080503f007c6082c808004250071108048d72a4000060808f69006144805a080387d07878080960804d8d0032dc805408021f1048d2c80f8021ddc007818407c01d43d81dc0228080031d031bf4806603fd88000408000a708001d306fc010014023918003c098420011e58d6c401340808cc50049dc801008069e501be9480180800257009da4801e11c6d0007401d6a801780800a217a93e880f0080924100019880c2080f93700124480a0080345700330c80365aefe8006c02ffd000200cd8d0006a26c5d4008404b03c000c08003f10b2e84821c0801f0f00cb6480ba0800cbb1b0630802008000b30181f080362f762c001e01f80801121c491c001e2f8638003e45491c011808001a320cb8c803e08014e720a9a08028080018500d41080084773400018,
  0x800869044d3c80063cee980014c39d3000120801697000c5c800674cfe0009a080110515aac4802008002ab014b04801eb23a90002a13ae3c002e604800003c215b9800662ccd2400840e0c34008a0801337000d208050157c0000780800097042590808a080a759001d8c814e0800ae700e46080147291b80016080075101428c801a080050901907880b4022c9000307855d0006a01cbcc04a60800577002db08010b172900030082b04900051080480803c97005fa0802610f024008ed4b90800a208006df077034802a04eba0008a0ab0b4002405f3f4005a080061f006ff0801801b96000982b8cb0000608004250046b4800a0e10f000368a156c0042080004f080016703066100aa27f164003a080a2d7001cf88098080167507686881262dd8ac00180808c7b0019ac800608029d703856080245d84c80040,
  0x3c34400040802a97046fec811a21c348020c0817d2b001610837808008bf99920081a204806c0066080a26b0019b0800608014cb00c39c801e08006df009e288050080016f08002dd025389005a2ff7f400100806c5b00060c80b003181c00480800043218d1c813e08a1d5300002880ae0a991c001203b87800061c1edc0022080011501f008802408046270005d0802404a1a80030068d18002a080c3b5006bac80800801a4d004cac816008f761f000024856c0dcc9c00fc2ec0b4004608006d30067c88078154068006208274d5000a6c8048740da400420f4d30003c080064d3359c8803008009d90d6dd88016080006b08001bb14efed008a080246b05bed880541ad570001e15993c00140197540082080072703f10880260817e45000e9c802a6077a8015454b5e000200800425033e60832e081773500035483b60765b801d80c979800540805cbf003900801e,
  0x31098004a4f28cc002208025f700198080600804b1f009e4081e20875d81000154844408013bb003e148028026fc4000c10c52400360802b27003060805408023950010f880269978ac00040805107000c3c804a0800fa1001f108022082bff30001448024141d44007e0805b190011b8805475cea0003e0801fe10251fc801c019bfc00140803ca700089c80b40852501000034802a080d8250027888070385548001408003010d54c08046080037101f974808a08002ef080044f007621026699f79c002808001611696d4804e18f4c8022e080050900387c80488723f400422f8248004a08002ef07d5cc8196080010f987168823008004630092d8800a664224002c0800df3055ad4801e025790000a08008590023c4802a0ecc88008a080358f00216c8056080dd53000268803c0802e3f00377080404e3750007804aca00008080792b00023080dc0809725000e88803e056f9c000c,
  0x5c3b8c001a60f220001208030d1000784801608002411369b0803018ee50004804b5a0026008012310e512083c023a16000f45427a800200ce288000a0ac4c4004e0802047001008800c064c5000780fb88000061767cc00960802287004d588084080006d03e6408230082439d0002e0800c0802c17002ba88060c6e788001c080043f06e7f0800e08037f700f554802808001bb1cbbf480080801b2f00696480040800a13007e9c801230a308002608000ad03dd748040080033b00b40c807e08161450001e0806c199758000208003b30c41e480de08005c9004b0880c04d198800d208003fd05d1dc85400830ec00842833cc000a08000350f3408802a0802ccb000f54808a080099b2a2e208008080194500d130807c047f280174080268109b310800808003470063a08048080be270011b0803084aa90001c08016d3008ef88012092b39500000c8042080904100c330803c,
  0x1a3ec4000408004092eb1a4805c02701c00540800139080014b01108500529f62d0002008007572ad6f0800a0f912c001ad870b800480803cdf00bc48800c3506c000e4028d98009a080dc9f00087c801421e50400905fe8d40136acdf70021e0c56d401262586980064aca7c0006e1ba7a4007607a4d801160803ae5005adc800c0801d9917aa6480a80800ed5000fdc803408069470031bc809e8578c000460ae9fc00120800d01032250800601e45c000e1960d8000a08001c9063654804a080025923114082aa79b03c0102853968008c08026150006d08064080612d003678809612bbbc00240805399003474825280097000500800d1f0858d0800c2eb818001e081fbd300043481b608010b1040cd08046ca77fc00320812725002360802a08018df01eb3c800a034f38001a0bb774005808006d900ca148060,
  0x8009fd3666008048080004f0e157080c2132f7402bc08e34ad00002480ec269a8c004c080042701e6cc805008000a76e5fdc801e080121f0070a88034b1e94000060804963000cfc802438af6c019a49c1d802ec0812ccb000c6080ce080485900601c805283d060001408024dd008ea8805201abd4003802938400be08e9ae9000018801408004550048408042067e2c003a08006b907ebe88048052cc8008c26446000303ff140001e080697100063480ac06dcd40012080051559956880e41bef4003b436fc7800740800e95005330805a08258a300112480d601aa30009207156c00fa080b8bd001d288042080008b08001bb02001d00a414ef6c001e0800a4907aa70804c0800f0d07e978810e080582b000b7c801e0800049080009703570100260800f2900def480a27d2df0000c033b48007e08005e702608c8028080619300096c803808038050004f480600800283b82cd48030,
  0xbabe00024608ab80016c708e4002c080227500144480100800c3141e2cc8324082634b0000cc81e0080683901635c80260484a0001208024fb0026d480a803b03c002244b2a8001a081e8c0016032e380048080006708009e30250990074080060d04189080be0806b8701389c810e58ed3800f008fcb80036a7cd5400500829cf500095c8066066400001c0800c890c1f088050389e48004c080042d050df08018084660003e08066010003f4806c48139400de9534d00148080050b028ec0805a08016cf031fbc80620801639003278800c040ed000480941415000020801e60fb5c0108082250d00007482d00f7ec401b008002cf027434802a08007c9962b00806c097ab6300002880160800125172bfc802405b9bc000c045c540020080033d00c58c80280802f4b00078c809c09825b500000c801e1c5498002a042e64000e080007108000df024fe90094,
  0xa1103000440826d8f000c68841a0d3a0c00d60805f99010ea8800c08008cb3ba9908038290860000c082e10f000278804624198c00120801619025698802c0801877006140800a080279b015ccc806c080058f03fd8c805c0800a7b078674801e5976a000460817e7f0004d4801808006fb0d635c80b60d43c800127ad1ac00182e9e1c0010084a4f50002ac801e0803929021a38803809ddccd00000882565bf5e401ca96e9480004044b50004402ae38001048bce8001808015250479588084080062f064830808009dc30002aac335400360a4ed000280800b89007c2082ee08013ed00183c81ec080e3ff0007448002081ada3000ce8801c5db1f000140800dab1578b8807c02ceb00038315a6001061236fc0060452634014a08005cf0046808032080305500c17c8036081ab33000130808a0803e33000794801e12e4e0017a080767301247c8126,
  0x803979000ff480063aabc0000406cfa8009c08000130c0d80c042080946d0026ac803c0800fd91046f480204dd81401d20802467009ea08234463de800740a30e2b0000108010080bd8b000210803008003590d1f70806e17e1cc00480802a5f001e2c83eed4bf9800140801d63028fa0801e9cf6940030b45e6c00340810bb300029480123d59180032085af1100004c8010096f9c00080800be90014e4802e080095fa0405881d008110bd0001a8803c0e1fd00136053cc401fe0825bfb0000d880020811197003c2c80cc028dbc00465db0a000ba0800833073dc480601329b4003c06066c005c03d3ac00301acffc00360804429023fb0806002c33000649703380032adea6c007c03507c00384af16400d2080108514d2c880460806421001eb4803c0463d4002608027ef0123f8809a0800f5b0806948008080016f024a54800a,
  0x34af70014a0f5c040020080587b000584806c08009fd003b3c800c086be1f0000d4800a082218f000dc8801a32a58c009a08001a300a830801a031d440072192e380036a07b040190c08a5401b80806c7d00713c80180804b43038944800606f16000520801c4b004ac481d044d764007c668b5c000208c1e000640805bf30009d88026830fbc00a208039910354f880ee1d6de4011408052c90017f4801a5e321000ae080011b01966c80360806d25000718807c08000ada27a708192080230b00096c80120c53e8003008002ef01141880360801b370f420c822e429c600096023f4c0014d47df4002a4599c80040080079f18baa8823c0418c00012cc8cb4007e08030ef000ee0800a08006d30cc33c80260817dc1001ac080422038dc00fa039f48000202fe7c009634361801800803127005fd8806a080004f120e1c80bc,
  0x8003df086d3480100e2fd4000e0800a1f0017a88016081418300288c804a08023ef002488804c9db2a0006e080290500323c805e08004450594a8803c0809ea10029d08032600fdc00640800a97008cc480180be5e40024080fc9b0041948032080011b02d2388010080081503a728801e0839640012081f25b000198807a2a2024001c08025e100278480601874f400300800053b1e0c4802a080146b00454880da09a01c019c0cac4403d208007cf01c5d882f02d19d8000a24e1b400540811299001ca48018080201100386480120802063000ca8805a0985bc00083e10ec0064080248501de4480c2248408004e0801051437524807045984c000208078ad00224880361b40fc001e194cf000ac01d62801a4170f70003201f2ac005a080147101a24880040800115016e308014080d7cb0002788024080000bb5f90080b808001c10460b080740800137040ee8819c,
  0x800d81002370803c0804f630117a880320800b890b4a54801e0243e800600800df3004a6880900807c07009ed881180819061000d08816a1349bc06e814f39400141cdef4000a08294bf0006a880201c90580022081a21900075c806208032e903dba0807812f230000a03074400200800af3002374801c03732c00263c0988006612c1c4001634f3e00024a195c8002a4a64e4000204dfc0001e13258c00c40800e7d02556c8012063d68000e33a634006067895c01120b6d180048225918007423a32000300802eb706e180802ac37724004608004250718e0804e02f51400140803761000944807e4d78e0001e212a5c00640a974c00145a110c030008001b1009d2484e00806f1f00b23480280801433004434804e08111bf0001c8800c08001e703ca50802a11f3ac00480800b031b471c802c,
  0x8003cb2cc124801a045d1000240800827057c388028082d8fb00007880080803d6f00e4b8806a080ae8b00018c80320800e09012d708064080265900691880ce2fba5c000c1963f4000a47f9400024080100f004cc8803e16bafc000a08007eb00dcc8807a01fe2c003a131280006601aea40006084e85f000048801802dcd8002a08061e100e7b48114add9b4024c02f7540132080c365001500844a080403100546c80200c4905700000480060e27200018212d10001e07094c0006081cd1b0003e880342dc840003c080079d13795880380807885000538800608006bb003a7c80540805ca7009a348024084089700046c801c3b1bac007a08031610035b0801e02917c006a042ae0002a04eec4001401cc8400424b81a0003603edbc0052080029508008f9006151004a08011c50d7aac800c080076d01408c8012055940001803d1500010,
  0x253e0c0326166a9801ea080009d0b304c800808001fd6fcf4c80161ad5880032080092537ddf48058ab9aa4000e0dba18003a080cd9f0007448098082dac10001c4806a0802719000ab0800208032a700247c80820800313080074f0064c900860800d217564f480225567b8002c489fa0004c064c98007a03e4f401f608007bb4a59088012081cc5100021c80080807b770003048046080854b004908800e07e41c001091cfec004a0840981000338802ec9ab9c000c08003c7080058f00bd9d0008080303b000be4802e106038002c08435370002e0802a0a0bf370000148072080b5e700017884140809a75000380834e06e8dc00280800a7f19ed748018,
]

theorem S0 : RSFrame.seg 52065166000000 52065166997230 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000114100004454140145100145050414115104405114451141010400544001114411045014141105110401154004104101004054405054010004104544141514504054555515115554115541155515555554555555555545154555154555555155555555555154555555155555454554555155555545155554545555555515155555555155555555545555555555555555555555154551555555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065165991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52065166000000 52065167000000 52065166997230 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000114100004454140145100145050414115104405114451141010400544001114411045014141105110401154004104101004054405054010004104544141514504054555515115554115541155515555554555555555545154555154555555155555555555154555555155555454554555155555545155554545555555515155555555155555555545555555555555555555555154551555555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065166 * 1000000 ≤ n → n < 52065167 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065166000000 52065165991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065166 <= b) (hhi : b < 52065167) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065166 52065167 RSData.cov b hb hlo hhi
