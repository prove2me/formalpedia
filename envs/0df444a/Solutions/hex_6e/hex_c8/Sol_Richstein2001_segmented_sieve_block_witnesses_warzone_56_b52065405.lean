-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065405
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:57.201185+00:00
-- url     : https://prove2.me/submissions/d6d639df-3ae2-4b61-bb1d-3bf7b5bc36cc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065405. Every even n in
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
  0x80031d00ba0c8050100002bae0f648198080c74027c41d134018a080094f1004888134080004f049ac081420265740098083c32900013c804001c7f4005c0805c5100170c802a097580000cb78fd800360800a6300448c8040051da4001e4e2ac0003201a18c003008035e7005d5c80460e2ef00012d29d74002c86f66c008e08001e7014ce88006080156b0cdadc8072080179f002568801808118ed0031688018080020b00a1e881b80800dc71cc9a881de08002653c119482d8bf2e5c00480800a8b002e54817a0802881001d0880fc01bad0007c02f9e800741b3cd0001e080625f0067fc808a038480000a08000ad0585e4801e080051b16ffb0801e0800bb9028efc8042296910005043bb90002289829c0038044404001008015970093e48032080085970faf880160b277c001a14af8800220801a4d000b1c80323de290160c,
  0x5d7ca0001035f7c000e608044c9000a048136080aced00073882a23f9c34037208000b304c5e0800c0816a5900122880702cd13800920ac77400520b6fa0005c080cac300141880a006b838003008016cf00808880060638ac00200c385c00bec7bf00000c5906b80060080187f001cc8802c08005cf003590801e0df67c0028080089f01fe0c800c031c8c00080802a13001c6c80a0080844700110483140804613000c9480fc080172702546c80282205e40006051d2000181466700062080058fa02d3c800c1ad58c00100800647765eac801a772600002802c07000544535e800fc02193000d4172148006a0836ac30001bc8018080028101f08c80240805e69000264807206b0b800244669b0000c08000611897c880360937b310000248024080b633000384804a080020901c150800409b626300001880020800edb0091648040,
  0x21e04800dc0806803000390803808001fd04a2408036080016f17952480420801f1b000af08030ab7b50002ad69d2c0054ac98d4002810f434001a1b77900064082561900007880f80fdbc80160080401b0091c8827002fda8009e031214003408000b5080022d10086d40140830bb300010c803643bda00028d276b0002418d5d8000e1a15fc0046082140100012080240800529136728802c08004c7154880801608a0b2300003c80e008002cf07c94c808207e6900056080179f091564801c0800841003b94830eb8c450020a0808acd00072480b208011ef2e6968806e08008bf011d6480460bf130004804566000740803a5b02210880ae0c553400a208004a30c1bf881c60273cc00180461ac001208c460f000078801e0809a4b0022ec801e17afc00026080267b0008ec803c29404400641d30f4000e08020b1000db880100531a8008c,
  0x801ddb000fc4801e0800be10175788028080307d027fa88024080025f5104e0801e020ff4004a08185270000b0808e0801faf173c34800e0804945020f78806a0eb53c00e6021e08025003835802c4080d0cd002fd080960800a3903b93480140365ec000a11f7d800a40813a6b0013a08118197190010a04c8c400de08168d9000160801008018d9010200802a0802881053b74800e0802d43005d1080100ef1f000440549c80004084247b000060802a080280300ad1c8038066454005e08000b5257ee0805608cb4c500008c80180809e4700212c8018089db05000044807027081c005c037e5c005a08007cf0032d884081da81802386ad118003c02db10000c3f3ac8000e0ba314002203de180008d62388001e081e93b00008c800a548aa80012228d440002080365908287080b82c2e6001aa2e96a400c60800101080040700f24100ec,
  0x800821019dc0808a0806557001924809a0800a312176c8818e080dc61007454800413c164000606a428006e0800b298c3174807c080010d0800125011f05001208000970b41b0807458494800400803b7100229880082da3e801240800119b504d081c2062274002017b25c004608002230800295009cc1002c08e4a8000a5b5a74003c0b5134003e1446a0006c064558003c08007b55cf63080641b9048006e0805a17005d94821c08024d700088c80600800257080046900b8ad001c45000c000208035510016d8804008a0fdf000018814a08019fd00d8248090080a10f002a0c8200079dbc009408269bf00066c803e9294e0001c080051700d788800273079c00240800a8557a15c817a0802273011de881b408006f719350081440802cef06f528811408000bf080021d0457b10006080029500c774800e0a6864f0000088076080a6730017c480ec0807d1b0003f48006080302900a238800aa39d4c004408008271cd03c8024,
  0xd5a0800048291f300018080085f4560c0803802927000120860e400520828ed1000168833e0800d21440d0480226815e80024976f8001380805a01001bf0803c5b3608001a9fb0bc00060800e95002c0880180807af900344880180802ec3035858809c021040035402bfe8009008001f305315880281c10b8000608032b308e22480360848d0000ecef5840028080048b1c2204805608019330194a880820800119177dbc808a039000001e043f2c001a032630003608042f10041fc800c0800959004d5481c008002f91cb654817a02e24800805ec59801bc08038050057e0831e0800bcf066544812c1a2f34000a080009708000f10b29f90018080260f02b008804a031444000a080002b22b4e0802008005171342a08012cc718c0010080dab3001bfc804e080015d0d0080800621fbdc000c08009f716b5ac808a080099b006738808c3252b00138,
  0x34fdc00729cd688002208018ad17391c802601e4880142080014b018d5c815e238a0800f008000c10523d8801203401c002202be00001208053f500411c802abbaef8003c080040761f7d08006153d44002a3b805000560806401026abc809a1e243000148ad26802c80305580018081e84b0000a8801abc083404847815cc004a080064900f3f88004080015109801080aa021d9c007008108ad00056480500807b1700841c808e73f620003804f0d0004cad4e580024080005308001af043ad1001e82bc840002a92fb0002a0800b3f04915c802402aea400284d0bd400860880f5f00006880100801d231a524880b60801eef00082c805a080050b003338808204872c009c144e04013a059788003c080006508000f16cfa1100763c29f400120d85a000d80802fdb005070815208005570063bc807803f29c002e,
  0x8487800129687bc008e02c9e8002a08003552e779c80502f54e400ac0800a67b33b44805a6d0278005a219b4c0182080058f044a7080300803f0d02beb0808e080b9dd000d5c805a08077ad000b40805c08010fd006f8881360802ac5000bc480f848d58c00b2d70b98018201d9bc025e0815119002e1880120822d09000364800a08012c136ad10800208933c0016053be0000c08061c701f998806008013d90206e880c208006fb0046fc807668db2800d808006f702e9f881460ec88400a808001bb49e4ac8046031d40002a0801ad7001074807e080010702a5d0803608003e501578c815208daa000b40f8758003a080064707f38c80a25da140002a0805ced00a20c80180806d3f001cec80241e25d400060da0e8005a08009050031ec805402988c001e0800455005010801a080b3c5005974802808004b100b784805a08023f30020588140080026502f828828e,
  0x8075b50131b080c60714d4030a072330011c08051e3001958816c0815cd700246080483c1ef00062b1a0f4005a0800ae5004108806474cc700060080048b33dad081d004c3900070d2fc30008603275c0012080064d7a52a08010080018569d680803808001c10514108024080016f080038b00dd190090087aecd0001488022080040f004c5c800c0260ac001e0803941027150805008002e308002ef0068b10022080136d0057fc80ae0c4e30018204852c006a0800bb910ed9881e039190803181486f8005608027b3008d948054023cfc00526b3010007808001b708003ad00be21001aac12b4002a08000b5016a38805208095b900174c81b279cb5000660801b6b04f8bc8016080055702383880660801b6516ffd480120800b93576fd8802a0802e3302be0c8008ce212c001e081118003c04f25000a008004fd8f08b080140425d8004c0800be90022508020080003504e9d080b4,
  0x702f100414080366b000bc8825c029c10000c08000291324c8803c0800115080016f010c21009e0802a650082c480161798c80002085cc3b0002a4803c02b10c006a3f94f800060800f7f0119ac80440800ed1002efc80e20800cc702b830800e12aba400820800c5b02cbb08128d36d20000c08006cd046ca8801c08050c9005850802a080037719dcdc801208013d50200888084630e7000ae08037f100f024802c08004557b296c802e41004000600800329425400828e7c2bdc01980863845000054803e08198710000e8803c080224f0050c08006080da29002d14807808011ef00196480180359240046080008b022f088050080e401000778802e037a6401040800ceb019654807c0a20b4009081387c00a2080006b243498807879ed98001408000d30ac2b080780805003000820800c08015c11de298800c0800f3104aad0802205244c000c0801d39020cc4800808000c1080010d0189750006022e2800b4,
  0x6861d40042334af000b40800419008458801c120ab00092080fe95004354803c08020b90da48c800a0803a6d000d80803897a270005a876b44017e0395a0022e080029342b88c801452c36c00a8080f1b7001264807864f304024a2f1c4800da08006070542fc817e080ad050003d8800808010a50479d880107f3cc800240801afb013860801e08091c101086c802608013eb17a158802e0234e4010a0ad7f8002408000e5379e20801e05a17c000c080c307009acc800a038b3800080800049080004f0a8819004801a30800700877419000138809e46171c003c0805d6d01e16c803001b38c0054080026900e51c803a0466f80044080048b02f300804e9cde94003c0b9cec0082080dccf0033a880720800eef006834803c081177100015c80b6080315d01df20800408004e100d7e8802006bff80078080c6dd0017488004030c60005403493800d4,
  0x80013705cbc88020376b580054087231f0000b0801c0802cb3003c4880ec17ad0001cc5000e8002c08001cf15ab5086c401c1e800320fac7c0012037700001c842628002608019330bdee4802e01e8a0004208004490c9cfc801408391b70001048030021184000ad62f000060080e095001440801a0803bb90123f48018b94304007810000b31aa59c803c0b8a3c00c6082982d000248800c0806f83000470801c08001611f18388006080178d01107c801e3d87b0002c047458006008001fd41b358808e080115f00396c800c0368f4004408024290194ec806430dc5c087208561b3000290800a080008b0ea6cc800605f7f00018036480000801e9b000e4080cd490065488052080240504b3848002080771d019d008010080044f0098a0803c080010f1b610880060bd234002c080031301b254801e080049d9545c880100802ff900f558806008002e31f92a8804a,
  0x80a5fb002e388018081c78001e4054ec00540903285000054806208536c500023080d60e9874016401f8ec00900805eb7002204805a5a6f9800180801237005d28801009c9e1700001880066ec9f40050080039700aba4800471f13c000608007510201488012080a279001fec802a0800abd06b1c0809e0a027c008e2d09d800360800425010f44809c0801b050383c4800e08179ed0002488004080010102136080c808006fb013b108054088ef6d0000b88066139bdc03640463a400240800d8b054cb485340800755002bd48036077898001a0858547000244803407f95c001aa11e08000474b8600020080022d0138a0801808020ed00da50801008015830e60108096143424000621dd88003208000e3323c8c803003952400240891a8f00003480124872c8003c29539000700800907336f9080680801169009a40803c0978f8000a08095570012e4801e,
  0x800e8f5bb3cc80080800869009e448058c52e8400a4052a74001808015970025dc819e18b4a001740800053033b68807808155f50000b881d20800529d1831480900b7864000e08ddbff00003880220802b33010b84803c0b2e24003883daac002208001b10dbb5880740801aad011c90816c08010030017b88098350e4800c4080017f035700803e080310900406480a003bbbc00380791d400280f348c0054100004904931480062673f00014ce289800101751e8009e3f232c006a0e542800360800595034674814a080d2830014e880da08131dd002594803c028b2c00fa080a4ef00313881b20802113007de484c80815a990005ec802e09f709500001880060801951000bf4807a08001c908001eb0273e9000c080024b00e630803091d5f000b41b4fe800420800a6f04f2dc802ebec578004208002593c22ec806217e000000a0800c7700219c8036080022300b880800c,
  0x80c86b000718801808275f30000b8803c4c51600018080007f38ebb0807e359924025e082fef100078880e408343e50002b08430080065b2ced70804a080012508001671ad49d00060801087003c10809a080023b080031d0079ed003808069430037948006022100001678cbc4004208006c50199508086081a3f3000fa480100eaf84003ccd8c540036080063d8e7ac080020a54fc000602fad0002a20ff740006080095f001cd0802208061b5005b448012ad12b8004802ce0800080390f8002a154234007608007cd010248803605a4bc006208004c10605f880960327d4000682ca20002e080016f01473c81a0080002f0b16ac804e01d39800d6081d82d00039c806c080e00500012c80329952000016080455500930c812c180c24008a080ce990006188054080253100114082e80801a2d0353708056bf832400361f8ba8000c1276400004080203300358880d2,
  0x80b633000350805808001d35ffac0804e053bec000e08348e90005d8827c0808819008ed0802a6d6c3c0046080045503b2b0803205347c002a0223e800184296f800100800035080019960d42900da1d0f6c002e01f218001a8fb78c001208020e300a240801e17588c003408001670872ac801e6e7360003c171a6800380897e170000288034075510002a021ec400440828f4f000c5c801e240a58006c4df62000280804bbf000e1080200801e4f0123d0810203616400d67b8b20037808143c900039080c608a730900003c81da080058f0a5ab0803802684000287fbcf00036080013306faec803608001011165088020080283100e038801291790c00360802b31000fb8806608001152dac5480220256f8005c08000fb23fc8080120238cc0024080028d142844803a080380b0004e080f6082d2a500005480180a67c40008080065518e5348036,
  0x80026901bc20800a07d214001e080c0f100141080325a4c1c00102b9734007a08002cf01f5b880160800277046b24804802b11c004aa95d88067693009c00020800779041338802e08007ed00c2c480980800f5b37da148010081fbd3000084800e214f7000340800df30015a880568282b4004008017630e078480da0b3ff8000601b884003c0802d9d0044248022080015b024fc080a8553110001212392400020891dcb0000c8803001de28011a11975c016208019ed145310801008006173ed2d0818086bc50029a080063d0293c4801228d988001a08004252c8c348006080150b000ed880900504680022092e7402580389f4001406b01400840e00ec00c608000b5080015d1c7c79000479e7e000260800823027c04804813115c002a0800be9007b1080fa0813f07000e1c804a080215b00d4988036124bbc004e6a20200018,
  0x879b5f0000ac80102d8f04001808001bb041d9c8038100a440030080195b00d1d4804c080592100237c806008027d1029cc4800608008f5002a3080c603525c02760801ae305d378805a080198104bb34802ca22df400163c26a002de080c065000cac80600b0fec001c08007d30159fc805069b80400280800a49139c2c824608008c300255081080800241010aa0802008000952620a0802208007130bac54801a132fb800720805fa10006348054080107b08e6dc804615a9b0003821c560004204bcbc0018080179b00196c803c0810f790001c4802408012370d2eec801e0800e710018b08070048db0001e036b1c001402058401f608024f70006c0815e080b2630001ac80780801a4d0009948004092cb3500000c80a431c26400280204b4009240645000d208361390000a4808225e73801be74882c00460800f0d0172e08030c96b40002008041bd0003808030,
  0x95278b00001c802a081e9ef00046080b4029e28022e0801df50c753480a208014451aa6f8805a18842c026a080156701b01081da080078d0154048088082fb970004a4805008003b904d9fc801e07c0d000700253500018080038b00cf608006080215b023a3c805436606c00383ba95c00224b1bd8001e081eba700078c80364e573000cc0bcf880062080a3ff00033480ca08003a12139608048080b8c7003db081e008002a112ce70803008615f1000030800208024cb01a984813c11574c005408020e30016148026440680004e08df8f1000014803c080015d080020b04a34500720806fbb006d58834808038c505684882ac0da420001808001bb01c37080826ff954003c081f8c7000114803223897000480828927000700801c08006c5224aa88006080481d005b148054080023b057564806e0800af3311318800c085b9d50002208004080058f0c5598803c08015110011a080501b5000004008001af01c3808056,
  0x1cf800001a0394f4000423ca3c00680809c5f000404803c0801a1700764c806607f030000aa5fbf40078084217500003c802a026d48000c08135e90000c0806006c480003008000fb0107a0800e09ba1c00b208007c9032be080188609d0009c080006b080008b240e29005a08137fb00012c80500823ac0046080001708000670e66b90282080017b012504851c1ee2a400200800dbd0d796c800606ac10001008a9a870000908032085239f000034801e381f10006c081087d0006f880340391b0001208013690054b4801414f3cc00704ad204002c08001b70106b4800c0801d41000c1c801e08011d7010ce880160828bc50002c4806608005c9116a008044bc3ca80006b5837c00520801bef03eaa88030080016f151368808c02c8f0003c056098000c0811507000140802a01b8cc000c64240c001eaeba88001008013af067f9880300800293013c988032,
  0x80a0df000f5083de3cd37c010c0806521000cfc8068339e2c001c08067370011948096080083300d54880120249cc001a3244f0006ca8a348003a0e97b4000208026cb001660801c05872800866eb3b4003a080023b1f9338805a9ebe6c001480cc8c009c01c15c001601e348001202241c003c0802a6d003eac81141d943c015208033670089c080a0070b00001a080872b0043ac81e6694f0000d00803eff0352208440182720000c081c47d001bb88006080baf10018f48022080024b048708802a0800cf102787c804286d8a0001e0803c5b00819c80360446b8004e04467c004209cdc8000c0800529111fc0800e08284c002e08003972bc48880020d46a4004e5fdea801080a81053000008821c0802fab000e20867208002d70270f4802208008e91039f8802a084108d00012c8008081cc7b0004fc8046080238300a1288024,
  0x800b89031d80807277302400ea080135d0cb2b8800cd1579000480f4720006008fc60003c0a404010000088018081997f0008f8801c080015b01068080503fa5200022081622300015c8044080014b00f7848070082ec1500044480380804ad500d28c804805ea5401f608189cb001ed8801e0811fb3001f8c834208002f5073ea88024080332b0008408018071f1001261172c40048078804002602d958001e5fb3e400d806aab4001608059b3011a30804a080991f0050448006045a1000220834c7300009c8018080ece90002ac801e181380000e171bfc005208003df009b40800e2520ac00640c3aa4000608069470003308014080015d08005cf010bc9016208006fb159a0c801608038e104c51880140807277000370803c0800287901ca880ae1c6444006003f1c400c0080051100569c806669bcb00022080139119d67c807ad1c97801d408044510031d080c0,
  0x14b9e4005884f78c0014080016708001c105c495000a0800ffd001c0880080840009000118807208038710235fc803a08ca183000060814a0c03540020047f5c02f20807217002808800608046cf0013d4801208009d9b420e8807e090344700002480143c614c002408000e9013f9481a8080a1290027b4819a080087100ba8881e475d980008c08000c5bd85e8803c08050a1003a90804e08020a10425a480300800607041b94809a1d30400048080028d08005d100c4510006147e7c0050a431ac00665512b800f6884a7c000c0800955a63b6480280800b5d0835a480f005d444003c081186d00047480fc0800dff0083dc834e0804d27000a38809201b93400280a9d04001a080109d00181080b4311ac8006430c1e001622eb75c0132024018000e0800a3d67d2b480180800a7f001a8c802808000a708007eb01670500ae04ae8000443904180004078bd0002c08044bf001168800c,
  0x4b7bd0003c03ec1800cc02bfa0006461b7f8000c08005651020c0800210121c004c09797400aa080064199e450835e080161501ea8c81ca78290000a207540400408008ec009008000e320979c803662fc70002601fc8400dc0801297001e3c80180ede6400360805f110018f080c0080024b04e3908080080050b00eb30812472d3c8001299e6f4000608006b90026588014081ec3d0000b080040800e4b0118f8800c086f100068566b000012608ecc0066aa2970005e080312d012aa48002080195101fbd0801e6627040208080048b055e9c800e0800065094918801008005bf08008e1003319006861c7d8034c08003010697e080380800727001ff0804608000bf08002dd0162b5000e080004f08003b90990090010080dbcb0029e88036080098904a81481ee1d90e001aa064e3400040849a5900005480e60c9848002e080134900363c80660810345000690800e,
  0x8022bd001280803c024c38005a080052700b4a4805a041860005a0260bc000c0801a3f002404803608030d10103a880a80801ab103c868800c08004bda661008012080f87700085480128f52280004080027701305080860800f4f00ea348040040104001208001dfcee50080080801a89004f70801608001bb00f30c8018512934001e081c9f90002b8806208017770021c4800c08001af01ae9c801c08cc8230000548048084fcd5000354804a0801edd0016a0808208013bb00225c83e4049734007e08001853b6e38801e08045ad020b5c8306080305901ec9081440cb718000cbb62f0002608004e102a2bc80183bd854003c064afc00c60800a67b9ef1080dc080247d0038b8805c4c7a80000cb5d09800060804ab10086ec801208083b90002d880062004c4001c1607dc00260800fd3071a988052035b5c003e0d4818004e1f78e4001003f20400b0080215b03229c801e,
  0x1c218000066da934001e08121f7002aa881d00800059080026509ac290072423ab400b80801d3504f80c82b494ba840064080128f28ee048012256590001a45791c00105c8824001e080003b0c29a0804a037f9c001e0940deb000010807c08101ff00172880f608008290027cc810a076568003a08001f7011de48024080863f000ad4801471c944003c18302c0016b9145000aa041b7c0154080131900ecf4821e09c57e5000008814a080181302864c8282080076d001fc0801e08001b11e5fcc80042934b4002408005b30425dc8038a8d5a4026e0fb208000c01e5d000120800f0b31eedc802a030f1800a4082d98b0002b0803c11c908001881cc08001c08002f9008f7080360800371009c84801e04cf38001e0800e5d001e24800e0800db720b990801808047e1031a80801c0800e750c09188030034a28007808012df00a8a8852208008514cc614801a,
  0x807a11013e6c8002080025175d5b0806c08015290016d8801c099c000012093355500000c803204c8580010080387d029ad8806c08006df082380804eb96964002a080107b00fbd08020080012503a0f0802e1cc80c001e08049e1005c58806e1e5dd400281acc64000248246800c0080af330042288004080000b080002571b201003608005d18aed54802a080078d00c9c0819408289cd00006881260817df100028c810e1a45b00538055440003c1545180042710c04004a0793300004080013d09b7d880660801e2f04593c80060801a351635f0804a06175c00047e1194001a08001370ec800802808215cb00015080120806ff5002214801e08000b5080011901af1100080800e5d002bc0803c708208002a0808baf0003f4808e08b2c9700001880960803fbf0067bc829014a58c005a080370107eb0880040800713106b308006080001f2e1ea4804a08b7faf0000b0800a0810ff70032f4803205388800dc,
  0xb72721000004802a159208000403e460002408023e30019c8800203503c002e3720480020041bb80084099709b000010808e07437c007e08030bf0009d8804408030df008530804808002a13fb60080360814c3900014c806a08391130003c0801408001e701b4b8801c08084cd00a1a0802c08003b30dc1a8800c0b8d50023e0b3f640002a10bd0000a083a84900021c80181ff1f400c808000d308003130a4cbd03dc081039f005184804801bd2c001a1d2720011208050450032c480e0080161501327481120ea1080032154574005208009eb3e8950804e0aa61c008a08010fd005460812202c204010c08000e5080014b02a99d001e0800373a5cd38801a3fe2b4002415115c005a08024b501db288028080003b080fe8800e0d31d40102087fad100008881d40800067084f80804022500001e8080003d080009d047c910318080018d00d600801c09f0723000018801e08034d3005ed4803c,
  0xed83800060aeacc00b86548dc00302476ec002c08c100100001c806c20711c00a208004ff00387880be081dfc3001aac82ae0807b0100113081022018b40016080006b10b120805a2945640014056c0c006608000bf02c338802a0800e6b00633483d208008590f9a00805808001cf01bd50800c0805e07000b2880500683c8004c49f8000024cedbb8001208024d70006e4801208010f1001950801e080035b0088a4800e08008bd4b64d8801c3bce20004208025930970d4801e08005f3080085d0038a1008636511c001e086a080010080004908000611d7199000c080003d08001010875a10002609524001215984800348a1e30004210d6f40036142320001e01ac1c051e0800d01005098802e08004e17b420c808408093c7001cd480020801afb0122c080465191440044030cdc0144080078b50da6c835208004250e85008054080d9f1000f188020080cd63006ec8804e,
  0x8955ff000054800e08a61cf0000e08066080208900a87c801008023dd028adc8032821d1002f80d0020022a0c854fd000004800606af40003a0994a4002009725c0066175f4003782d113000b201ac64006e0800949036c5081009ccdb000183c1e60002c0800a7f0023688046047c64000c4ba8e4000e29d9b8000c3cc5300004080040f0dcf98804401b820002808011d100b3708048080009d08000bf13bfc1000e0c0fc40034087a140020243cdc00522ce0c8003c080e663001f20802cc172d80048be84a8042401c890009038d4b001e01048500272033c5c00580801bc501d73c802a0800c070f886880080805fe7002618806082b4b8005e08001910106ec801403697c007805dfa4001e0802507080a38803c0803e29001eb0802203c51c007e0322b0001808004437a0be08014,
  0x809c65001e3c801408008c30023b480160802a6d00bad8801e081fd2100018c806c081c4fb0000b48002080972b007b1080ca08001c1080020b008cf500aa08397af000068817208003fd190b24802c0840f450003948004080279d0acdac801e080006d072af8801e08000bf07548c801208640b500007880480804c55020568800808001670167d8820a400dcc00600805a110013dc80049bcdfc0024100000bbc6034801e080821f000288800c080002908007370b33d10048816720002409a94c500001880d20d5114007a0803a5b0010408036080061f06dc9c80c60616780346080061100245480a40afa2c0060077ac4001608ee0c9000018802a0806073006f6c803609d1a5b0000188038b91688007e080039701b2ec800a0686280108080316706fbe88312080737f002f94800c05a2dc0002080438b008308812632a56c0054080eaf5000284800a08001df1236908012081ad170004ec8012080002b08000ef21a1e9001e05127c005008011270c39ac8028,
  0x8158e100019880080800d2b07bc2880645253f0000e0800c310298b48036a1da78003c080076103edd0800402536800bc08030d70007d0804602286c011c02195c003a049e4800320483ac004208009230023b080400800071080075702013141a665b64c05260d21c8019208000b3048dd4801e701b9800260806e1500aacc802a05c938003a08015d7005cdc8026025fa800341126b000320fcbb4001e3209f000485930e00018034330000638849c006008bc32f000014800a1095f00018080007108000ef0899a1001808346cd000210802a08001f3198804802a0800d130075d8809e025c240120087234700005c811a06876803f623eacc008a394438008408002930731b0804608018ad040ee480c60800f9534d9588026080f0f10047a4804608000fb08001150f1fe10018080a5a3008c10807806a1400080080091d0034c0815a084b22f00006c8048,
  0x3871c002e080003d1b0bb8805606d48c029a080769f000c08825808000c508001390d8339000c104b30016808b1eab00002080a6080230b0012cc800e0ad8ba3000008800a0ae4bc006c080167500e8bc813e081b9c5000270807402af98006c08043f1001210800c0ba8f800b2080038f72f33c803c1238ac001e2d04e00096041cdc0026080e7530011a8808a02527c000a0269400032b4662c0010a2bf1c0036080006708001bb02b8f1000c6ef8980066080030511d6e48026082fa550000a08004080241702a678848cb0d300000e4a227c001c080067900f03c805c334534000c0804a03003ddc804c3aa91c00261559380160080266900a0c8830e08584fb0000ec8066080703300a210806a0820bf1000e4c80c0080568300219c80260a6c7000180800595004a808036080732b0002fc8018d08c4400160800959002178807e08001910bb56c8012080eb39001b488108,
  0x800869036798805c08004bd66026080a0043260000e0ef50c002408008530306ec800a08018b9008a488012080ec1b00024c801e0800241086c588020080138b2bd2e8809408001a302ad2080de087738d00012c8008c55ebc000401c6a4000659298000240821b5d001548805008238800060d85a4001602cfa000300801a2308f700804e4a3cf4000c0802b6f0b8ca4802a1cc8d8001a0a1c44002803aa1c0090080269b00069c807a2529e0002e0807c67002bd48360452d3c04b624df380120423138007808038dd0147188048191ec8002a0ce66400445508ac003608213a3000470800a080009d08000b31a750500380245a400120805723019298800c0811081000230801803b8a0002408006bb003688801e08022bd024d4c803608007c300f970801e080576d0007ac804608008dd1c741880a40802eb703e3608010080011502cdc0801a0911163000014800c,
  0x8004bd09adec813c9e11ec00205a28dc00700984fc00020870dbf00016080240801fd3009b7880ac080008902d4808006038a240060081d1310002c4802c02bc24002e08035c3010200801408003a9153e6880600801e6d004948801c46ae200006c6b814015e081485b0001d885c208016130058a48126129d9800aa067544012c95d4e40042208958007e080062b00334c809a0802b690005e88054c9d140001a074efc001608005932936a080080808cdd000310800401c5a8001e080d82300147c801a09c5a800160800c918b7bbc803608424000680800c61007090800c080315d02a508805a01c73c01ce6b2eb800de123764005408004c101e9dc800c081d8e50002e4801c0860839000084802a08000e3012480800c080098f3d2eb880481377180072091ed8700002481b23bd3d000f657f1cc036608100f1005a58808408d83e5000050801c,
  0x1e27000442b1f3800042ff82000240802683000d98805c1ac5a0001608006d305781c8006842e9800e40319e0007402349803de08a59c002e192c60013a080010f545ec4806a0609780020086a8c1000148801618c9fc0044080280d001a848030080160f00413c80b40800fb300cbfc80220464e800500845c1900005882680801ca300aa28801208004a323d51c8024065154007e08001c13c4b00802a08003d1080064100915d002a2f66b80134080df550021b0802808009e30022e080140816a0b000b48802a080ceed0013dc8094080026900e4e48012080af99000258804802560801a0080094d00597881a408042d3009f4080460406a4002008048ef0014148070080630d008d9c801a1524200054080017f00b2d882100801505012e0880e8083927700022880140234e0005201fd7c0006080114500177080260800e350258ac808208001b70a8ba0807e080018501d0948134,
  0x307e6c004810235400fe08a85030000d0807e2b71f400220d599000440ddd98005a0672ac002855746c00c82d043c0016080094f799b48802c0801529006c1081aaa05f4c007804fe4400040441fc00060804561000eb880ae08019cf000b6482180803aa90003ec80ba09053800041eb9d00018080a1fb000180809c09563df0000188008044f78008808001eb00f048823c5812900034082874d0000d880e605b384004e1000029416ae08034080084100b4d8805a058cbc002408003f5aabb8480e0a4b5ac00ac0dce54002408011473c7cec800e0800e7d003e008342564b6c0208080009708006110208bd000e0800d690361d080480805261003140800a08010e7004df480060800d4f04ede08008c53bf0007855ca2000fc07c858002850aac8002a0802303016f14806c08012472a231c8138080042d037554815208229130000c88034,
  0x8afebb0000a080127bdebc004c0830af90002c48012080068304668080080266b00036081cbe3001174803a05493000b4080011b080024100cb8902ee08028d90073bc815c02f88c000e080a5e9000598807e2dd5d4002806d524000207af18000a0895c5f0000fc80c0a3d91c000608010390b6e6880326a642c0018080d5490004e4802208010c106e13080020804bb3001324801808396df00004c80421eeee800a20852e3d000214808a08a02003be086299b00018c822a0802c9300239080be110214001205a4b00026a352cc0022029e20001a080f38b00398c801608000c11728c080181fd550005608010f30161fc8198085c7c01ba290f40008602b7e400180806c2b011524801098eb540026086dee500003880dc086570100006082e2055adc011c10000650acd6c804c080075708a714806e08023270145f0801e0800c6d0136b48012098810000a,
  0x80011b08003770325c90012080079f001e84800608040eb004428800814bd4800300389c8003c08066950003208070080033d5b38c0801e05672400120d21e0003610000ad11eadc80120800c0b358e90801e3150b4012e0800095080044902e869007e2e1e7c02281b78a40006711860006a28fbe4003037f89c023c080013d012a6c81a801cfa4000208035dd00dde0810c0a1d78002a08052c7002e2c803e08fa08003a057684000c08017270010d480bc0805c6f00579480040800e1d5ff5448054109ee4007e31b91801866f678c015e0807a0f008300800a01a79c00ce080397d0007d08012031604005401d35c00520acfe00008261d100042080a9b10004e4801001fc8c0024080775d004a4c805a601cb000361141ec002608016cf0368c8814208007e1bf9f4c80a84a3934033e0a203800600800c770078888084,
  0x15b9e4009a05fca001d408036e30007f8814a071afc05a0080614b01e5dc804a0800a810fbc90800683ab440058ba2ab4003208011ef001c9080220800fa10523d4803829074c001e080d2650004408018080210d000a1080420490c40042161cf8000608253d50001cc801c081244b003a8c808c0808a77001d148048080258d0b6594805464b74c00300d25d4001216d2300004080009d11914880600803a2700cbe8803208000e55092f48022853f8000320850d9100007c80d008016f900d4348038080df3700029c803408006830298748050a75274009698f0a800126f178400160800161b4a1b880260801997203d8c803608004cd080068500431100a8080204d002a808016080013d08001bb07e54d002a061e00004a063e6c00c00800e2700265c81660db5a001be725e1c007219114002d00801d2300506080a008003cb01b1e08074083101b00008882bc08043a50004808024,
  0x7354401f803af94000a867768004a01c83400101727dc002408013f300ccb480e6080143b00e590814a03186400120801763002b1880280d9338001e0804531000c24800c08009c70240fc806204fc10002a03ed1c002e08000bf121740802608009e3007c648010080052f33f09c80180800dd5050db4802c03e71c003c0800e1d09d75c802e08021c700100880a286379c0002072b90000a2f2c44000608012fd0790b08084080067f3c29b8802008002dd02580880ee0801cb5010194822808013ed001df4822272559800ae08000b5080d6c80440802b270118dc83d6080085d0134b88020063008003c0800d4f0533b0802e08002a50800853005c1d00f016a634003212e530000c36f158000a03e28c003808013bb0070c4804c0a3621f00000c801a080348b01bb488028080064d023d48805c193880001c08001eb0336a8804a0800133056f24801e08004270492688072,
  0xe5df40006080071f00a00880600801e8f0264a88030080013308001f3088cf9005c0800071028d2080360815c130014a4806001f9dc001e08048cd00cb98803a0d29b4000c26693400360800017080015d8b1ac10006080f56b0006cc807a0bbfc0000c1056b80006080109d046c6c80d002d48c01081673f4021c74ec5c03780871b4b00012c804a080f3af0062b0802e08285350004748008054694000601c23800720f05cc00f45e6254009c08000c5080015b0e070d01b008002950f657c8002caa8d0002a080599f00029c8012819ad8002a0800737029524804e080006508001151e848900240803c1105ab20809a474234001a0800d2d001c8880ae0802ba9006b8c80120804bf70293d8800a080143300102c807894104c004808026690f303c80021443e0001e080582700c434801c08103e1000264804e08992b30000f080141265d8008a0801aab00adcc808e08102370028c8815e09e395b0000148450,
  0x1e458000a10000175dadac801a0800833908ba080be19b9fc003c2533140002073258000c0800815bbb83080a2087a8bb00002c801e1412f0004e690de4007e099fc800ea084d4dd00005c806a4cd37002a81736c000240835bdb000368803c080028d0b1380801c040fc80024080008b0e5800807208005ad0374dc80140b85a4017e0801d890cb6b880a40814d53000110807208007d30074ec80480825d930005fc809608488c90001d0812a080004f0800083906ef5009e24428000120803119081cc480f63c9cb0003a205f14006208332170000c880340801df91a307080a208009e3020c648006026e8000b408002a108003f101dbc9000c733e00002a080745d00507c809c080008b08002dd0404ad004a185660001008019a900a8c085e44d702800242a94100004080100f1af088802a08002e707bc3c801e0803145005028802012be58002808000ad080023b0c1f090006080489b00bcc4803c,
  0x96bdb4000c08016eb04bec4805404eabc000e08001e700f2c8808808014e703c768806e0811f05001204805e03a2c00054080082302d6a8800c0800119080018503f90100060800043080013934379500260ea0080106080042d014dfc804e0824dc3000c0080f208019a31b21dc814e08003ad0f1f80833e220ba4004008005cb00abb48192080033503c5a0801208017410021b48014146c9c006008d606d00001c80c40800d69001f2c803c06dbb400080801fff00085480240533840018cb5e74007208005cf0045988028082111900091880327a37ac001008004ff02b6d480a2726690004a515bcc008208000470398b883f6023a24000cc143dc000209e254b00001080120800e5d008674806608000e501b040805272ae9c004ad9d588025008000610800133063b29027008009fd1e8c8880180803457035e688042080543700159c8086080526d00042880482f6c78000c08011812c9ba0802e08018e51844f4800e,
  0x83590f000464802e0812e870016988014084fe8f0003b080be0802b7b005ff480080808717012bbc80d2081522d000c2081d8045cf0005a081cbc5000204854c08000d308001df11d83501560885a8f0000d88020042988000a569b4400722f8080002c210058000608553f30000348016bed9d000443e214800700ce298000c080063d0798f080b00eb2b0000601e4640004080116f002cf4802c0802f110022dc806008c83ff00001c80180800c5b00631480702527bc03f80801d3502adb482a0139b7c00e8040e9c004408002d7976304804c08004691188cc802a0801093004920807a56f51c0024734fe40052080dbeb002580805a741684002c0802eb7004fac80220800161013d10800204d92c009a09da2800440826939000890803411770800120b30ac000608e699f000018807a01ce94001c08051b900252c806008031a900273c801ecd7cd00036,
  0x7a5b5c00ee0436380006080006508000892609350012080138b00de18802a080031d24423c805002dbfc0042080051b0a8bb0806c06e6f800480274e8001e08000e5080033702a97d007012a26c03e60817d890000a080fa1b8ab402a6081792d000360805a08200ef0005c4806e01e29000100800e753d2a50803c0801a87007638803008095b700136880024c0b8c00068a923800400800a670025688006080009708000e302f5bd0086080008b0427908018080ae4f004480807203b30c008e02028000ba0880edb00003c800e029830000a0800557c5b59c809c0800095274c8c804e08008cb0991f8803208166af00038c800c08052130068248534081794b001eec82c4080eacb0018c4808e0801ba7000a80803c08545ad0000d8803808046c9022b38802a6a91cc001c0818625000b1c800c0800ef92e37f4809852e7e4000a2bfad00014084a6f300023880160294cc001408032b7000e0c80540860155000194803c,
  0x1d99c001e33a610003a0818efb00198c804e08030cb0070e0800e03f9f40048080028788c2bc820e08011f5037578842808025270107f880241f5b80006c0806c6700a138803408057230003c0809090c120001e026b5c0078042b7c0032081d9650013f08042100001108000132d3c1500a00f2ae400da05d488007e0932f7300001c80226520f8001427a630001608000df023dfc80960800c4101ed98803636582c001e080017f42dcb08054d09fc800cc0848a9d000390803808000a308000e57e5001007e097e04009408006d9007e2480440800595066a94800c0bb8ec003a39514800980b1fe802ce08997c01d6204c70023e03773401200301a40020080005304de4c800608003c7003ea8800c0802db5026170800a01986c002a08cbfa10000188024156a8000680722f0008265b50c003c8adf4400500800e2704d8348150,
  0x800a81054f1880060858fd300030c802008478d900004c801608050a100570080422d6144003e06e800007e08130c100428c81ae0806faf000b58802c080236b004570807608006df7b2eec802632b6480016080062b0a044c800c02c19c0024080165502c97c800c0b769c01ca0800e8f0252208054d3994800061e2ad40016080006574e5008030080064902a5a0805a0800463177bac801a0800dff5f19f8803c0800653039a4082b208026b3000aac82d66684b0005208008cb09e22c80200802861076d9c801c1ffe6c004e1325b800c608009590095f4803c080b087000ef480500807b9b000efc81923e01700018082eb6b000580801808006170ac81080346ac27800a80811da10023e8802c0834aab0001c0803a0800335004f7480360d22a0009008000e908001cf010741004808000430667b080b401c638003208005cb002ecc80044375bc00909b91fc008685be5000a6333aa4011c,
  0x800fe9069dbc801e080006b08006b9042eb90002080e85100017c8018088df5300007c80a608000ad080040902adc9002a17ff7c000c576ccc003608009f5329580804a0801a35007444802a0800ed10367488004080812f002e50805428c8d8000602cd8400cc080401b000684805c8495140240aa439401ce080269b07b3d083ac08030a90036188048080db730007c880b4174f60001eae1be400240b0f04000e2f4580001008003fb007620803001bc00002a0800a7f0824c4806608003b927cc60804e02be6c005a5154f0000808286030008808064080b0800b60806fcd0005b4800c08008bf003e14800cb869cc005819a0f4012e08001910582108004085c8450002b8800e084dd71000044803008023a709f77c8018082bbc7000af4805a325108003008a3513000068801608007c30c488480441afd7c01ea1164c000b608051710004fc8096a2d598034e10ccb4018a,
  0x8a3bcd0000a8807e08009711e1a048002084d1830001288052081a30f00078c800e48b768000440f350003e0800fa3335e848012547070004608009c706ceac800c1c8f0c003c0811f2d00015c808a08001fd078ea080de080036d1bf65480920804d3301e500819c0800b57001cc8803c03957004d0027ad000ee4585d400ba080015d015ba080140800925001be880480e0948000427c5a00032080085f3af3c480ae34ebe0004645fd140024082a6af0001ec800e1bd4f0000a10c83c003c0801d8900930c809c08006bb0931ec802c5e35140006c506c8001808008c33b52e8804808ac151000028802a0800985057df480280872bc50000e480440800611006f0481da081141f00045882da20ea94020615b16800660bd724004e0800107080065b010c0102221c9c5400040a4dca300000c808c082ab6f0003448094081c98700012c802669ce380004080003508001e72c00a10006,
  0x80823f000394804e22dcf00006081a07b001e7c8070074d24002a0818553000f30801404abd8001c08006f7098490800cc94d58003808018eb08e808804604fb6c004a080653f002ab884ce086075500018480e2094462b00001880840814be70001e0800201aac4001c0800ceb0016bc800201fc60000620c92400a6080103d1bed18800606212400302146ec0074d7f42c0078080224f00dc9c805a080098fc09f508088080003b1024808002080403f0009d480880801549044ae480140225f4004008091d900579c807e080004f4e47e8802a080654d011f1c80a408071630001fc80ba093ff800340ef13000020800233080025f00bc6d059a095398000a063da40048080670300102c804e0a71180078080d099001008805ca8ff7000160813e370000e48066080017f10e79880a408001cf1155b0800a080119b00b1cc80fc0816a41000744800e0893e99000088801e038014000a,
  0x807f6100639080720808413001e9c802a083958001a021bec000a01d3d0001e0801b6b02504480c808421cd00058c801e08029e30ae5d8804e080ef270001dc815004fe7c002808006d342558c806e080027700ef00803c08013ff007f88804c0c9450012e0d618402e2896cf001f8080586d002ea081bc019e98002801e22800180806b89003d088006080034700d91480660b15d00002298684001cd5788400020393b00082080151f1d9d3c80060c65400054561948005a080433300096c8026036f3800f006c9f8000a4284fc003c1000071ad1114802c08001337b294480120802063001010802408040870003b8813001fe48004e08005d103348c84e6080001d08001a50a12e1000803457002820b35f40024101ddc00f40817a1f00090c80d8080263b0895bc801e080da7d0008708014c8327800220800305006ef480683b12240024,
  0x800397012e488024080496d00061080781af6c000b4080006d0b81988024c653b0001e0983a40024ae6adc001c08002ab08002f501860d003c0801d95010ddc801e4046a00092034714007e0809d9f006680803a1b4e540024080008b11c6c480920e0060046e8f0a8c01aa08006fb07ed108028080003b0fb5e08020080017f00f7a0803008000d3b2868081180801e2500087082103cbbb0007e08058ff000e04801a08000fb038e00800408011ab0079c880141d2b10001c071448000208023dd00118c80220d99b0002a0eaccc001486e0ac001c21f57c0014081222f0002b4800a01d8e0005a0819345001794803206b40800840800053d663c080228f01fc0572080219700501880108f7978003c080118d00828080560801fb5070ef480ae080018508004550092d90018090fd4d000038808201a49c003606a78800f80b5dd801b0080100f03b548804c,
  0x80f8ef00220880120800161080040700e5ed0032080001f1eba408022080095f0021b48008b5ee2c001c698ebc002a06bca0003008001cf018d8080120c354c001408029d500103c809608002330d4588800c062cf0019e0a183c02020802635083d30806e3b9e640246669478005808001510800161014ce9002a12f174000e153658001e080025908ddf480b810d3f4007e080092f2890808006be17fc0084080d0cd000114817c080163302458c8070067224009283383000280813b1d0005a0802c080191b1e4568802259bddc000c0800e6b001a04804a954298001c0800da31363e0806e557a4c004808635c0004080003508000b30a6795000208058d5000398807801b69800a00803bc3006e2883c008000d30800281076bd900b40800065377850812c028398033608028f70cb40c8006080135716a4c08014024f58002a2b1e0c000492ab34001e08001611ff9808044,
  0x80098f16f0588004084e8c5000090801408007450d697880040800a390039c0800610c4ac0030080096b08592c80080805b87006e8c8054082a25900016480fa3fc3a8000e083621500005c8028062ff40032040e28002a01c8f400ee50158807e0086c9c50001c880685bab1800281cf308000244aa0c00180801163047e7c803a0801ca505a660802a03374400500800a310187b480063345a00016083e5d300048c802608000c50800295037529002a05b81c001c069924002a05f268002408008293c2b80807408a77cd0000588042080152b315ed4803cb875f4002a080088302ac5880782c996800060896011000044801001d964003c0800493051ec480621ea1b000660515e4001021000c000223060000240804903018f28805a1b904400f03a1f14013096312c004e08017e902e6f8804a0811953001b0480d8081b3fb0001cc844e,
  0x80038b76df788154080025907c200805c0800b47037e38801c60cf30004201d4e4003c0a983c027e01cd38001c0800047080019905d2a1000e08007f7046dcc805808029d7000d2c80080801c3301ed0c80940c609c01a00570ac02ca178c1800fc0802e8505d61080340518b8002608012b30b359c8040303c54003886a844002808003590187a48066c6f090001e08a0e9d00009c80a2088fadd000030805408000e5072fa8808c080035500d150803613c0dc003008077ad00193c800a0c7dd000ae0803517001c2c806208048e5000c1080a60816ef50007ec80a407a09c001c08080d7001194804a08818b10001108058082f4fd00090082d8083aa8700055081ba0c7c44002608b5abf000050804e9308d4000a432720000e0575b400120800281a15ea08028081c6df001950809608001f70070bc82d808046b1009fdc80b808163db0000fc809208a122d000020805e0801f0d001ee48116,
  0x8033070053ac83780fbd6c0416085aab70001788012161a1c000c10240c00101927ec000c068fdc000810fa54000c0851b1b0001fc80122393a800480802861022eb8803402b41000300800481894570805615538c0022a7a360008c08046df00e248804c08002b34bf63080aa0d1c0c00220374b800c60865b750001a4812c080004f19689c815e08000c7080016f08874900d604641c014608000351784008012aed03c009c028ad4011e08006c5275088805408412cd0000c0800e0b7402d000004809008071c90007ac802e7a9628000c08007c9748a1080260c9e2c0034046f1400080804945002dbc80d8084f93700019481184ff1ac00ea080502901d868806008001eb2bc278802c08000490e6a80808206c5940014080ac57006e748138080c27d0051a480ea0807741000ef081867db744001c0800955029fac800c08030ef0364ec80620b17f00024,
  0x1cb9e4008c02f1bc03d208003cb00ad20815c08006070576088028080139d01045880065943e4004e08015052b77f0803e080763300082c804608043eb0297a8801a080006b1b56d480040807f4b005b44810805e01400480801181257a9c80d208da68004a251b6c004e08001df0307b880064d79dc00166f05400030080013950052080cc19c60800380800b11059d38800a080289f00342c82de08b895500008880060876a870000f48022080692f000af88026d6559c016237f83801bc080025f05f210830c0a9cfdb00000880700800ae50433c8800e080159b004c94804008001af4293b4800c03834c003c17030400b43eb2b40032080055d005b40806408014bd06e8988014080177b004330804608480f100003c80144252ac00400809d5b0004d480388b8a1c004ebe1330000601cce4002208016c300f54080d8080014b082d1080aa02870c009408007bb02172c80a8,
  0x77d37800300802921001488804208007b508d6548050080025908002e7007335004e0225980024080663100314080240c78b800360800cb900179c80ea110c08021c08001bb0a8e00816013b6c0002c0807f3100a01880be080b50f007d4c80240800151080023302163d000e08005db042938800c08003f5ac891080640db1c80234032040009e12e27c0082085cd1d00018080a8080026b0b71b082120801df9001c0c808e080051b8418f080020802225000d1c8022080028716b2e8805609faac001808033cb0028ac80700825b4000eaa64d0006a0800049080005309926500800831a8100046c801601aa90002a18576c0012080009d37da4880aa08106af001f04810201cf0000462b3e0c00060800f430634f880080803e23000c98802a080f1930000f4807c082d3910004d480d20800aab00e5c880a408759d90000208058080405d000e108002025bec01ea08a4c8007e9df62c00c20800acf0027c880be,
  0x800ffb14f868801e2703840008080fee9000d24804e12287005b6081ba25001d7c80d872375c0038082c7b90002ec8054019b44001e066520007008000ad08002ef03b101003603657c00560800035089be8801c080187f0153f0808c3f23a8000c0800c11037280801e0800409003a8480480bdaf400660e2f4800060811ff9000d3480a20809953005be8801603ba8400420800da300b388803008005ad064b48803804b9f800460800eb75d614481280eb51400b824ca74022a08553730000388018080327b00095880169ce0ac003808000bf022984800a08004bd053e08809e08007cd143c9c800c08007bb95351c803a0801e71006ab08006080067901e4148026c3b8b800960c76b4f0000048166233e800276080016f30c12c802008030a30007fc806407c28400da0803e630004d880ae377734017808009fd02e73482303bd454005808002ab1537ec8006c5ceb00024,
  0x80089f002028809e03eb6c0034080374902706c801a0801b830014f0800414428800120455ac001208000c508001f30e04c100da0810ca90027148106037c800002045904004e1ca2a00072026614001042bf1c001808024df07cd3480300ded7400240800b990054e4800e0800347007318804601b65401680800b8900a8e48204885174002c085759b000034800c31ada4002442b59400641ec15c0018219894007e14a708003e74247404bc1a7e8400820808ce30002a0801a0be064001e01a1d0001c08000c708001a30ec899004208044590236dc803802470c000a08931eb0000f08032080024b0f8cb480d2a52b4800b2082c5e100018c8006081ab9d0001c880260822fb7000344803c5a42d400640800c7724863480300800557026cdc8048080033b00d554801e08004a300a800806c08067270061f881c208037f30003fc800c07bf9c002a,
  0x1b7d4004a09161c50000108096081889f0000a4800a0800d130012308026d97b3c001c239cdc0002104848000a734ed400a8385c8c005c08061c701778c8034080010d080015d0cd4dd0026095c169000028806c0809f230002c080180804813009b308136d3f38c01ac27ec1400220800c11001a588018538548008c08099470016c080525a8d5400a8b7d8b400ae08c2b0000208000830cee7c805e2235f0007e13a90402180b1b0c002a08552610001f0802e01dcdc001e0b49a8000208010f10436fc8028080026b03c3fc801e080060d033e288192080016702c52c8042081b2950016e08060080037100912080381838500094080399b00196880140804b1f0096e0806011a0e0004e27c5fc00060804dcf008a88806a0a240fb00000c807208011390183c080981000049499a308072a764c4057c0fdeec003c64555c00365a80f00034,
  0x80013308001851cbc7d000a080f3670008e880cc59229000620830d9700013c80340800119080035b03d32d001e08000a31d51e8822e0a500c002a080013908001f70c4ae90074080235900ca30801c080094f1c6c388032623b64008208008ef0254d0800641dcfc024e082b7770000e8826808007570026e8803c046c8000120cc8ac003211fea800fc08000f109fb008030080af99003da0806a01b21c001808866b10000e4803231d10800160813aed00030c800c05732400aa246aa0008a6b69e40046292200002c0d0cd8001208b99400fc1fe3bc016c528f6c004802c39400140807ced007274807208014d500ecd881180ccaf8000608003fb01f6bc8048d76bec00203d53bc001c44ab340030084098500021c803208002390070d081026be00c039a08005114cc36880a808000ad01bd98800e0800eb900197c80340805bf1007adc808601c3e802da,
  0x804d6b001a2880180efd4800c604b924013a080406d00099880be4884fc00f801b31c00baa7583802040800f5b0088008022081825f000264801809507c0014030fa40034086b8b10000848086670ff00040080355101ecf0802a08000e308002a50c52bd003227dbf800040803ba70538b0804802d9600030080018d08002950309c100061ab37400e428827c00ce0828c87000610802401ea580022080077300c99c803201b0e0001608030b9066ef4804e08000fb022668806e104e340492036a2800b40801c45002c90800a0a48d0500000c80240dbdec00547cac4c0018080830b0001ec80420836f2b0004f8802c057fe000c60800469010504800c1ace4c0058080121d1c61dc81e2a062f801eaa5e004002a0f2460004a08acd8f0000c4800608002ab006d4080040802c17007ba88020080016101e6b88004084c32500003080181a79c00002,
  0x1e005c00641a5adc0036080170900d170805c08478cf000488807608000c507224c81eec5edf0002a0800599039f2c800608003290e5790800a080392f0017ac80180802b6904c74c80aa06639800e2080027783ed34810e080a8c1000438802008000e301fa9880101f3a5800540801837006330803008079d9009510800e08016f900e7dc80c608018b91ed0b8831884a768012c081c267000220812c05ff180046023f9400120800d7900be68801a08043070007c480362b3c58007e1fa45c0028161acc00140800e591fd0b4805e08045e300c40880a808e9680206080026b02b67c80a2080082739c7188030741fc800101bbbf8000e030724007c023afc000608006792b37288078084d38005a1a793c00240805dd70212ac802c1aa28c0028080051500e004806017b884004a0843a5f0000e0801008006d90a1340800808006d301493080160eda5c0036,
  0x80f863000990801409e61d300000880600801c8d0183688036080025f014ef480041bf39c007e07fe48002a08001b708004250146f5000c080549d00231c802a7f9b78010a0d959403a639c91800e607f2340004080007f08000830739d5002a2aec7000bc084d4f500029880a008b33ff0000188068080008b080011b034109013c08048f7001fb0807819284000987d32f000ca67d244009808006850bea24800403a7f40032082df590005e08010080098fbd24c080440804751000338800608073f3000b3c800c028ce400169c66d8016e16e804002a046668011a09975c001a0386f0000c08000c508000df041439010e03d5a400e40801655249cdc83ac08002e7015dd4809808002ab251264801805abbc007e0803b450064a08028080004f0c38708020080004307d930803a0800e09002b5c802a080067f8ce6988026069a64004608001e7080044502b111003e06302c007822de3400c0,
  0x50fe3800a4594aa0001c199278008c0956c130000108196092751d00000c81ee0806ffd015a48802e08002952ed094801eb8e510000608009f700267c801408bae4003a0800af10126788084080582b000cc0808008003053cd1c08064d3480800020801709000b5c80240826891000e2480400a3107f00000c801208000a308000c102e9f90122203644035a16ee5001620ebb5c00300800cfb001ce4800a08016f900b628806c080003d118500801208082850008f480322becb8020a0802861051a7c81da2d463000040800755009f4880a2080359900a08c803c080f8ff0004ec803c08057d30259a4805c25dd14008e060a200030024b40002408159e30001f8801a08038a7001574806a08042e3005370802a0801f6701224c81926cb328001e106d7c004e0688e0001a0801093049c248112ae298801b8080ed65000a58800608016a90012f4800c080028702141c8096025558001c,
  0x80004908000d316d3c1005223a18c008409b36400bc167d7c01560b8f30014a0802e2d000e6c806a08001b706925880181fa778003808116170023c88016080240b0beecc80566580d001121147140006080080f002a60801a02708c02d03f65bc010c04edbc000620a318000e56005c004e2b4210001e08000ad0325648166533538007408005bf191e4080429ebed4003408063c1005b74809e0569c800348643f0039608000590891fc804808001df080061100870d006015d62c003e05a8480082800d5400e48fd36c00a20800d4f1810c8801408082cf001b8080462f3a3c002608018df00aa68802e0899767000084800808046cf0008bc80240bc684002e04813801d008dd3cb000068800603948400240800af381a09c8070041ae4006e3994b8003a09359fd00003c80084c71bc013808251050001548226,
  0x80067f02840880ae04792401a801ed7402180804de1006514802e08009a3008f1080060892e1f00003c8020080bf5d00172c80b24923c0000c7bd368004e2b7e74000212d0a8001208033fd01133c807c9263ac008c0800925002b1c806401d3640036080032b223320801e0381fc0068080328d009fd480ac080107332961c80300802cff000714806208007bb10245880ea19b42400880801ebb00666c80122191b0000ea58f5400c40800823001d64828202c178004408d893d00002081449adfc800c4087450000208763930000dc8016035e20002008918970000e08082080024b006ad4806e0802ddf004580804e77d2a4017e7ca8c8034849aaa8004205efec002a25cf8000020bb3a7d000004803c080089b116744801208001c90800713008ae10006085231b00009480220bcdf000240210d80038a8db98002e0800e9b0285b4815e,
  0x936c5100001880367cb23401ce08010c9009fc080a408006b962d69880061f3154000a05b368004208001fd3ee2fc800e08013490032d8803cca204000120873640016080010f08001c10699310006441eac0066031848000203cc4c018a08004fd01b90080ec08027730012f8851c7800b0012037ac300040037fb000ae080565f00141c803608009252de9b8808408019b1002460805408115cf004338807835d6d8000208000e9011e7c802208020b10d878080060805aa30065f4803e4207a80052080051b01f70480120eabd00030080017b058a70802c084bf3b0002788022031cec001e18d03800383927e800060800dc7055bf48064b537f4006808002cf04db64801803d1a4001004cbb4010a08157a5002a80801c080008b08001f30af9f9016a080233309e94480ee080004f04cb488212a98934002e080009708000a70692890006080083305dad480680800829007f54814a,
  0x80060d08cde88070080d655001728835408010bb0026d080368f255403fc0801feb0345cc80684b62a4001e2122a0002a080b6b30066dc80180269740042026d38001008043a500034880d4991030003a838ca400140804297035c1480a202eaf00016085d83500015c808a0800fb5007ef080480802fed006a208038082d0c5000050803c152ae800280800191013128801241ea9400386ee60c001808001fd09d34c802e07a9280050073fa800c4036f600020353920022e60656c00180800e9b0aff84804e5b36d8006a08003ad012114801e084601f000108801a09112ad00001c802e082756300061880a408000bf080025106ccd1003cd4c2e800a8080d393000448801e03d3b4000c07858403ba0807a5900074081ba729b4c00200924fcd00004480642dabe4001201a220003c05c7d8000e0b80b40004080e455000204801e,
  0x144a9000b4525b78004647d0e400320fd2b8001608045c7000e348096080076d005b8080240867180020649f5800a801d76800341bdbc000f0053fa000740843c4900029880281c7508003c081a8ff00021080429ba3e4039e08000b3417490803a080139300bfac8038da7c5c001808002830ae6ec805a036fb80016041514001e080185501af40806e29183c046008094690077c4800e0800595262df8801e0803ee7008ec480940800db700e97c8020080036d004ce480228638e000200204e00022080151f00c6e480722290f8001e1aef740014289f6c002a0807f19000a00800408001c90838c8803c080061f0cca80803008383a7000720805c019798000609b42fd0000148022220a28005403fa50001a080c73900859481ea080052f748e18809c0cb7f000260800425030334800a0913e49000030802c0800ae520a6588030,
  0xf77c4007a080079d0036b884d402b0d001000763500054080030132a048804260636c001253d6000042080ef95001b84801e08001a505e5c0801a080186700b1ac803c0dd14c001e028e98000a4c1b74003206106000302c2780006a0803dc1008bbc806e0800dc701b1d0817808000c703d92080326ec32c003c095354002e080037300a1b8806c0802593020bb0806e080708d006c1480cc08572b700003481cc0800c4101bb648042080d70b000540801a23ab84006a08001c12186588066085aca10000cc808007bf5c01800800af30595b480e21f4f28014008041b7056e78803a208f2c01a4084bdf300006c816a365ee8004e080899b00709c804c20469c001408002a50432ac80060351b0005e0800b7b00375c80246efd0c00302a117c001e08395ed000150802076d4500064266cb802de08377b90001248024080062b089594802a,
  0x8023ef0098e480280800281bcd50480620800ceb0060088028090f18000cc32c10005008012cd324d30800c08043bd0121e880704d93b8002408004c702c0108048080016108001c901ae810002080b81300020c8036080092f09b3b080060800da306ff1c815a0801a69000870800e40442c00180804c6701fa3c8064080031d530064801a485078009008105250001e88036096601500001c83be080158300ff0080a4082d7750007b8818c0800b110348a080ae08305dd00004c80ae08001a304d948808408002bd00d5208004235f980018028f6800a2080543b0046148008050204004c0808b910019a4802408000a701e6cc8048080aac9001d34803c0805f330022d4805a080032b0921488042748404000e14da7800c4081a2db000090801a5c5dcc00720d4e580132080179b00e414801e03fe68005e043974000c080013d5bf89c80ae01e498005a0207e401b2137a50001e08005e7007de48034,
  0x9f7758004208024af01215c80ba0801fa515a6b0800e08017e9135014802a080245f02f4e080180fbf30004008022870036f080320802a9700052c80360800d8d161ea0802e9e2e3c001e082506300022880240809d9700018080260800d0303472c80160800b290b8b1883920800be100d6cc82ac5b675403f06ccfdc0012024a88002211d8f400020277c00004442638000205e22c00ac08018b9016dac8012080152500b478808408034a5031e30800646b69c001e166308001a025d0c000408015910176dc801e080397d003e108024139f380012080016f06954c8002508580004608099e500042c801827be2c0048022ca4003608189bf00130880560800089021944801604e0f000240800557004488803808026c9008878804c08025970010e080300ea54000c20801837000d0480a60268b0072c19c7e8000608003d7174594804a081127f0001288006,
  0x801f4b003680801eb8ef140004080079d01dd9c8024053f940054080276d001ac481b80313dc001e804be0085c080c4550019388042110fac000636310800247761900036080082919f6448006080025707e0188036080044f0fe994806e08004cd7b47f0801c048e2800500800a1300239880420800641044dec802a0808eeb0019a080123d729c000408971ff0000fc80260804b49007d78801e0a7bfc001e35b8d0003a1bc264000208005db005fc88034080019932a390809c08537430002b8800c080033d25878080b403dc980084c4f47000620800d1308c884812c082bd3f00010480cc1ccd9c02040815d7300292c81a820db3400084950a4002a08000f10284e0802e1b36540048038454005a1f3e0002ea080138b020fcc8108036a3c008e080010f014700804e08052db003954801e08004a90049088032080d7ad00325c80460801c8d0020e88078,
  0x8395cf0003b4806603a0200026036c8c0018030b6c001208017f30f9b0080b46ff7e800281000059080006b061b49003e080062304457c80d808286d30003a482d008b6c7d00002c80160800097032eb0805a080037304ffec803c08053ff002cc48012b3ac0000240802f83006378820408001c1067a7080080806193005920800604861c005e02dfd8002c024f8000100808e1f0040e0805408005c9080062f0063a9002608644e900024480160ad4c000ba083121f00006c814a080010f7093c8822208358f100009c806e080c0b50014a8807eac01fc00042314bc001a11c7e0001808014a11f1770807e080296900071c808a08107ab003220807e0b3cb402627378e000f882cab0003c0a04763000008804247e1b4002a08173d50000a080824433c4001208152c9000228806809bb49b0000088024090906f0000208034082aa2d000078800e080014b02cc5c800408014590050f4801408a4b9f00005c8096,
  0x8a856401d20802acd00d1e8804208011a70124a480240801e8f00210c801e056b80003007e1e000240800ce300bf28800608001a508002cf017ebd006e08002f5014050801231321c00960736a00010049680001a0b71c40028080015b080030100cd1500360800371004950802c08003cb0096b88064080b21f000c90804a0800aab015fc480940800551002c4c80f206c55000f61ee794006609490b30000288066080085974ecb481060a614001ca0802e370005548186052720003a0800335006c84800c01de8c004808001616e66ac804e080c317008418803008028db00124882c408007bbd50600801a38f85400100807243004ac4800808002332115ac80340f812400080295dc00220800869003d2080d208182c900215480020500f800240800427005a508040135030010808001b153dba081100431c003a6087afe30000548026080073708792880e208e2edd00006c802408008331fc3148018,
  0x43e17c0042677348002a0330bc02b2080065b473cb082aa1b564c0006765930005008002b300a87080360bad64004c0961a400fc08151970008648024080007108002e7120a750002080029508004810156590018080082901b24880960803ea10003f480060800101300520802225afc4008a0800dbd008988802a0801d8700b91c804208000a773a730806608036e3001b9c80a80a5b7c002608c3623000058806abb3c740062080395b0011b08132080768b003644821c094bc9100003482e0084027d0004bc809e08018d90018e882460c1c0c5000004817a0800b2d022918804c08172790000c080201d998000120649dc00603fd7e4002808073c900656480060800e27021fc0800c0802a97061e4880242ce620000c0480a8001e080135d004efc800e081cd93001330802e096a8c002a080003d08000493680410002080497302215c802808009fd0ffc3c80960d6a40007408064f10169b881e008003730041788336,
  0x80013900d92c802044c1d400040803e41012c2480b0080228500241c80240804625000d0c84c8b9cd44001020169c002c024c74001c0804645003474814c08d09ff000044803c663afc02160801fd3000710800c080043f1ad308805206f804007a0800925a74c808040d97a000006080079d00867c80240960b4001e080007f13f6508014083a4c500020880461eb16c006631ef900104080134f00104880a0a0bdf8004208007450e55b4805a08b6117000030801e08054b30031d48014080035b21251c806a035e38004e080494500897c803c08013191ca064803e03831801900482e802ba0af80400be0800ce535f1a880300ec3880062080549d00164c800c080106931bf14800a080af2b001ba8808c0304d0001c3d1958008cb2c2e000160803a4b003c3c806c0800cb91b31d480360800d010134108014d3cfa8002a08002ef0a00e480420800d8508f6b08072,
  0x47f184002013f27c001c080118d03b81480c00816c63001a048008039d34001008008db0dc9bc806008000350d80cc8012080102b00b5508048a3ec6000180800bb90061508008ad2120003c026b48010613af64012c080a3550001d4822e08004cd00a3688080081a82b000c5880b4082218f0008c08030080d9a9004d208174080d49500011881c042a878004208000832164bc8018b5ba2c00545e61c40092080002f0ae9c8807834d9c8000604034c004001bdbc003868dd7c00880c2de4012e08017e9000c2080be08047dd000bdc806e2adcd8015a08063ef020e14829604bc080028080020b146b08802008186a30003288016082258b00006c80120801669063048838a08017b900489c800218097000040800355c8a918803808059ed00539880300800fe92cf578804008003cb01ae08801e08050b70003b4806012be8c003806088c011e080002b093210802a,
  0x800d3d004e988058080232f0cc6d8801a06382c00122ab7800006048c8c002a0800511017b60803401c8d80044080219505eab0801c08007c9016de880061f6bcc001e08000e54e7ad0803c0553680038080009503da688058867a9803180800f4d0623b885a2084f66100036480c4080113904f58480203e9734002205ffe8001458135000280800e7d1420e08030080436900da40800c071178003008009f500379880380850bfd00008880480802e030004d88012388b7c00541a44dc000c0801915047e84803c081dcb900074c80282d2c3400387b7ec400640800c3100837c802c0805b79005b9c81000df674005489bdac00da03f1d00186080c18d002fd482560859027000258802c0801d41003e20817a080ee0f00047c819808001df01fa2c814e3b17e0006e0878af700014c80c40800251009b648068484a84007c0a64ac002a08002570238208012,
  0x8035bd039174801a0800043080031315d1f100580800233c6108080360800fef022cec800c0807fcf006bc48122184aa8001c02dd8001140801b05034248803227631400dc0a93d40038bb9654000a080061147698880120803c1f01bccc80600806a3d00144c805c0806ca1001874827a04cdb800b00811ec9000d4883189c2798003a08000fb08004490241bd00f2199f4000a8085c317000050809a081070f001df4801808010b100123c8018d9bfcc001e09cd2000560204c400540803bd101e37c80285c5b6c001e080051b14ebc08074081669f001ac880ba0397f4002e0503e8000208fbd2500004c8024080018d0e43ec804617b3b0003cc46818005c14cf8003162754fc03a4da617c00e402a92c020808045a30005648080a6f15c0040080015b1a5d34801e0801a03000e5880740a0010006608c94490000648012c6ec20000a081ba0f00066c8002,
  0xbf1504000e080089f393e208006080518f001d5480220819fbb000810801e08002c50051fc801a0814fe70005e08072091809f00003480ae79562002e00800373012960806e30439c000c08011c300a6cc805802e7c4007a028438000a10003f102e284801408008bd29efdc804e021590000404da48006e3d423c0016b96ee000740800d210013d880f418eaf0001a08069c029439a88c000a100006b0259e0801e080039700da348002119060003a080001718ecdc80360801b7f0180c0802404f30800e03fb908009c08000d304d8008066080026b140bac83fc1d51a401860901da9000010800c08044830013a8806a08000b3028f148048d928c400240800b030c0eac8014145e14002201da0000300801a170014a0803008006470060c080061f9764004e2c8a880006080016700ddc480420ef3b8007e054eac0044080017b040a148010,
  0x800761005b20800c0805455003678803001c66800a808006a3023d48802a0822acf00006c81f208002ab0e196080f00800871ab6e408002080006d05acdc80060810c33001430801803ee0000280804a7d02757080980803a1500f5808090029620000a0a218c001a08029110e2e988018080ff070000e880482a1408000c080015b00ebc080581df7900036330a5c002c02d69405ac0800a9f01183c804e5725780024080a0ab005990802e16326c0032163c300016080052f00f114807a729350001e02b05400040fabe4001a09d83f700000880600800139073618804e05a16c00ac080317300083480300aa78bb00000c800e2cfa98004c08004ff0083d080aa1935040006080020b0278b080041e4188000212b9d4002a080006d08000a7267851004e0b55a400587373040138080028d021f0c801202f970004808342890003c080ea0350c40438,
  0x807879002254800c08000bf026d7c80540817861000bbc803c0e091400120801039061e20801c0804aef034c388072081520300114c801a08da4e5000050800c0802653017cf8806a08002f92ad2b48054080a30900bafc802408000b59d9ca4803202c9f0000618fdb4002808100330017c480e0638a0403d80817e43000ff4807608011ab374bc8828a08001df0080fc800a0800a930020d080120800a490c56c48078249894004808003d11c032c800e062770004c98aeb8003629f7e4002437bb1c00f20804451000800802e062cc4005c080721701237c803c4958cc00c60806f80016568ca400200362bc00100265140020081244b00053c80660801ea1002ed0801008001fd082a108096080116f196e8480846700d4005408367c0006080019108003a1027ee90020c79298000601dcec006a08016d9170b08807e080042706d68c804a0e00c801e6080009705803483d6,
  0x93d61400c008028c1003e048050080083f005fbc802e01ffe0001408016af001d388028080804b0154c88122080b3ed00724c820856dccc0170028b4c01180801a51004f5c800e0adac010000088076080689f008e44802a94d9b80116572614008485af2c01200b113401c6080e053003d98802c2f5f900022c16f5c0012080025709eef8802a0d4d9c0048080073737b864806208000bf021c80804208013bb0211ac802a08061550005c880300800bcf610778800c08002c5080033b0063b1000a08036ad01e30c803e7485e0001e47788c0088c3878401920801a2100357083e00811ef30005908088080039700dc208006033e1c02ac0801d990cd9a4801e0816cbb0000c080567f34fc009c0800dab57e2ac8066133bd00042664ef4002e080bcf3005df08050080fc97000dd08046080f8350003b4802c15b5fc000a29d6a8002a2f054400022709400042,
  0x85b89b00029480080211f4001887ee3c00340800ec30381548018080085900402c8150080269b00096c807812b52c0008080f7d30001348096085dbf300004080ac0804b6d003528813e07d8a403d408022f703826c801c080051700f3848012251898000e2883ec003c08023d502855c801008013d9314d0c80243bc8bc00569d06c0003408048970005b880660f4f5c009c080112d1f917c806808f8840054080d7a100115c801805eab4000c1e20ec005a1176e0004221fc8c003c0d4d8c0072604d8001e408042d30057d88200094d1802dc0801343003e0080f60a3b7c007ecedea80082080476f000ef48036033b88005408000c501b900801201ded40032099b380028085e2eb000168802c1c3e1000286f4f80007208037490055ec80f0080850d000e1c800c0801c130673a48012081d7fd0004808032083313100056c8040,
  0x81006100027080020801cf90081ec80780800059468944802a0810d9b0003b8802e091a94000e101f50001c08001c1046de88014775510001e1ae12c002a0323600030080027705d200806c1e2ee80042080206901959480ba08037a301aef080f40892ff300001881b608008cb005e1480560a5f13500001081380801db703afc08094080074f02a048812608081890009cc817c2ba0240024080094f22037c809622ffa0001e19228c00180ec92400280fbb8c0030081b6a1001194800c020ba400260821c4700032080120804b0b0080b48018724e34007e054fd00016b47bfc009608004eb13ea98802a081aaad0002ac850653c368012c081692b000200819e0ecd1400060da79800046cb850002608023b10d3a2c80220858eef0000608024035c28001802a4f8003208032e900066480a008084af00dc44800802d81401180800b8934152c8030,
  0x1b5b2c00ec2062ac002258275000600800565c97650800c080e33b000348807272b034004a6ae020008208001f301d5d481143e22fc004a08024fb0b1c208072669d0c05ee106ee0003408002d70cae7880264d1f340076081458d002040800e0a5aac00640800a310555e48026080157d000f50802a0800b15044ca4802805af6c00120808d7100e718801808032ad0143b880cc08136c7001800807408001df080025900bc39004601c4dc0006080025f29bf808036081304b0000fc801e08225490003d8810406d190014a081869500023c800614a2300016080148d014784800801bb0c0066441c98005855fed8004e01d63401b02dcc24020a16d8f8007a08019cf00635c8358080079f00954c815c1e449400200627dc00b20842d6d000108805408003cb021b40808c941978001005c68800200ff028000a0800d0f03af5c8012,
  0x39394014801f8b4001408a37e900004c801e20fe2800a80800593003598809a08124bd000e1c80ae9e99e800320801777025d2c8046103818000679ad0c001a080030500674880c60802bcd0016ac801808163150018f483e40805135021d3c8144335d5c01f00800e2f009d14801a0800907022ca8801208005bf19ec1c800a0800b93020220804e3b7d74000c0240b40044087ab7300008c8070080003505a024801e08001a5094158801208000a35177dc80d239d140021208000f108005f301354d0018080252700262c8018080033d05e7fc806a7c8df8006e08006fb10883c8028083c7b100005480180801e8905c42480240da61c042202980000a208001d301b60480420800ed50100b880660ae32c000a0cd5a8002605d764005a0f13880016056f34000808093f700067c801c080010f04ba5c800c0800293080044500b5a5004e067f5000240804963000ee88012089bea5000024803c,
  0x80006d1d7c8481a608005db06404880d0624be8003c0800da3034cb0800e08094e100a6c4802204a61000027544140012080245f08ab08801808011f501cc4880100800293024768848808002f90299f880362615e4002e0801e13037f208014080028d075158802e0800469a130f480e0cc837400cc083d7d50000f4808a0803215002e908034055818002408000c70800737012301000e0db7ac004e407108003c13777000640839c9b000078801204c584007e440928017008009ef0066988048080475d000908801c0800f1707f5c0806c0816eaf0007f8801e0865d950001a4803e08023c5003a90810e08bee910000a480a0620cac012808003c7023f2c8460035244002408002bd0052ec803c0801567002c1c80120248a000bc080834d0008488004132660007431cd380018053e48003a14a2f4002a0803565000600801817bb90000c0a7aa8004e0801c5507e5c480b0,
  0x99bb8900000c801e080012500d1a08116080bf390007b4802a0804091016a20808a08911fb00010c80ba039b18002209e94c000210ee500030038ed0002a029ad4007808001670118c4827a0800be902002881e249f4e4003c08000fb13e50c805e07b3c00012080017b080059500decd000212b168005e16f944002a080341b0633a8808c088f6d1000050814a4addb400d0a90c8c010a0800679002578800a080107b0010bc80429dcfb000080802605001700805e080406100453c800c0803e2302453480060803bad0104a080480801387024ed0800c554fe802cc082d2001740241480192081497b00167c80721cd5d000643f0b2800061361ac004a08136fd003008807036d5a800780802d710028c8800e08077d50035cc803a08023f90526c88042131904020003db44016001bedc000608006bb05e338800e01c664006a04c5d8011a,
  0x8070ed001298808452a780004208048f7005bac841a04a19802fe0988a4001a0801795064708801c344be00056091365f000034802e080332b0083b88018080013700eb688024080388f003de080200800101064660800a78101400081130b4002a08001cd088988800a08057d102300480380800d1305982480462cbbd8005404ac100050883630001c08056e7011328801212ee8c036c0803b210053f48006081ad59000a5080f22f73f40012080438b001388807c08023ef02901081460199c401ba080081510c290816e1863b400500cd923d000004802408000df0c5af480540809c49009aac800c08244d5000f648022080fc9b0019388068080037101695880400801db701aa7880028efc84003606dd180084080016708002ab01630100640801feb037ed8801e080122b253e2482e4080557900382c801c84c1d4000208001d33d7818803679b6bc006438f184003c0804d4101c2248078,
  0x1a79540026286ca8001c16dcd000620f901c002e0802fab002eb080140717f800240800337008a20802a03a00400780800c3112e264801632d090008a08005d50ea4ec803c048744022e03cca80032080191b00277481020811600036a350bc003c0802327003bd4800609541930000108028366de0003808005db002890818408000e9080051b0101e9024c57cc900002085d3dd0000d482bc810c3c001ad7a4a00006080335f009b7480be27ff78000e0800649139a3c80340600cc003e080088350a2d880240433900070080018d0b30108014087f28005e036c24001a085b2cd00002880122fff14007e57bbb800060806e29005f14802a0800a971125588016d4a0fc005a08004cdd4aca8804408151750002b0804218f134009c0c6868b000004807e0801f0f01529881ce01a59c0028080031d2a4d1c804802028c001a,
  0xdd114000408012bf3a81d48006080051729f6b88012082dbfb00078c8042080055d020f10803e0209a400343e54c4004e2caab000180bb2c0002c087548001608097f7000294808a0801b4101378880d40c6200015c0801a110018588126080468100dd14803453b7dc03b03425e40162083388100011081686f8ea00046080260500627c80a80802b33000d5c802c08055d901157c801c01e35400480800aa951b19c8012080003b08008bd047281008405587800062365a400360800287029700801a0800cf102a36480120800d87003578800c085c0ef000050803a08048e5000f9c805c0823efd00035c803a26faf0000c080006708000710263b9000c163d40004e0801159080304814a08003fd031290803c8365f8017608121d900011c80a8084488d00009480300811c0f000d0c870c0442bc0008191534003408130eb00138c800608002f90050a0800c05023800064746e40024,
  0x8002a10119c08076022eb4007a067ba000f002758000e208ec18900003c803c0800e951b70ec80f2189ce0004c2187d8002a080b46b0099fc80a2581610000c1bc22800900802cb3005ef8800e047a640096080f50b004a308028137b20002a095b16500000c80121ccba8001a0800f4f00677c800408017b300ba9c802408010c1015b34800608007c9003cd88080080f7cf000548809604afbc01920800a8500a01881b608042dd013f7c825e6819a0000608009e300b17c80040802fdd00993c8066399900006c47b938000c4d2dd00030167eb0001408004190085b8804c0800655078f908078082436b000c0080140221d80004080159b0399f080680800293745f0083cc080730d00f78880400800c911a1d688036381b64007a0802c23008338806a26028c003e080836f005b5880a0080ebed0004f88020290de8006a080b3a50007bc80487659cc00d4,
  0x2427000c0080201d00ce1081ce08000d301302c813a080110b48cac0840c080003b07b3d880a808120a90001988014080015dd4f450804e293b64001818c35c00280871d61000054806205b3f00006c655b4001608005779c9708803008043f9001cf8801401c0f0003c08019b1000e08800408041e7021330806008194e3000ab0801ac9ce8c01b403ef1c000c0a6a0eb00000c81c425395401960aea3800da610e64001e027aa8002840c6c8002c6f60100012081f8c700035c8004080da5f00062480740833ab70002bc83600e4f4401b60809a57005710800a0806845000a44801e080002b08001f70b63410014031b5800160800d2101164c8012094de8005c97cfd000100805f7b0008708048080268104a52080eca8eae802a04bc238002209398e900000c8018080102100a9a480b408008cb1eb30480240803b9b001c1480061a218800020800cfb0f007c802a,
  0x20f120003a080f6cb00020480ec08059b301e13c8088082734f0004ec805a0800043080009703a891401808133910035a0806c02c8380008080025f30f27880123d244c0018779a4c000a083ab7d000390801e0800cbb001314801e166c9800200802225006ad8801808041350137d881bc0858dff0000d0809c15879804ec08001a523a260817408010690020088186081577b0008d480c6080187f000d6080280801dc504eb70800208000a7080050b043bad003a0800da3004788801e1930ec002a0801727006798804a03805c000a0811645001560801e0800d1f009084801806db2400480865b4300021c80120b46c0002a205a94005c0388dc0076080033d00df98800c080121f01f8f0801a05caec0034080017501d4fc80480800b8d008acc802a4260f0001822a2800048080016fbb6e30820c0804505006c28803a116b14000632b968001e2239ec003e080061f935120800426fbf80024,
  0x4b0a00046080041909f5c4805c0801e89009694808a080009d080098f016af900300805eaf00cab880100a2a6800420802c2f0afdac803c04b03c003e837910004875758000c40ae3a8002c0800a39015ee080280800071080010f069b710030080006b15cd50814a56219400aa01e9c8004208028bd000c64835e08006072e3998832c08002a10175108042bea9cc004208007d31582d8804004402801040800745007ca0801e01cccc000a361e300006a9d40c0044269e840048133264009a08036ad0682088002080235100f51480d008002ef544d4c803608000b333bbc88006095fa7b00000c801408018d100e0bc803640d9a8000adb05dc0024080d17d002664801808053db01892480389e2414005e0801d390421b0801a03bb94005a7051a80130080070990220880da080009508001a30226b5031e08000e5058948813608098f9000174815818c52400100801475007974803e,
  0x8001f3020e1480120ea3a8003008b878d000018803c080be2700024080ba05ceec0068081e1f10002ec8024084c7ff00005c804c0803419001914801e080006105b0e0802008000c70800175160ba100480358700028080044f971c4080cc0800b2300532882ee08035330081cc804a77c228002e04ba7402e402f3fc0006080172301aff8801c01d8500026088f540082080006d080007f0465010008080004905af70802a08096a7000c1c8046080d4e700285080900cebb0005003919000900800329253fd080d2217b4c000c3adaf400220827e510007b080062a2ed400da06b59000040822b4f001098809e27bc6c0096080109d018b008046080065b01a964818e0340d8002818bc2805220805b0f00d73480620804a57032000808a0833f650006dc802e08000ad080061f01ccb10080080394d004d90806408002ef030588800208007cd044bf480040800641094a64801836569400da08001010139e8803c,
  0x3a1f80064080cdd300015080568acb6c008a133eb00064353e08006e08082fd00086c8052100c68001a08009ad00565480ac0800287059cdc80300803be303a674817a0dc0f800b6080015d010b1c800a08592c900007883ec1ada9000b4193a3800061c8cd4000403669c00120801aab095730803c0801693010c688134081002b00023081aea38234003e053cf800120800239049e448282102490000a8ae2a4001a1091480004080b50f0004e08038019db00018930c8000120804fa5001dec80b20999d8001e08018fd00e6048060081de21000f54812cd8855c0018059064001e026f28005c080d43300398080486903d00064080049d28e138806c32997002640809f730040088032080ed41000914807e5445c800ba08005094988fc804e1c1d2802880800bf514340882ac08000e3035210800a080013700f2f48030,
  0x633ad400621c5200005e080094300b55c819440d9ec00060914f0000408004c10031f8804808007275335688008155218008208000e50130bc8056084368008208034ff00d9d4804e057408003c13fc200012561c9c0044080c30700023c809a1a334000f20814699000c8c8040c84b1c003808244210006ac80a8096704100001c80760800a6f0370508008080067f49f7e0801e080545300199480100804b1f006b04801e0802fd1026da88012080ffc7005c7c805c23d604002208006fd005cb8816e0800e59015bc480fe062f50021604dfcc0232080094f05778080a808031390006f0804e08073e5000ce4801208010f30048f0801e0803335009f84803e0801d990427e882160d601c00f60806d73000e60801c080648d009c4880062291ac001a0800ad90da368803c080044f1597d08070080006508002cf0d5db1001208000b508001b701755d000c080fda9001ac480209899bc007c094460700000c8032,
  0x4d3dcc0002289ba0001cbe5be8002401fda0005008004451760008040080008b0685808138062250003006e2500078a54d4000ae0800047080022d0736ed001e08005c900349880800800e1d001b588046080002f08002d714efed003e08009550036e080665e87e4004e2dbe8801fe08000d3023344807e08003ad00ddc0819212f3f405645f521c00340800e75007a04802408006f107140c8006d1e7e8000608003ad0043bc800c080006d080085f031675001236c9f00018182b20001408003350087b8807897260800100800029076ea880321b8fb40058082ad33000054803829438c000a796ef00042082c683000654802a4b7938003e10ad8c001c081f59b0000cc809c20694c0018080a5770078e480200805f3301b05c80c4d2d05c0030080088300540c8018af84ec002a2c51d00054080481d0132d880020800cb5276334809a083dbef00045080c6,
  0x809bdd0008c4807402197c040c02540400180801529009bf4800e080006508000e3030609002e080145901026c802c0805e7300031c80100801e89058f2c806c0e475c00566f2960000c080031d31b988806409e70001b803a570012a7525a401ec20dce4003c0cdd34000c08001bb0e9de4805613bec8000608209b700011c80a80800883028fcc804808fe3c00a6080047f008d90802c5235b800220805c87014ed480420800b150b0eb080ba08000530662c4803608024df053a3080300460b000087e5680001e080028d00d7b48084085e25f00002c802a080247d0ec1b880365108e40090080109d00874c8006bf6750012c04692803720801faf00277480160800be925fae880200803d9d004528807e080467b0056a480643df5cc003e0834a15000148806408004a323a06083080d0f10001008005511b3d5080720800fb50464f4802007619c0018019acc007c,
  0xc097c001e1083d0001c3114a8001807cf9800300872451000078804e0800fef009fcc800e080363b073f708192084395b0000a4803a019c9800300804a450262c880724a7594001a0805639024d6080229622bc03d80801b4f062de4801408009d900e62484140805a3b011074801c08005db00c33c80b608461c5000268800a0800f7f091efc800808007093db9a4800a080585d006900800e06a6dc00060828a110000c8802a080103d001e048006384188004c2479e00006085c98d00003c803008158b10000cc800208001f708003a901bad1001865ffc0003005f720001c08003710047b8802a466ca400f608000fb0800355032149001a0800aed0091c480280800a6f00162c80540800f43003fcc825a1f7188004e0809a4f0001c4809c080085914941c804e037388000c0800199013c00806aa1000400140fe3e400220887a9d0000c0809c080434f002508800c0800a6300a4d0808a0899f3b00003c806c,
  0x8359d7000074802a038480006008001b700b2c082200805855000d80803208044a5005e048010080dbf700099c80660eba10002678c1fc00401344fc0086080061f00ba28801002f118004408018d702171081500602b000840765e8000a08003a1007a94808a08021e50a7820802c08936800c4082ca6d00060082c008120e9001e808028d1b35001a6080030101e55480ba0bb670012a0801a35000c248098080004308003fd0d7f1500460806c35004560809005cc40001a0800a1301c214803c0e601400525957d0005c019d1800100800101080025f0390a9005a0800829003d2c8026080134900b4e8801e081c7b10009a480a602c0d0003608965ef00002480d8080038f038c04808c482e7c001e08251dd0004a0823a08007e1080094f001c7d052c07530c010a4ab9c00006080319900e5c4801605ac180080080ef930001b880760837d950004d48006080950900075080860802f7d0007b4800c,
  0x805ca700203480aa87223000be08000c70e6a6c80d43c369405224c6b08028208016db000b2c80780800f4302eaa4802a05810000760802a25008214801e33628800260807ea700c7cc801608001a307c1a080de0795b40044080015b08001bb016ef50028081fb3d000a14800c089cad500002480480801073008ba4800e08118e5000128806008001eb02ed9880582ca0a8003e08348ef0000ac801c0880293000024802a2a2cd000185e64a0001836fed0002408f0439000048804a0890cf50000ec8006080143b08e478801004ba68004e0804963006f24801203ff48004405b2a0000414cb080092087d0090000448072080464501d090827608001250abe24822e0801e8900af7881d811b128002a08004075a090c800e0800d3d1a9918804080254800ba080a35100015c8036361188006c08fbb0008a40899c003e08016ed007b2080161f55dc00480811b810017948008,
  0x800bcf002a9880a803ace8008806895800ea08005d544fc4c801e0801fe101b5e880260c646c002a1610c8002a096d39900001c80c60800dab1bcd88802a081586900014c801e0800d812016f8806a08009d900209480c8080f85900010483ac080441700a80c8026080015108002ab0999e1000a0802ab90041348018522414000611b050000c1b78a80012375e04004a08007eb00bd4080841c83f8000a080127d06af44805a080614b01e7b080860807b7100065c82ca29ee50015c080038f00692881800800955002a888004a48f50000609debd900000c800608a2457000078805419c050005a080e9e700075c800e025780004002fa00001208005270418d4801e08000b5093c60804e0818c97001a34801a08968410000d0804c08003d100a2a8803c04ac40000e043b140004c8affc00420803091000a38801a200594001678fb880014340070000a080b5e70017f4803c,
  0xf3fb40036250a88019a17cbb400fa0800139080025f0146d1001a04aa64004e146200000a16b63c002a080467b00be08801a081cf5d00060481a20644a0002a0803dcf0033cc8002d1b1080082086be39000144800816ee8c01cc08a982f0000b4803e080004908006ad03c6a1000a08010af00f7a4800c0ec40c003201cf90007c030108000c062700003008000712e24e0806608000c7078c6c836847b91c003caef17c00be080238f12e37080aa05ac2c005808086d700459c80265acd4000840c2c68000ab08c2c005008000ef2b5ee4801208045770086e0800a080bd4f0018548024131e2c0042d14c0000c008002593b2980841005cc20003408011d700187880120805e750056c4803208015bb0057708010080038b00fcf0801e1d7a8c003e080314b00a2088040080071f6020b8802c3b1d4000420804bb30003448118080030102c6948212,
  0x800dc900ea48803c0805a77002e8080180cc570004270af7c007808038a70217a4801804353c000208002dd256d6880cc084480d0001d08004a7a8b8005a148a64001403ec8400823528780090080b8930001c88134429fa0001610abec00960825ca50000d8800208010a300472480300c3b56f000004805a49139001060930ed300000c83d2032b80027808f3f0002808002cf123840801a3f217c005208011fb0b24b8809e12550c000a080552b000348803c080045d032820801404652800961c0994006c0801dc5001ffc800c026ee4004821c12400102d4dac002c0815ac3001304801c6bc934000e0d090000282875b000140802615021c08800626e5440040051e04009e0800f31009f4081920805ebb00159483960801af3001b50804e0801c7301e49c8040039414003008023a700a68c801e035478002a,
  0x803f3703ef4c800808be85b00002c803441e4dc00620801f39001088801e02c1c40048080413f01b2e48036cab4400048085195b00005080780fc1c000901a8a20005e080083f003f54806e0800be90042888004080013709720081b00d66e0009204fd6c00782594140036081260001e082dca70005cc801206f8c0033c088401f00002880de08222250000f4800608018fd0e8b808040248d0000081d551000e8cbf3a000bc1b05080064080015b1c3fe080300801f9d001380808402c53800800800dd572d988801e7ed58c0160080006d08000f104cf2d000c080041b1c6014801e0805381025b78828202fdfc0008082b37b00046480840800ddb11a8bc802e1102b0005408074e70008b880260804465000a6c81e00b8035f000004809608673930000b080c02cb2b002c208028d500ba5480500800301004c04801c0800d1f001e84800e2055b8002a08006d3062ccc8046,
  0xd92b400482ec14c00300804f85010b3c8056080007116bcb8803a080a9bb0014c4808c083070d0002ec803a0800edb002238806230c8a4006a080035f076b00806e0800e2703218c82b203f1c004601872000272080082705adfc800a425ce800300807ed3000408801e0803761000f6c803eb306f0002282b26400087f34e40094080763d00ede4800c3228e4002008007f700289c801201a498001290c734000a430bc0003c0805da90027d88032527b3c001c08000bf08003c701fbcd00060808d5b001020800608009f5011904802c080114700115c807608012fd000f9080325fefe401901e3fb4001208022db000d988032080b69b0018c480dc5d41ac00a2046ea80354080004f047ee080080805215003c7080241e6368003408000c5b180a080aa0801163006eb4800c326dbc00060802069001738800408000f10517e0802a06ac44006801fd1400c4,
  0x80285d004520815a08141c50000b4805008000d3025634806609ddc0001e4851640012088c2930000a0800a8f48dc00a2067d88038666509c019807d0cc01600800e57138b1c80a89804fc0020807e440006080092ba01590807808016f9001900805804e8d0002a08002a10373d480180800bf5003bdc800644bec0000c0807c31000d08809c085aba100009080600803533000ed0804a080d08100016c80a031b6e4008408002ab00d2b480fe08001fd0096b88004080024109b5b0801416c048000624733c0090080221b13b91c81c8080050900437c800a03b95800740217f0003c08004250084f88172080085d06104480a408005a702702c810267ffb803ac0804b2500ddd0805008009e30025908046080314b0824dc800804d5e4002a0800101012260800a12b8ec0042370218000e10dc3c002e04c890009c815148006008000e90830b88012,
  0x80715d0008308078083080004c6d01e8000608b949100003c807202437800362cf07c00cc08001f3080024100f17500da0800239030ac0803a0d680c02960800d870022608220085da2100006080442b84e8001c08104b30045608002080115900149c80de25a920003c4063d8004608002ab0106a480d2081d7bf0004c8808a0808fd5009714821008000d308001b7017afd0048276774000808081af0022c4801801ccfc0090a33bc4001e0804729005c4880480800493080069d007739001c026a3000020828571000064803408011c500bed4805c080122901995481721ebaa80576088e20d0000cc803c042774001208012b5075a8080b611693c0030080332b01adec803a5f0c40000c08008ad4a3058802c3097d0001201df0c000a08f6fd300001880080692a8003008013ed1474d880847e2f2001120800c8334011c807208011a500130880480d70280098035fd800fc,
  0x80ff5b00082880500801693051ae88024069770001008013c305799080321c29c401f206a328028c8ce650003208016eb0734ec8252050818010ed6725400288f178c001e0363c000120c97a4004e080002b07620080a8081bef30001508006024594003c32b344000634d460003619fa1c00123f045000560800d2b1d534c806603761800ca0885f450001448170080484700170c80346f0ec400020801675000da8804e4b9dfc003a080082704a71880b40486c00108080606b00b19080140824ddf00006880c61248d400be0800089033a80826c02d26800a616428c01102c2e8c008a86226801080d5788009405b1d0002006f430002a08003e5d5b7ac8004080430f00c11480a2080594b0024908014080078b001dd88078080751f002a5880302e09a800ca71451c01c4080094f061fac8006,
  0x809949000d8483dc0804b4900bcdc8066080001d080003553e3c900260800a979eca7c800608010934d8400801e512cfc000a080836f001110805a0800593427cbc8006295b30003c08006ad5f30e8804e080003d08000e9ab32dd004814cd3c003207c808000a08569b100012c815857e85401e408003350929ac8068170f9c00240d907c003408001cd03b93481bc080006d056ea4807e08004e102857880189eca48004a3ff88c005e080685d002268808c0b4a1000e808015f702a00082d0080081523f9a0805008057a90004c0802e080092f3a2d5c8008057c7c0066103768004808b20f10000988028080ebdf0014b880441aefa0003a6fe82c008c08000c505839c81924e9ad0002a08058d501ea54801c0803fbf000b7c80141735f4001209d86800cc08005e742d00082b00c22e00044082d15d00038880465ce41c00420801ce1005dd880060805453000a8c800c01ac040006,
  0x80026509d320835011c8c003d6080094902cdfc807e08000c7182658802a0337bc0008080146b324d948012082634b000470801e07848400220800425008a30800245eddc005e08006830789f08042044f94006808005ab00286c80a2439108001c0802f09009900805a080067902778c806e049130000a08024dd00420c803e080336700f460825208016f725ebfc804e08047b1003d6080240ff8180040080061100e6e8805a22aeec000c34b6e400120819f43000498803c08067c1005610804408003591ba6e8805208002a505ba64803c46ea14001e080341b003a508026039a1c0066080746b00cc588052772adc0006080016102c62880d20801acf0f5c1c80fe0a549510000088030080364d054f28826a07eeb4000a2ddf2000321e94ac006608002330800283009371001025b8d0000c080022308003b30223f900360ac16400a8022974000c0802a8b00810c809209b78000d2,
  0x80be6f003c60802c0b5a119000008802491268000100800eb70c4fe08030080e7fb00030080500800623a60c60807c261b8800e6073f8400064697f0004c0800de50364c8802c0803b3905e8a0805e617a3c00ec0d76e4001e080050b0069708034080060d07ae68800e1daddc009006b4dc002a08012290047188018080260b001868801808c11ad000088805ed929540024c8ef44002a080016f009ba0801808052eb000630809e4bb56c02620677d000c0080036d009c3080ec080794b00cf5882bec2a1e4015c08062530004c4819008004cd00a1048018081393f0008f4801208115a90009f0803c0802ce900b028803e08009a3a3d7bc8040044dfc003808403bd00029c801c0809c5f0005048014080eabb0000f4800c0808293000524805e0800bb70039488020082634d0007a8800a080139d12d2fc8026321c58005e087250f000024802a0801391001de880f80801843056ca8806a2683a40042,
  0x800a6700bf84800a14923800244d60a0000e05acac012c0807901001fdc80161b684000080805c75003b90800663983c005a6e92f0000a080009d8ace34801a080076d41cc38800c0b23f00016080b21f0001d48038174f44004065535c000e080543b032cc88016080022300b3c4803208418f30001b8807c55e0f00096084870f000054852e0801ab9002238817608012d10207bc80c403cb04004402dfec00404c506c006204a8a8001e081258d003dcc8012212ea80018080189b1356f88066080401b000b84813e086fd2b0000708030080e6e3006590800c027a48004c0802a9d000ba080500800a391aed00802e42024c004e0800223417c78805a0800bc32bef548042080d5c700021080060800cb538441480240823f930000b481880384f400a6080031309be20800e080f70900319480d04ef87c04ee0aa0893000008802408159c10007c0800c0682b80004,
  0x7e86000161182fc00320800d0300c8308028080025701170080d20801e4d0dabd4803208001d30255c8800a04fcbc00126a7ac0000c081ed3f000f48802401c4a0003c0800a6134498883d402bdc0016c0800a93566838806c08002d708002e700a231001408002231876a88034081bd79000c0080e6883d740042ba607000220b5e84001a08106af000158800a080042d029094800206aae0005408000a702f338805808028d5023838801a082cab900018480c404494c00ec7f1584012a080026b00696080ba02a12c002c0843a47000074800c039c74003c08866dd00008c80582043b40024ac57a4000e0fadb0000c080059f01a10880e807fa8800d208019a30d1d3c8032326480042c64313800ac089e1ef0000908024083c88000e349bac0042078a8800545f9a4001360f2ed4025808004eb027534805c08006a100fe6c8018,
  0x118b3800700475c8001e02cf1c00f636b640008008001d30365c0801808078530004908016133c5c0006080089b047ce885ea080abd70010348022d404c00050084a3950000e0803608558c00160800175011208800808006a16f14d8802a23b0dc001c080100f04aff480600620040048c6753c002a0bc4d800f001a118000808018eb005ed880221a16e4002c080026b41329c81260800137d3ab10812002413000162ab4b4004208000a708000ad053d01001e9b4cfc001a1063d0001c08001150188b88020175a18000a080023300941480721019a0000e08015c5002c2c80702a927c001808016f708ad14806e0813f61000fb880247d9ad0012028dfb000061073e4002e0800e951aabb880540800577012a80802a08000a7886ddc800e4b10d00424080019100d2d880180804a0f028ff8803608000c717ad748020151d2c0006,
  0x1610a0006045dda0000e156ab4011e06286802c601ee24008a03386802e608015110ac404817a80d4f80048080398b06493880c6081333300098480aa080c641002d68800ac9a7640038da815c001c0801c2d083dcc803c08082f900081c804e025c3800200802f41003ec880420202ac00660851d0d000118805e0805347009f0c802c08011a700f70c800c0808d29000ab4800408026650f089480120800295007ec0806208007555a556481367017f000a40291b8004e16eadc00301382240066080092b178c008088080006114f4f080360801bf700efdc814608462010001e88216087930f0000ac80660801aff14810080d80299f001980682600010803a0000380800d55156ad080a0080217307f35080b4080023b01fab880320801795000e2480160804ad5023ef8801497f1500010051a50002459a4680030561d38001209d1ac003e,
  0x800c9d29fd508028619620001808003c705e7d0819a08007cf07a46482d608002e3ca529080660806f7d0049848052175920015208007d30adee4808242277801e2081e26300064c80c6ae2f1800120800269006c1c801e0802b7b005e28802a080175d003aac806c080025117e8ac80480817d97000104800a188b980012082e42100017480181f469400120802a6b099c0080780807121010ef0800c08007ed475db880a208000b50310448054731f4c0018879fe4001e08009070062a08168080061f03e3d0817cd2f298020401b1300178080037300fde0837a08302bf0000bc80101c22940008d2040c0052a30368000e027094003a0801e95003288801e04812c003254a29800e40c38200046080366d06bc4c800202b69000a80e2cc0005e0807aa50004d4801aad3590001c08000ad017f28801e03765c0032080d27f0017f8803408002ab0530708018,
  0x4ca40004808050fb000bd0802a08059b101ebdc807e08000532c8da080200804e050002e081c84d357002c201cb84001a050cf800821308e4008c091128f00001480cc08013570022e4800401a09400140802e7900781c8066543058001c080095908f790800602c8ec0054a3f314005a08ce5370000488048080005903586880200875b4b000088806c08009ef0777e0806408029a70016088018080abf1001cc8801e028df40096080014b080033d01728101340801039055108821c08c0ecb000020829481cc6803a201dfbc00060818afd0006e880460527f4003608518c5000030804e0803d1b00099c800803787c0010080300d007a34801a080771d00109080be08001df08002d7009b65004e11d1c800066cc894004a01bb18000403dd7000060804efb0027e4801e01da78001408824f300004080241e64b800360800c2f0014d480a65195400012080927d008e148056,
  0x2351c019c514d3401ee9b6a800030027aa00006025a2c002a08002930283c08022030dd4005098860c0162080048110a85883340800b151cf830802408002870123d880081063e80016035b5c001e1ab470001aaead6c003c0806f65000f8c803444ca24001e080044f75ae608042080222b0088ec80060800c07001cb0801a6bfe7c00120819b0b0007888006082fb730000f4811e0d06b000360800455008874801e08145c900040880320ef84c001c066a2c0056081a6b3001880808201deec02780fb48c022602cc40000e08005570be13c807808008f900649483ee080103f000e88808a1445f400540800ce58e07dc806e080074b007cc0802a9279ac0072702568008e12ad0400080800b991407ec8034080067f00740480140815f6700049c8012080715f00f548800408e320000608007d3002244801a06dae00010,
  0x5bed1800100812e690003188014193270004c086b24500007880180267d800ba0651e4002c080060d0142ac814848af2c05a208001250254d8800624728c005e080004f080008b02e5c100360283440032199f9000600802c5700be7080400455d0003e083813d00058c80a03229a400960800ec3026a488008080041b00c9f8800c080033d1c1920803608071d10001fc802e084b985000078802a0ee734007808000fb0646d4807e0806661000498806608006f1080079d0026ad00ea1e3f180152319684001c08004630053348020080110b00a24c80ca080007f08001b7025ae903b605507c0262086090d0000d880080802a9d00194880640969c000840800dab012348804a080169f0e17cc8066080481d0439b8803403ee50003e080015d080019901d31500186501640016080594d0125e88026a95ee4006408002dd008c04808408003f507e9b480144d092c00d23ad9f000045f1c18004a,
  0x31ce5c001e08000c5346738801c08011052030a080fe08003590bd80c8004080029502eee4801806bc04003e06713000a08de010008c0800c6d004e68800a72c204005a5878b002d8080343700ee6080d889cf5000400801c3d01089080064b0e6400140ebb440060080119b00317c802e91fe60000808004bd00fc70802808003590a83c0804876de5000c0336570003c0800a3d1021c8803008002e702afa8800e080166f0050e4812a0904f8005c0800185034ab0804248ff440018082ac190005ec8096178570008208002c5109314801e08076b7000810803c226b48008a0dd184007ac52cd00088080013d00e100808605674400d00800617003864802423ce5c03cc08000834afed4817a0801d390109808186080335f010074804a080006b080049d02b5e1005210bf240008080090709c05c803008005cf069c1c803c082295500053c80488b3b440006,
  0x8591790001e8831850900800067415e400340800557a4b4dc8062136b40008a0802cef00325c80100332dc001a080040708a0e8801c515460000637d87400300aa6940042019770000e025ce400120848e53000410804601ad24004e03cc18002008004d50121d88028a7d8e8001e0311dc001e09e340000c0806ee9000498800608002a101716c8024080023900e94c80180808bd90002c4801ed1b6f80084a594200018432090001e0800e1702bb6c802408009c7af36ec80540803f3b008604801208001990571e0801409f86800de0803d730016cc8046c9a110005abe55ac01800800eed0a2ce4822a1e56a804e00584f8005208004bd03bd9c80301e0fb400120808e5100048080240815dff00199880141242700024081742f000c08809608015c1001b44801c02d5c400020805281000e6080543a88680012,
  0x80017b00f1808110904e20000408006ad068fb8802c082a18b000100800603262400be0b4d3800600804bcb0005888072080179f000b4c804808001b10ae9fc80029083c0001208022e500a85c814a081c5c7001298801e61aecc003c022b64001208003a10a05d08046211be4003808791570000ac800607f9b800d0b919d801326eb17c001408137a10019f4805a080405d005b7880720b7111300000480f016c0fc007c08131290001ec800608015d7073e00805c12432801f6082c6ed00084c8264231f6c004213a5b0000c080069d0266e8806008006110301f8807208049030190a48056029e580016080015b00a3d4802c080553d0003948058080085d00302480740805f09000d7c800608007b50063808028082d137000810805a05388c003808062a5019dd480960abd6000ae080038b0057a4840ec84e080012085f1970000648034080023b01c22480a8080d12f006c8480f2,
  0x8133f7000198801a0805411001634800c42b51c0028080016f01e8ac80786862bc002a53b4280014081d5e50000b0804208021a1024fc4800408014e300957c80660800097080035b030c49004a0c67f4500000480d2080065500f5c0800c132c98003a080808d008f7c801a0805fa100b78080c648c494006c774d54007609047dd000030818c044a1802c0080b17900c128841e01c4ac00140b7ac4001c080c8f900056480080808c1d0004cc800c0801ae319f9c4802a067280003a9c94ec00320862549000208801c08c9d2d00003080062b6adc0026080148d01c268808e080040f0059dc80620800a7b001b38800a12dd340212063a00002a080267b00113c803008006bb005eb4806608011c5008d8080283d2c30000e9c4e2c00600e813c001c0c4a34001e08119ad000f60806c080009508000df02adc900720804ee9017364815c08182e100039c806c08078a100047480ae081e30d000e58815c,
  0x814d1000180800259006660807a14fd04000408110c5001a94802008032a7002684805208000a30451808060080003b354240807e0369cc001e0926c85000018804e08064f901833c801e08039eb071c10803c26830800084f1348001c036db0005a0801bef0d827c81220800d2b11f70883e4253850002ea6c41c004808041bf00255c803208692ff0000e080120801f0f010e148016032c10000808004694e9580800409c6c0d000018801e04254c001a1f6aa8004e041ddc004003c18c00c6080002906d1a0802c08243f7000c28801ec576bc0028345e940012080af09004bd8803c0800035080051b04c92101aa0800aa900546c8194081342d000284808e083626500028880180826245000588801e6d58ac001a03b338004c01b210005a04dc4c034a08002a14c140881180805047001fc8815e0816ba100031480284295340002080c81d000128805408002937c2ca08004,
  0x30c4780124080022300e1f0806c0222d80048080006593f378822408001f333c500801808064150041b0817e08040670019d4806c03e93400f208016eb0f4298808a0970bc300001c802a6a3fd000d20801ee3001084808a257ca8006008016e503030880cc2fce60002808097f7001050804408036590021e8800a033dec00180800ae5002fc480420800aed0d6b00803c080061f0143e880cc08229c90003f080180806c6700edc080e00802ccf000b00816e0ae18403122ede000168080170f05abf0800a023cac003004e20400480818757000ccc8018900c6c00060688b00008080098f00d0a08012080017508005c901cbed005e080055d004500803c08030d7000498803cbef0b0004e9f8e8c000c0807cc00140803c5305393c801008016d304941c8048081f267001074802a08005030a3e908042085fa2500021c80021390d8030c3ae13000a86e2940001808008bd164b708040,
  0x5955c002c081dd5f0013648022539748002408005ab03240080240fc618001a08bd4c1000014801c15f87c001808001c101611c800c10a7b40042024180002001b8c000100800cf1003ba080140bb3e8002e080061100c5f48050d6f0dc00c408035d500e8bc817a080148d0835808032188cd4024a0800599007de881e8ac50680178080013706b958821e0800eed009ca4806403a3a4000c01e1d4003808004c7032e6c80420817d80024bc453000468362740044080ceed00028c801e71db20005e080cc4d000264803208003d101280080280800eb70acdd08074253858002408009771e8080809a8762dc00684cc8dc029a080ad65000ce88004080103f0a1940804e0818f25000a14822844e434005a7c4a60001402b4680024080b41300125080ae08093b5011324800c08016390bf35480e234af58004e0a0665d00000c8032,
  0xb18800048091a01900001080100800641019410806e08005bf1645cc801c08002ef011484804802d99c002a09f11670000188078044dd800481db098004a08000e502026c80de081afe30003988174080009d0542208046083c0670002348080080098f0e8bac800a023280005430aab800260801e71017dbc802e043b9000140203f80036080038b004d54800a08003cb570df880c6080958f003bc4801e080409102f94085e40801feb017d8880900809f7d001bc8801c080526d002760801ed2c5940012080044f588e408018080016f012bd0802059459000360834d5100005c800a2c3af00072021f54001e308d300042362ae400060801c4b04b420802608008695d196c802e4e9df8006808174890000b88010a3d2f8003e0dfad4004008148fd0019ec80ec6accdc00220800dc701ddf0812c080018501723880120802b3d000d748012080020b083c70801e1e4d940018,
  0x80064d05b788800c080009708002a11000e1003c08013573e4798800c08002390527708006244df4012e080a0c90002f88040080128f077568801404b980009a0258fc0020026354002808000170d2ec4801404aac401a84bc93c020c020bb4002a080084101cf4881b60805c7d000c4c81ba080052f0516a880aa08021dd077b3c812447e824008008000831b7d44800a0533b8002a0800257080032901536d002a0e21a0002408008ef001e78809608000c523b11c806c0800851002784807e02e758000e34115c0060080463900148480064b07d0000c3967d8004807b448002e04365c002054e40400a00800a39001e6c8008021ebc005a032078009a021e7c019808011690f00e481a6080368f0187d880cc01bf2003840800cb90d7918819202130400049b75c400440279bc00460817015000d38803812aaa8001805af68003c,
  0x8051970003c0801e94b6b4002008005990050fc801c9a3404003208697870000288108081eaf700008885040813a3f00025080420229e400dc01d10c00360884061000048801808000a3080060d02413900a20803541003774805a08025cd01c2c080065042f40044080445904d85481540800623d37514801808064c101938c801e080285b0010c88014d1f410000617dd0c008e08d1f800140800223009ce08054080cf5f00023880220898569000084802c08004250072a4804c799734001a080047f08008f9003fd100dc1e0fa803501083380492132cdc001c08001911d68d4804408027ef004e6480041645bc0026080100f016300800c29fde8001c0804aed000ff0801e21a50c000c0800c5f00180c8074080a1ad00075480a0083fb8700009c80202c6dac008e08054e901ddd88008080089b01c4f8804008001fd080026b013cf900560a657c005e0298e00008080048b00335080341087380018,
  0x3cd60007808001330a0f90804804c720003c0803e81015ba8801c2475f0001a080999b008384807e082197d00014080cc19f948005828a7d8003808000c1080023304668900b4084addd0000e0807208002c502974480100803857016f14807e085293d00006081160801b410064c4801608002e300aa888092080052f0e653c801c21120c006e02cd10010e06c78400240416b400041ce5f400180983efb00000c801208001b70237308026034d4400460201a8003c08001cd7b3d80861220148c001e081466b00012080a201bf0c00327c0aa8004208000c7166f0c80668e9e98001c0800f53006090801408b1cd9000028801e088a0b300008c804608000072df000801e9f8d3c01581a66b40252096a7000600800209015f50803c0800b89002638800a080689f002afc806842bc1400160824709000348800c5a0ab0006088f35000203fecb00028,
  0x675a08001e083f4310000848024031a040050073a0c00120800c3115047080be09fb38f00000c80d466a18c00ee16aaf000ec09f5d4f0000088178080092b248c8880420868bc001e7d50c8000e40e85c00540c475401360810f510001c8802a024c8400de0805db9007ea8828a3a9ab4000623fc680010080041906ec88806005ed5800321e5d5c0252080d91b0009408006180001753206480ea08003d7065aa08010080098f120fc0800c02e0f8009208012fd022b7480220a3ec000d40be4c8004601a994003c0808edb01067480141dbf1c00580800f5b03e4848038081e2f50006ac80d82b580c013e05b820028008002dd00b760808c09e1b8002e0e17ec000c08055b101674c80122a7e300048080a4210032a08078080159b14a2d0801e307bcc021c0801b47061e5482bec2ac0000660801bd10faa7c804a,
  0x172dc8001e0262c400240316fc000c0801655039b0c801e0802cef0019a0801204369c003408001910175d4800e08002cf2fade8804c3935a0002a08006113f16ec80b0080bb430002ec804c234cfc00240624e400440801723002a14805e0800c2500199881be08150b9000fec80526a7e08007208001f3080023900f6b50006050c58008a099c18100000c8002097ea001f2dc242404b6521f30003c168fe8006a080443f042e6480020909800028020a90003e3d9ccc007e08075f5002d28805e080a69300039c805639af30001c3497b80036080004306cb6480020cf758002e0bddbc0020080075785508c80248e4044003408097b700396c80360e84d000e405bfc800120800065080006d028a65009608007ed061b48803608417a700044480129a9008001408001990327e080100c1b0000680692900210080f56b000230801c,
  0x67e5dc000c2f12dc005a080001f08000531fba81002a599f94000608bb171000060800218892c001e08002330118a080120800259009e8c80420a81791000008803c08028ed03b840800a08036cd00423c8008086a5890001dc802a0809103006698801e0d3b7c001e02de30009607bc74004c022ca4040a080bdef000e6884142c7eb0011a080055d35ab24803ca411cc001608052c900c0788012081da5f0003fc803608004eb016ed8804a05dfec000a08149b7000fc08002080026b08003c7018255009a44548800180800745192b28806008006c5092898801e08001f7014394800808001df22e274802e08302dd0001b0801408f10800181c323800280808fad00523880f227c28c014e64b738000e0800065464014809404a1b4006c0801a8903cb64809c080d27f0008f480300804c8d00072c85f0148aec013608001f7058c68804e0802221007b0c8002a1efb800280801c45000c788050,
  0x8130910020d0808a06854400ae3599a001e20804db30233ec80d608001cf01515082489f53200012080004f06232c801e08009e306fe00804608004cd00909c804808035090016d482040800c9106c66c807e0801c2702f5e08008059cf0007ebcffcc00ae07152800dc08008cb921cc0807e08019990013bc80320cb36000167384440018080245f004a1c80620800aab002d408030793f600058120990002a083879b00012c807a0800259010d688066029d8c004203ee180064031bf002fc0a96fe1000008803c08004e17fdde0804601c8b4000816a9bc00167ed368006201e3dc00fa080e6ad00066084fe08ff90700003c80262b9d98002a4befec003a0b6970000c08012af209748800c57be200050531d000006458aac000a0353a000c20899b710000bc802a080fcb50018e8802201f0440018080432700390c8024,
  0x1839a800120800089080030505ca6d0002056a800034080341b00f4c88042081c8a7000dd4804e083c8b7000108809c08000bf046ec080080c6b5000061264e400160801d71003e58804a50725c0040080326b00330c8014080035902c48c8070080002f08000478ffb75002c0800be1004f3c80407abaf4008c08061ff0275e4809c08001f308002ab027b2d00f00acfcc007c080d3210001d481220832f3b00080880c40800107029610816e08000d36553ec8036a7be7800c60800133026e7481e6080356501c41080920800b570013e4801c08086e9002934800808010f10010cc8102080430f00158081ba0800641010c5c803c7976c4003e081990d00053880280809257001548801a06c0440060080052701bd0c81f8145eac00ae08022e101bf38817a096e53f000014803c08012b91f05048004021b1c0014039ff400820809631004ae88018082da930003188006081751300009c80620820a89000248801c080800f00717080145a70a800dc,
  0x8001d300bb28803c080504702ccb0801602fa6c00120800095080026b02bf81007e0276540080080385306b4ac803a083785b0000f0814c09a5e800fc080136700428082108c55e003de08006dfaeafb4800a08006f78ac93080240800469007938802a06dac4004a06caa0003a0801ba706f96c808c2a676c000a080030517bd40801208217450007bc815e08000f101342080d601b1bc000608000ef4f33c8800815ada8006a06eae400060453a8004a02269c011e2332c80008080008906662880160800761004434806c0825507000ad48056031d380028cdba08002c0800251014600817808002e7005fd0800e35513c000402d63c000caaecbc00180de03c004a080063d0119f0800a08001df08da74817a0800c07024d38800e0808c27004384807208004a9003ad8807c0807a6900603080e603f3dc02c40801e6d0109dc82500804e67022be48218da34340022,
  0x1bf238004608056ff0025bc801479d3e4003caff064004e3d6130000a0804f0700bc0480380cd5f4002260b6280074080a5fb002de08004086688000c080014b016080800c66bf5800203e7f98007c15a8f00098080041b053c008156d41b84000c08aaf0b00001c8210080c9e30040f4802e08005090063c080182478f000320580c4004c082b9c300053480682a5e6c02822a2bc0001008006d30023a0801213974c0090084b7e70001ec8008080004308001251a712500302d5bdc00a20800d692ebf0880163bcd3c009e08017e104a24080642677f8006c439560002004d12001c601e39c010a080134f07e2c0819808001250889908004080107b010368800c01d730003008fd30003c0800e7d0229f8803205b5dc001c12e18400540805999002de4801e0800bcb0521b880181bf8b8003c0912f00014,
  0x1f05000c8050a8002b601d634009e08001d3065338800c2fee400016080019108002a507b0e5006808a497d0000348004084bd3100006c804e080006d080046903a3e1002002e3a0000c09dd8ab000008800a80f8bc003008020fb00234c807e0808cdd000318809c08018d90707a08006084868b0000b480020839b0004c16f998015e0801f7b035bdc8108049e4c003a0800b47333fd880200843f310002188088080011503b6588132a23f2401b8a3866401000800059056a54806e0801e4f003e08803a081f00d0000fc80183b691c00c8080ec7b004f8480280808d29000edc810a080689f0002e080660e6b04005e0800c8909a0c8809e083052d000824807e08001990b3ae080400800ed1001f2080062fddec000c0800a3da3ccbc807a0800eb729c42880125d0034006c1c7bfc008808011f50030cc847a0836b950000788294080025108005ab00ea61007a08007c900401c80100b7d7400500723c4002a,
  0x800a8514d5a880540805b790006d080b4081cbe30000b8848c08060bf00397081562237cc00640800557080066500615d02ae0801ec509b8c0805208010bb009ffc801a1c8188001608043f90034bc803047163c000e08001071636c08024038ee8004c08004091193a0802c96401800fa142cbc000ca1af54000e0e54e0002218c9540006080ab89004110803c1f9e18001a03efe4002808005930d3eb4803c04f68c043a7bdd4800be080019103bf1c8030080074f00e7cc8032080e22b001fb8808a30d4ec022208021950008f081aa054fc4005e08000e5acc20080360e700c002a59c04000022a644c00100429e4007214401800083c5438008208001b101dc7c806e0307780052080018d0117fc801a081002d000f1080040804121001ed88050080085d02147880d84a996802460804393003e44821a8619780194087d1ad0000708010,
  0x800959a3e7e4806c0801fd3015a54810c59c844002a08000650253c880140b25200072080ff490045348010080026b015d74806e08013c304c54080122149ac00100800f311db1c480920801aa702d7a882dc03f460004c084292b000048801a029b0c0046028f38001403e3e000241eb518000a100011514526c801856ff4c001e02f4480032080f77300014c80a081c3e4007e081437d00160883ea02ce8c00ec0800d2b00b4ac8006222d000022312f0c01040809d2d001e7480d80c496c007e08052db00075882020804511005a84800e0673a800400ba46800246b14e0005a2d153c000607ce60001240e1bc00021c3048001008014452a91f880360827c5b000abc80180f242400ec080a74d00b21c803c080580300205c804e0827a99000bf080480800a755a700080220a953c009c094e5400b048f56c0036,
  0x80e84f000ebc800c08011a1154064804007b2ac0006d2f4b00018ca1f40003c0614e8002c08250370000d0806ac50064008c04bc640030080121f003f0481cc080028d008b8c82c4080007f069c6c832c33fcbc0030080170f00157c801c0234cc00780816abd00057c805008017ff001ffc80060805aa3000308807e080337f0015f4802a08026b3001348802415722000de08009ad003994807008000ad1f677c806c020b5c0014911374001820eea4000a09d200001e07c0d4008c02275c00d808123d90000dc80c008093ef005ad480a80425a400340800fad01824c802405430c0218b7b5b401a8080015d11867480420803bcb010d2880060c8e74003ccae57c003007bf2400020800065080011b7ea09100280800061080007f586741002c071c3800823a028400cc60242400689a393c00700b7b1c017a0609a8024e,
  0x8000ef11bd40803c0dc848002a080c2b300534c80c00801aa704a61c807208152050016b0815808012710bee20803a08000c5013ac4801e07aa300012080254309e88c801e080038f031ad080141a6d8800100804601003918806008001bb008ef88020080044f01cec8809408002599b406082de026fb400180801c1304094c800c080159103e92c803a08216ef000378803808021d7069bf8809ad3266c001a08ee5ad000010802404a3a800fa08ca6e700003c808a08121af000fc08018080002b0cb130803c080013dafe0a8803c082d96d000a20800c13a3b8001e039cb4001a080be6f009f8880de080043f036454808e08003a108ba40813276b89400f208151b50002788258080320900fbf883a00802753004c68802a0821ed70001ec80381d8d84000a075ed0005c08610b5000028800a095484000808010b1001ebc802a0800067054380800a857e74002c080332500221c804c0268a400e00802c2300101c8054,
  0x221f4000603d7d00032085484007c09b40c001413b25c004008018b300d68c800c0803d2104737c801e021e280062080138100ad748010080191b00126c800c4a379c003203626800b419fe1000720440240046080a2910006608284019fb8002202241c005002a94c001c1c3af4005a08008dd01abf880683fc8a8003613f834016003276c04a4172aac002c0805d7900c77c800623ad600036b52794000c06cc44007e8e68e0001c0801d3f003a6880140803373030c40804041f940000209a5340012080f8b30004a8804c08074b900fd80809208028670009448010080119b443acc80b40800151b0fa54803608061ff0111d8803609d7ac002c0ee2d400ee080795d000d9880f83faaa80150080095901db1880cc0802f4b013d2080780802b990008508354080d825003bd8803c10f4500028,
  0x8002ab064330802808001ebdae7a0804207254c002a721e48001208016b5001464800c6abd74000257a8b8006a8c63c4000e0c01d8004cd9a58000480803db50094b0814a40000036623f4803e08047bf0123a082700801cb5007700850aa37d140046080048b01782080f208005030ad2dc803c0815bed000104803c08013ff043a44802a08000dfb7f988804856aed800f00b3ce69000008803a080775d01a1fc80600f875400183cdb0c001e02e90800020806ccb0008bc804004e23400063767b8004208002d70060cc8012c72390000c026a48002a03068400fc08013670010448032b77f88006a080feb30004748048080ac4f00162c801408c873d000074802e08019ab0b4fc083a4082fdc700039883fa0825aa500009c8074080803f00507480960800577008f30800a92ef74001a06425800120814be10000d4801010974c003006873c0024,
  0x7092c002a1eae90003808000fb01ad40803624df6400700800257022a348050085fd3700022484d408006f700350c803428a814000208161fb0031408022361a0400780818c89000114800c0800115010a0480c00803bc30133d4802a1d90a0006008109790001e08030080011b22098080547e94c8003c9dcc2002e4191b28001cc896a000080801349253ed0802208008f90083dc809e0800607072830800a02c04c001209b5fab00001880380822a5d0000f88054210380000c4fb848000a54234c00800800443022ab480ca080889300924080080800f4d0030d08036080a24d0093f480c40803b2d001d0482300ae9dc00160820e610004b0802a06ff2400ce23e54005fa19d8e4007801ae7c00720fd378000a080132d0082a48024478194001e089ef0b000060800c1b74e8000e0824b400060541a000160279e40002,
  0x803637000a94808a5294e0002e082e84100009c801408032ed00137c8006080004f2fd1f080781069a000900800049348e008010cafc2000f608affc00320c643000b4020f08019e08009f70b191c80e22493480036080526d000aec804e08001f73784e0802a0804aed009fe48042b3d0a80002177704004e07ac3800120237c40042080006b1de60080ba0f4b14003c21cf14040e38cdf800160228e4001231234800ae0800ac10196448002080052f0445d880280800133055d288090080e9b900088880660800c91033e64823c0804c15000464822e05e44800540801e3d0011f0801e01b02c003a08003710a12e080266587540046080036d080059300b4790030baff48000c0804be5004a10800c0801d7d004488800c0802eeb0046e08036809eec002008043ed020224807044b0bc0024080b1bf00192c802408c05ab00006c800e030f080052,
  0x802429002cc4803e157df800640802dd307ca40803808040910003d080a60801069009174805a0808df700045080080801a930203c08048082cd6d0000b080100800d6951e73080a8c65f400066080001110f2fc805a1269c0000e0802a4f0009348004025194000208003ad0068d8801c84bfa000500803be3046f4080cc04fef801c8d71e1800d80805c51014408812c0802ba3011dd0801008005db01df10800c089b95d000048800c080008903f3c0800e583c6c006a08025b1056790804408152e1001a38811804fbd8006e081aba90000c4800a2774b80006235f7400c208221db000268806608001df059fa480420e837800a0080028d01e618830033b958002c080166d009b30800c09ee7800280700c8003c08049000264c70cc00ac06e16c03960800329950d008080044c0000120800821050134801695e2f000203010f000760807a2d0017ac8068,
  0x800f5b031c2480602e5b440004080008912b36480120800bfb00127880740800db701e3b0c022cd1a9c00120800a8b0068888012d7c064005c2fee8c00180898d3100001c8004080071f1864a48024a26b1c04a4026ea40008082e64f0009c48016080038f07e048806e08003b30800577004f1d0094,
]

theorem S0 : RSFrame.seg 52065405000000 52065405997910 0x410400000110500114000114551441455511554555504555510450555455455455155555555555155555551455555454555555555555551555555555515515555555550555455555555555555551554555515555455555555555555551555555555554555455551555555455555555555555555555555555555555515555555555551555551555555555555555551555555555555555555555455555455555555555551555555455555551455511551555515555555551555555545515555555555555555555555551455555455555555555555555555555555555555555555555555551555555554555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065404991808 0x0 D0 7612 = true := by decide +kernel

theorem F : RSFrame.finOK 52065405000000 52065406000000 52065405997910 0x410400000110500114000114551441455511554555504555510450555455455455155555555555155555551455555454555555555555551555555555515515555555550555455555555555555551554555515555455555555555555551555555555554555455551555555455555555555555555555555555555555515555555555551555551555555555555555551555555555555555555555455555455555555555551555555455555551455511551555515555555551555555545515555555555555555555555551455555455555555555555555555555555555555555555555555551555555554555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065405 * 1000000 ≤ n → n < 52065406 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065405000000 52065404991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065405 <= b) (hhi : b < 52065406) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065405 52065406 RSData.cov b hb hlo hhi
