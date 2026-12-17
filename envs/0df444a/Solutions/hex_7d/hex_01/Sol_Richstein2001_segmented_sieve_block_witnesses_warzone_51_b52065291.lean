-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065291
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:50:48.200964+00:00
-- url     : https://prove2.me/submissions/81ed4574-acdb-466a-a956-4d5bd29a21b1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065291. Every even n in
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
  0x8005d504f194809c08182830000b4802c04f5940028081505f000204804408999c001208009a3005758802a08280930002ec801e087638000c0804a57002930801e06ceb4007c31efb4001e0f5a6000d808002a5014850803c08178f10002b8806c2c1660006207e9dc0030105b2c003608004250800647005dd1000a0dc8cc00143f57a4007e08041650230f8802a08069b300baf4804e01d288004088dfe80008061f5800522aa2b403800b6cbc024a0800a6308df60809e02e30c02da0356d000080809e47001360804e0800cf100275c8034060e6400180807d3f0036848056080011bcf1fc0801e080017b00eefc803602e7c800060800581005d5c801e08003b3017930802a0af724002e080e8370004e0805a30e934005408148a9000a7480022020c0004c1245a8006c08005d13afdd08036080421f0009e480f80800dff02141c95be,
  0x8014990051fc803c0d10ac00ea0802fb3049350801e01f50c000e08cab8000a01c29c00080738d40040080157f01041c8014046f940018081857b0000c4801e08000e3025c00804208020ff08b99c801208005db1d9b18806c080089b002a80804e24500c000412a08c016810ec9c01dc21e7d405323d4f70000c08ce8ed00007880620803413004954800a080006502a0008006080541100041480080800e9513868c803009acef1000014805208004272b326080800800b650019a080ca08030d1001d1c800250bad8000608077f300a3fc8022080661d0008588062899204005297c65001040cee18003608024f50040b4805208000a309fc188036083a193000204800804396c000c080599f00154c80ea0591d0000638fa44004202698000040802d1d08f4d8803008040a9048978800c08001850f540080f6085b70900003c8014080049d0800517006465050208000710c69488192,
  0x808acb0022a880780803b210012f8804608071d10005ac800e08020c5003c10804208084ef0001ac801e08453050000b0804c084d9050000788014024d10003408000e5080014b01b7f900b60843f40060081e4550005b4826208003550322f883e0080684d0006f880a608006fb008d6c8006182fa0000612df2c009801d15c004808d1fc006408046e5000ad480140803cdf000cd4805e083421d000138802a0801efd0031748012b20230000c08005b3003048803008000e96c6bb880740800ffd38d8908004080076d02a3188122081cded00047c808408155e300062c80040a50e40026172eb8001c080080f1b9630804a08028db001624803a098296300001880140801253422b00806a0801fb500f60c803e08000c708000e90a8a710046080136d007044804408b446100004c807e086204500016082e0080017f080030503b2e1003c0800a812dbec880de17abac0012080099b48ebf8806e080cf65003a8480720800bdd003a2880e48e000000a808000a7074bd0836a,
  0x2844c00141f63dc0022032ac000323dde9c00120804e0b0002d8801c21a200003032c1600068107650030408003350205c8857e0802db30038a4804e34c910001803f100002e08016b50130d48036071d48000827f538001602577c004204e0a80038405b38004c080014b00fa50802a08046f9004c8c800c08001c900db84803606d7e8003c0440a000860800aa93cf5cc80a008002f927057c801a080010d0b8220800c0808b130022d880401366f800a408017c90056c081323ad03c010c080ad5f0001bc80a808023f3000ce4808a08001c100d9e0801e08004190197f48038780f1c0024087b6c100017c801e094390004875dae000600804ce1029de080280805d310006f0819a08009a30032a4832e080e611001380800c0800283020da8800e08113ab00016c804608002e30063c08002080313901057c804608008ef045330803c038b080068,
  0x64e800004080136717ee7880026ee2f400480802f6f00d90c800a08009710463b0803c2b30c80030326838000e0828e110002b4800608010f11673308048026540001208015110012ac800a0803e6305d7c8803008fed7d000048802408000d30274e080c807b970004c03d7e800aa31928c08a00801cf9017dd4806408142e100354c800e0911e4b0000408028080003d12321080920801ce1052a0c802207ec18000208006a301292c801c080189d03ba8480660806191004e00802cbbc1a80036080241908a794800a08277cf0000a8803808010f300ccf880100803ab700a3c8801808f67f3000018800ca5b130003c9da418003605e7340006100001f08000df089761003e05c3e4001608027b9003ee8801408266210001308082080049d1869cc80f8c2e09400e208004b10281e880561d834c002e57c8d00032977ad400220a3f680018083c8690000a88054080074b0324908012,
  0x8005a70121bc80120800107080017f0aa2f900680471c800640804159023e50804e0a3500d00000c803295c530002e188574000c08ee21700003c802c12f734000a5e4790001e2995bc0026080e287000178800c0804a8700281080460a1a0c00320800f29003ce0815a0804a45001f2c82ac08030550009cc802ca560c4015408418cd000144841c030b2400460804c730004b0803208013452b555c80180801cb7002aec800a13a2c800380808609006068800c0d1aa0000602fc3c00106f270c0008019d3c008208005b3003d208002083c65500007c801006b9040068315974002e081e03b0002d08026019e64003c0484fc005a08002c50229d8806a58178401520800905088ba080781758500016080f60d0002f4803006045c003010000bf0793748044d34714073c01b60c000e0a8038001c08085b7000e7080120b679c0086,
  0x9d806f00000c806608001b7032190800808bd275000080800a270474001408002390bf9d4800a0800047080007f055291401e08055630003e48018019fbc018c08003fd02138480380732d4056a0212c80052047934001a0807a150011f080060d603c002208000a308001513ebec1002a08000651a29bc805c1c8814002a080013700e5a08046080103906b874808a081b8ed0000c0806208001a508004eb011d65008a0800fa1056078813208002cf03b26c806c080122b031f0c800a080011902bd28802004e8d8001c08056230087608030080026516cec080440710d800c408004c18600d0801208009a319cfa48030080069d00909c800e022130000a762e64004e175920009c97b408002c0a20c3700001082d0080065500661084fe029414000410eb340038024a7c0016036930002431ff0800144bf0e0002808002a5112f508054080015101eb28806601e7ec0030b936ac0078,
  0x800e353816a48010660cb4004208006070192c080561c73d4004808005f300596c802808000f101b21c805612dbe800640800af10015c0802c0802f4b08957880300800595ca2088808ac7e974008e27c978021c080842500d020812608074b90006248132ac1d90025a09d8340046080292302db70801a0554bc00960800d010062b0800c08000fb08002e7013bc9003408042050011708014084be2d000058802eb82a8c018608012b90660c08038080006708001c10d9311003c0804549006688801c5d2e200024080058f002c58805c080346d02666080520835cd500026480380800e7d02a7e4800c0800083080014b67ce750108080468103c61c801c080156b008acc80380803b1100040c803405c274001808007bb01c6d480920800a630965008094080036d072af8816a0803a31007cc480400bc2bc009e08889bb0000988010099678016a083dabf0002e4809a080017503a56080c231d9fc004804ce8c00280803ec3036dbc8030,
  0x800883021110800c087e30d0000b8800a08011ef081c0c8062092900007c029688024208004eb005eac856e095758f000018803e087365d0001b4801c32a4d4000603a218007a179ecc00340803bf50003e4809e0311500004080955f00feb880260800edb1014c48058080243d003174814c02983c002e6edbe800180800277009798800218814c00424c7b60004e08015d7018c948016102318005a0807a7d002d3c809e0273c801121ea6d400060a0638003c0285c000200d61000030080028300932080240801a690012c880244c15d0001e08008bd0841ac80b4080115f09421480760800419006480806e08006fb0649548130036b0402a801c89401d2081b7ed000f9082a8080000d11e0008046080dc9900072c8006080d7270002b8800e080d5230002fc801608244b7000960800c0800b1510bd6880120801ab91e4524803e5bcbb800709c72180152,
  0x4398802020346bc022a2d5b60004e02704c008e083f880012080028d080067f006145003c08003f135ea94802c0800e0901f604805e02ce68001e06db24002c06e7dc002408071c9014684807001e4ec000e94aea00012034b2c003a01e34800c80802b8d004678802892a3d8004408005ab08005d10047210034080038f3cdcc880301039080068b861f8004e02353c063608003d19db20080940318480038080871f002f98806c0806e29000430802a023b6c005e08013f302ad80800208014e700517c80280804cf1001a048066920ca0001a080b2ff0009bc80fa080016108001fd0fb5090066083594b0003fc804ea9c350002c3359a8005808bca31000078809029d04800140800c6104f280803a08174ef00044480020802a0100adf8802e0800f3103627c803c18153c004806f1d400480837a89000054801283ab700006025c44007a,
  0x5a90401fc080079f0107c4801a080cd970091488016081c04500038480c608117130007e08038080004304d230802e0850a1f00012c8098081a7d700020c805808003b301091480502e43d400180ba9bc002e6e2c3800da0810d810022fc809a0800071057ae080125ac42c002c1bb12c00ba080032b8d1f3080780800fa31e62c0812a0818d5700096c8236054d0000060810bf5000c1c8052080091d0bb1d08026460e74001e01e84800280800527004f38802608018350017e4802408005b3003314801c41e92c05001e937c00062864e000160876cc00180ce8d4000e0800713005b5880960878b2d00005c8010080016101341c80180865eab00009c80200273440028080aced004074805408013eb00aa048062080008310a5f080520835d1f00018c816808037610009b4804e08002930508e0805608177dd00172481d2080a1b7005070800808007090036408034131838000e08004ff0562dc8042,
  0x8039250011b0813066ef1003a21abf2c004e08bdd0000e08003a1121c4c8058063c84001a0800e5709cad08018080013902e000803c185db8001c01d970001e0801f49012444804e05f5980084085b8f50002d080080800259007d6080ba080be750057a480cc080970d00c14c803408000e308002a50457a5003e080acab0001f0821c08016e5006b188118020b6801103077c800f408000711d4f00804808002e3006450801430ca2800040b394000322d467c0024975e3c001ebdd288002a2001140058080db91004d94803c080006107f0bc806e04970001ea39489c001e1239f00018054e4000540d7508009c0800bb7013260817c080006d0dc058812c05fb30005e08f7cc008c064694022008018df00b0dc80e617569000ac03cc480030808548005c0847d9500004080040822a2f0005e8805408000c71bfcf081a6,
  0x4e4a700020080013d236270801c0801537001458806e080dd0f00676c819e0873835000020803446243800c602df6c0006b8c9e0000e1857ac001c081a1a90000b480140832327000794806603783800fa05cfc400262c2c4800ca08030290046bc804e0800371063df8826c026110001608019c7050de4800808032b3006acc801c080830b00ee14801a0b4548008abbcc3c0118506544016e0800c7302dc1880aa080075102ab8c810608011150928388108052e48001e021aa4027e0964a0002a08000fb042c7480126857c8001c08001f71005908054080047f0033d88014028a600004080bd0d0024a880680804b59002278805846b4c8002622c4a4000c080011b85ddec802208055790191108068080065500a2e0805208000e502ddd4805c0823a0b0000ec81d408b6b63000014830a55c66800240b67c000320800649003c04800a2595d8002c,
  0x413dc00181e40bc0056072070001c9246d8006608004e104736480c8089e4c001208034130017d8800a080100f01c734803c08016e1020ff4807a753128039604da8c04062d5040004e0803a67010cd48068067f04002e08001df3887b8804e161ba400180934fad00000c807e01da90008608018ad00119c8006081fddb000cb880040eb110009e080011501e9748048080d4890002b480340ee404000e0801f910089c08048054a1000220801ab10013d4806011f3dc000c0806bef006ef4800808005810054ec809408002e3022e9c8014088859b0001248018063e6c00340800c8900555c800e1dde8000d25328f400160801a111e69f0808009de88300001080400c3ab0035a080a88f00038482b40a3e5c027408011d7043c7480200800e5d001f94802a080815f002168801e4a2b7c00280800463008514801a0820c630005c880820314340012,
  0x1bbe8003c0804243001ef080300810283001f508066036bdc00a208ae40000223cb2400040a1b7e900000c801e0781f8001e0802a13053784800c080ab01000e4c8008080274d00654480460803f0d004068816e4163f4037478c67c010e082190b0013b8817e0805c510008ac803c022c2c006e080c29f00048880ca0861e850000e480320801ee30076a08058080af7f004bf0801808001bb030780801e08016331a3874800e050288000a650ba4002c080094d0024ac802a04a468003a08000c503912c815039ba6c001408137d50008b4801608000610f2d00806808029a100b7108022080006b02112c802c08510790000c4803c38ce0c006a10f8a801a4080037100750080b60801505024a04800c15c5b402aa01b6d800b42a264000420800fe911a4a480e4080179b0264b480381f13ec011e080016708002390696190020080312701bcb8810208351110001cc80782a63a40004,
  0x87ea6900001c80280486b4000801ff7c00a808306cd00031c822808014b100d8a4801c0800c61040ee4800c0804561001c5c801e08000292758f88020019f18001c08634310000f081860198840462cc258000080c8a50001208000170b48b4800a0eb7b8007208002f51e8094808403231c019e0802467059e50800c080008b11fc8880020805f090006ec801c0801709000e4c804408001910e4be480100f8a6c00360fd518002c2949500006054874004210d2c0000418f798000c0b81a0006208002090dd7ec8024080afcf00056c80102b0c8c004a0800fe9129fa0804008024f700b6a0817c080b22d0009f880361531ac00100801ff300b79c8048081794d000834808024d6cc0072068ff8003a08001391a769c8008080044f0b4c3481ce0802333029c4881bc2e37f000bacbadcc006c0803ff10160dc81ce080003d9c4078805a080122b010c348046,
  0x8054c500e9b08088d6afa0000e080009d08e31c8042080c0ef0002c081d8080094f002c1081fe080118100102c802c08017330ccc8c8064232704000e08002513159f880720800107171d24802801aa9c010a080144500169080280800277a6bfc08020c51700000a213aa4002608017bf001460806601cf3400584b2ba40002780fa000b20801c19080d8480c2bfa03802dc8c51800076080143b09231c83ea080430f001440800e0807e35000ebc800cd4150c0048082c1590009a48030080a81d0048448136081ab9d0000f0800c98b4e8000662643c00020837d03000208802a0808b5d0086fc801009a892100000c805408001f308002e3009a1500300800bcb0061bc801402b0fc00221e2fa000c80800c0b0021b08028020f40000608049d303a6ec803e4745d800c4a03b30002a0801e4d04160480203593bc00300805ddd00206c80be08000c70120c0808c038428002a,
  0x80136d1c6b14801e019870002808003df4423208054080003d080058f0598990314250f9000467a343c00da20bf7000d008001c9014c708068d1a220001270fe7c00280800ce3066f6c8008171b5c016e08007d3143a40801e08010790010c48010081b2c5000474803e08042dd000f388030080050b009bc8810c0818ac700027083380800bfb06af0080de0800d854e769c803a4e2a90000c08016a90713e8800e0800223080076d0091cd0028080028708d69c80140801393012a6c804c081328f003bdc801e0800e1d1c7a308036080018db18e44800e4626280034080013d073ce0810a0d7c4401da08181670025e880760b6ebc00381dbf7c00160806b11013290800c915cd800740817ea90000b0807805a4a0005e08012d1000e7c80f20800883984380801c61e048001e0343ec009611f820005608025cf09944c800408061cd00347480ce052a9000040a2c48006018000173b4768802c,
  0x24c2780040080026515889880440804771030ee080e26b20d403a40800265027d1c840e080065b06cf68800a02d144005c08236f30001cc802a0806a7b0065c88012080722f000b548022c312f0001808002a5005700808646241c003420ad5c00263a9340001e5456bc00b40800397009244803a08001250a30988072204bdc00120967e000300802d6501b6c0800ca63488000608052970009fc803c0804c33034d34810e141c18005008007e1067448802203cdec00060603480002080137b03ce9c808a104b00002a08000a310000480d21ed31802440802afb00168080c83f90d002740e320801d601cd0c0018030dfc00520800829079b18800e01ca2c000c1050f400760eb87800060800edb0013bc8038040e5c0066081b101001b20807608003d739510c80323cf7d0001c080fa5b0040f880421d8cbc0074,
  0x80cac30044c480382ecc340006086d48100008080b206846c004e0812503003480800210f19c00103a9884005c097f0e1000014802206fc60009606f6b40012080e545001a7080c6080010f321dec8098064054021aa04e2006661a99f4001e08006a100cd08803808019b500f1d88006712154001c8f41bc00020801979055d20809408000e505cbc8803803d6d8002e027984006e0800b29165170802a021a5400423801c80060080ecc90002c880046be050000c0803d2d01de98805a22b8ac005a080236300af50802c08304cd0000588004af3f50005c5a1d380012a39d44002a08011ab4011e080340800fef00676880200800a6f5f802880120c65de1000004800a4fe600006e9e615c00b406cf14006a080cd9f001218802c04b8f0014a08008051b30f4800a08001df0146888002080063d56bc0c804e0612e80030,
  0x81097900521c80660800503016e80801e38371c002a0800551002bf0813ea43d2c0046d1ea58001e43cd6400500805563003cd4802e0ec9700038080002f082f40803c08064db001b9880180800c89002ee8801017f38800240b04f0005a234d4400020804c9300b04880ca262b240068080a729000824803695e4d8076e46cb1c001c0bd05401520800115015950800a0845b1700003c8012080024b159678801e082ef5b000234802cd56e44001c0810f3700030c80440802e0d00425c800c049084008208004a9bcba88801411d0a000160800a6f00bbec808a631e6000180800e3b001650806808047dd00c5208018094df0001e07598c001608002f9010cf880720802f8100063c806608015b50550c8802a0800d21158b5c8008028ba4002a046a6000520800ffb01407c8054080017f016074800e070ee8006c1ad56000160800c6d0179ac803c,
  0x8afb1000140800b5d02f878800c084a6e3000070800c08351e50001588040609318003254caac0072083b9b30004f0812008001070185b081bc288cb8004081325800181aeae8009670221c002a5ea6580024080056517e440811c2bb1d801c80805975005ed880de0be02400103d8f6c002408006d9002dfc80182b8c3c003608414d90000a882d60e69ac000c08004e1008afc80a2081230d0008108038080325d00f04080240294980030215fc800060802fb300281c808213801800600801e4904a4d88068080371b0004e8807008000ad08001a3093eb904f403f71000ac08165430001688032d073fc004e0800da30050d88016025cec000208001eb011528800c01d750005a560a4c004208003f10be3e8802a395054003c390f2c00280401c4006e080887b00c6a0800a080175d00c1bc804801af64001a08005f300bba8801e,
  0x8003350087348016080195b00465080260801d9908cf8480043f31d400060800d69016a10803602784c00b68a55a80030086a78100006880840800f530a3670801e1c75cc01c00861c2100024c814662f07801060800067080045d0bfa550066477a50004e0388ec00080bdc8c004c083e101000234822e941730016408016af000d788018080010d085e888028080011902d3a880020deb44007c027bc4000e17e27001aa091ce3700002c8028080619d000594800e080035b116e10801208003c708005cb004d45002854a77c004a0801d870640b881f008000c101786880e40803ec30262e0805408002a100cf18801a0800a5719afbc800c080163d0d1e0c80400811d250001bc800608003ad0e60a08008080741500029080c014203000580805cbf000ae0818808006a30025d0839a09545400026d9468003c63fb60004c080adf50008e8804e0804bad0003e4819a0a61980022080059508f5148012,
  0x80179f0016808020027dc0000a0800f95004374809c0402fc0038080e75300113c804e08001cf08006df00ec99006040a01807900801511000b2880a4416ec0002a08000f108007d300fadd003008007db01c51c80180c2eb43000004801c08125ad0003fc800c0830e2d00060c80080800761096dac800c1832140046046d280002081ed63000bd480220803ec9027d508084080015b045498802a0800239024dbc80960801c2700112880080b30d80090663428007233bc14002a0800ae7080b60804e9c470c000a038010004808005993f912080300800b1b00180080c0226c8000e409bef8032c02f260000a0801d2101eb0480e6c203800234080160f00aa48806c2995c0017e0800551678fe48116080043f4ed6888030af7eb8007c3c8c4000260806c65000284800a0806c29003ae0801206606c001e08003471e000080200879ebf000040800a338f940002082a1370002188036,
  0x8130270000c480060800e7d011b288006081b52f001f1c807e0864607000050801c080260f050808808608b83400120801b4f002eb88084080061f02eb2081c801fe10000a0800db703c71480c0080d02100137480180806b230077f4822a10610801c802579800c408001673337e0800e2d66f400289c653400bc0803a2b0003dc802425e844004c08139690000cc801a01e668002a0f2d4c002e08009d9012c18802008004eb1b97e880160447e40050080adff00119c84ba0910ec1000018806e286e74002a025a9800c4179940006c045c48001a080a9850078d480065d86a8007c262ad000560801a11010e8c80160805bf1001cc8800202c2e4001e080045500d948812a0809151009ad4802408621df0000fc80600801b2500483c801a080037100b7e88016080e2f300018c800808004fddbdef4801c080259d007fd48036081f7ad001368801e080080f0037bc804e1050900168,
  0x74f9240016028398025a080079d24371c80420800eb70034f080820800f1706779480840800cb501575c82fc0803c0100056c802808030590566c4800e0803ee7001060802e0800bb70019a4800e08001cd012ba88040023658003c080015d0135f0800c6ec658003605be54002a081ad4f0009d8802008005c9006538801e080014b080030102055500060c79f0007208016f900d4848060c8b2c4003c0805ba30054ac800c080038fd4eedc803a237bb800420800af3001704804a193330003c02b8c8007808099fb001d1880460800815002d9c80de08001d30212a08110b98640046008000e9037b0082d808000ad0fc0d0809608030b903eb84802287b6a00068080275f001670806a080170f014d9c80241662b400180f8604001e08758800080803f65001208800614f8f4000404fb84002a04bdb000120200f400740c6ea40034080010d448be48050081005d00026c800c,
  0x1513f80026080007f025c9c801208027e300b1b8803c098e8e1000010806652b8a400760801a89000a68822808001f7086cb8805c031cd0000a0ab834000c080006704b1ec80800803d9101c1b4807005804400ec02515c013608019ab05e740815e1e6bbc0018064c0c00600800293013aec80e80800bf5012c6c82000802f05000acc804606865800540801a3500189080360802d0708a32480ced0be080022081091b0002ac801a0800d81234410803c080f1af000188805a4ffe0400660627c8001608065390016d480480808baf0003b4827610c9b000080831b0b0000e080d8080aa5d00247081420800c6d0b47bc800c0e142c00560b36d8000608005db01636c80a808011590012bc801234d7f800465a6cfc004408009ad13796c80220ba69001ac0800fd1003598803a08000ad01e7a4805609fa6f9000008800604847c00542b3f6c0004083138b00005481f4,
  0xa9374005008037a90530ec802a0714680012039ff4001c01ed5c00981dc7ec006c08012bf000c94801ec9a1a8012a0802fab0067a48098032fb402700800b2900244c8022b01bd0000c364908001e5cfa6c001e08001cd0a488080268ad264002e042828027c08000890718e081100805f33000440803a0813f4900111c800808021a1000e548046080006708000ef28e091008c0814141001df880340b08b0002c3c17f80090080068317c608807c080052f0063c0804295af8400780808e79001adc80b40800be901cd1c801808a48c700008480b6037508003009ce18002a0f48dc00540820335001534800a01fb48001e08001af00c264806608008272265f0808a160f7401f40e1c8c0136c3703801fa0800db740416480640804963001ee480ae0808bbb00f6f0800205e934001e080074505e6f0808e082fc9300071480080803bd702fa1c8016,
  0x8284110001e0832aa3d694000c080049d0360cc808c0808a35004d3c804c080e0030003b4800208026350869c080180818f37000710801208025e100106c803c08001f76db97c80120804a03000af08036865ef4002210eea00014036ed800ac0ed12001920815f9b000c8480dab12d0801900800aa90c4ba882a2081407700016c80220800d010013e0802a0800067080007f078a15006e080164f001f90800c02c708008a08001b7056b6c80fc080160f0018d4803408009772c44ec80260819dc90007d880ba082329f00011c806a080204705f43080da02dea4001e459ee0003a081fd6900012c800804375c0010080027700dd34806e08008f500cfa081d208000253932948014028dd4001c3770f4002a946e4800a40808a23006bc081980d8070000a01b75c006608be30005a080188f000f0c82ea08005e758f4f881840800a13174060805a0d0464000c08020ab000834805a08045ad009420802a,
  0x2091000012043a94003035fc7c00020807d8f00755880d63d74b40128080794b00a74481ea0ea58800020e894c0028019764003208008dd06551080107ee310003c10000a30823388038080156b0c2b5880a6080b9e700ae2480b40801d53099e94807a6f2740005a0932a4040c08014b10011c4809808009fd0019b4800c0895b400460802f75000720803808001c908001d30110f1001608024b50026ac803e3a0828000c1d549000f4a6a118000c0a6ef0002a080062f0154ec80567a6150005408005d1004b98806608005e78fdf34802e0800f1713c4a08066080079f006174810e080002f12190880aa0800137080017f11f41d0030080c18b005ce4800c95b354006606eda000a8c390700160084f21700021082761a6e1400320c32c0003c080377f034e58801e08028610add1c80420f79b8003a28fe6c001a021aa0001e08002930092e480e2,
  0x81492700150480280801741019cbc80140830a4009431b69c00ae08006d30157f8801e0800f7f006c3c802a13e5b80014d7d3a0007238d8b4000c12f41c0072321ac0000a08002230089f4810a51dda800c010caf80160080007108000832381b9002c08417fb000080800a7217ac001ab1f1780072080b1e50035cc81800ba614036c08373eb00011c8004533fdc001a08000c7080017f0a88c10028080035504dd3080201d0ab0000a2a867c00360800f2900cf908024086bab3000168802608002b3149284806408001a308001bb022f2d031a98c4a0016e1c545400220815a57003180806c0800301bc0ef880489e3e680026081f111000fdc802808026270005dc80480813ccd00039c80060a8ba00024023b980006081c4dd0000b4806c0801c4f001bfc800e04590800640800fd326b5308038082c76b0005608042080808d004f8480880d8b9400540801e3d0176948012,
  0x80602f014dbc801c0468e400c608c152900007880445aa060009a08002a10090e4806c08028f707899c808a0800d8d007c808038080040956fe90806c08038dd0085a882f40809f730004d080541f1428004208049e100227c80b808083ed0098dc80480800f951093a4800608001cf008778808a08215cb00018c807e161298006c08020fb02b8f08050080042d38b970804e0e3bfc000a080143b000d20c00c0801d5d0216a8800616ad9c009808080ad00044c800409b3dc00620343c000340802cff004b4880320800c11003524804e08175e1000298801c080017f011ee080c27ef9d40268080038f05b194808608024170fac40805a08006c5002e9c806408002e757ad04802408000f1080018505b4650054080772d01431c802c13aecc0042646d48001c16bb40004ed927a40212046780030a11109c00c00fed6c0032081af69000118800c034a500006af6c4c003608006d97727088012,
  0x800293014384802808020ef003f84800c19ead400260807a2d001478801226d124000c6983cc00361830e0001008016070dbd80802ca489880004024ba0003e0800985166f0c801625ed08003808f2bc7000058802e4d696400120800115080078d01183900300800269cfa968815e2f1304001c08006bb004584819a4bcb00018008002a57cdc00802a3dcf7c00dc08010a500126c81340d923400f03b319400d00b1ef401b8174f440096083e717000230805e0801c13000c848008080061f0132ec8030080092304615480160800935003618809c08004ff00306080182f2770001e080b5d50077ac80bc0800133012994808208000b513d41882480286e8009a0398040006690c4800500802b33000c288024082fb3d000140801608018fd01b6b48012037d70000c100003bb2ee2880b0065f78004c01d46000441a1f6800e45606300252,
  0x7d2f8003008000b308000d31377a900ec080006b07ad70804608013810188dc805006bd1c00240800f53415ba4804602cb5000141a89e8003c3afd9002986056400194080001d41dc9880604a1f9800240327d00034139218008c0800329064d50810c08055c901d8f880363460ec009c0a6af402460411a80098247538000602c4ac005808007bb16e7a4808610bc70035a082c20f0002e4803a874428007a260c14009408388c01462000002b60000c01c0277f8001a0aa504001e2b92b800600801d7b00621880469783b4004e080035b105b10805a01dcac0032085fb03000068804608702cd0001748042081b65f000a68800c08008bd01347080800802681015650814e114e0404e8080028d86df74815408001193eff04805608022090ab2908018080955f00a0c08054080b80f0002188010083395b000738800e957f4c0030,
  0x80115f0260a08042032ba4006608be90001208004690402cc813a17cfa8009c0810a75000c80803008023e3001de0802208b76bb000024800c0807f31002afc8036102918006e08034af0016f480ca080ca73003c7881ec0423f00114080754d008298805016da38001877eeb8003008006f1003e08802208018c100cf248026177b78003a71f304001e0800db7218658834808001752c689880d2d579740050080615b0003d4801e07c2b8001c161490002a089bd40026025ab0009c08008a50038a88018082babd000c98825c0801e1300f39081c81286a000380f1190003608012b30b0534804c08577390000e4803201c3e80006c05bfc004608001eb0103b08080080be21000e90800604b4e400300374b4007015846c002c285bec024401d9f40084197c4c01263c50d0008c0a2421b00000880229c58440066,
  0x801a2d006450802c082860f0001e88006080025f5e117c80180808bdb00595c801209d7a0d000008806008003ad006f08807c080f40001a080017f080022d082cfd00900ccfd2700000480a2084fc3300009880060800337bae08c80185af4040012080015b00bc78802a3e800c005e0920c4700001880cc081517f0003608050080715f010280806a0210b400021286f8004618c0cc02785a8cd4004c0802209005f94806005becc00500930f8b00001c80d216f0900046080a4d1000ad480aa0876d710000d080040806a07009198801808001cd0ca728823008044c900bcd8824c50938000040800b99955cc88180080a075002e08800c5dc1e0004e0800e8f0af41c8002080009d08001f305bf41001c08008150414488020411e780048aa34b8003002a6980022080090500735c803c0804903000a2c8006022fb0004a041d04001c080008b08001df02889d0096282c78000c15ee80003008008270506a080c0,
  0x804a570171e880120800e0900869c800c080b8c100496c801e07d5400046080023b00bb7480140f729400580a844400623a7be800d613e12c00f808005650048bc8534435b3c00820800b5700423080260800ae760cd7c800a152070000e09bc24004e080006b080038b0d4cc9003c0a228001560802773001a8c8064229bcc004217b3080030407cb800a2080629f002904800208549af0001a080ac0800d8b1129f8800e080e329000124802a0800283061918802a0801d950017448046096a38003c035f40001234eaa40044c822bc00060803ebf000b0880dc0800115018db0806e788a1c00104ee274000e04fb8800460807271001404818c08000710956dc818008003cb068bd480f602e6f800080804a6b021758805418625001ba145b0c018c080f067000b048302081a19b00032080ca08001a3434604801a0816ee3000ce880280801159035aa8800c,
  0x8064ab00913c800a0339f0000e87237400640800a750017f480260800b030cd3a08010080026b7f3800801a5ff52401aa4a648801d80876a15000048803e0c29eff000004802208010c1005ef8801e15143400069b7fc0000608002b31c24748008080406700078480160d63f8003c080009508000b30c9901001201ce24002a08032cb00502880620ae2b40046084605d000228805c114b80022608009eb197814805a080203304218080681e39b0021c069688002e080164f00396c8054081317b0002f4803c08000b5024834808608003a105143084483c16e00090044dc000320fc08c00040807e4700086480080482ec0016080083f0021d8803805bf5800181894b800964a4874004812d01c0220080538700276c8066138030000c3aa658009604ab7400ba0802417114138802a08159c1000b7c802a080058f002b50807e080028d080a54800e,
  0x27090c00180800f4701b14480242f5d640018052b54008a0800cf700c408800875e4280018080686b00a5b88090261d880040a09ff8005605098400040800f2517ea348038080011501f13c800a1410c0012602cd840038084fefb00031c84620cdb40004012b04000121fd85c002a08001f301b018802c1c7990004c058f08000608011a7006504804853f1b4001e080085301c08080120374c4004e0801acf1d7b408048100003b08000610c4951006c0371e800560a1e34017208002230a0b7881800800fa3004ff8807e0851f9b00011480c8086240b000124803008047ed00a024801e126b6000300800cbb0620c08094080025f015dc88018081f7ab0000d880841096200050080032b09e240803a08001610100ec806208000c738c6d880120801b5500cc5c80f60800b8d00b218815c0806b0500554080dc0805b2b005598820408120a900018082300a3d6000de,
  0xd44a6c001208000072625a08154080078d02b098806c080224b0229e0809213976c0274081e2bf00027c8008080446f0065548094062ba4002483145c00120832f2f000750808409a4d4f0000188018080191b0158e88032071404003c080900d00e33c82320800851005e38819412d030005a0c0a11d000004804e0802ff9000e8080420811339001f9c803602fd7000280803ffd007ec080140243c8000a08055d900552c80140ba58400d03c5b2c000e080008b02e8e0807c7804f800140801cf906e800806608003b9014014800a0800115952c20805c18000133702e88028080703901ea6880021752ac0012022a3000106b63d000a44aa75802860ac3a403801170dc009c080004f080011b056be5003c2e79bc02b20800161078a78803408055b10003008032080050312d03c801c080002597a7fc802a031530004eb2157400b608012711a75088016080148d17619c8024,
  0x1570b400160800eb100e208800e0804dcf006b9c801608000b30161708066180324000c02412c001408063f5000844802206d08000600800b2d070a40809e080199300220481cc08007bb055344801a3bde0800a21b58dc001c080275300162c80720ff798010410001e70672b082e60800b51006e94818c0807fed0006cc808409819c00aad91150007e13d88400660801d09003958803a103b540038461d1400360709e80052a2a8b40002080025104927080586b43600020080f7bb0018a0804c08088a5000fd8801a0800af10098248010080007108000e5170ebd002a08068c5002d60806008013c30c7fe0811c08004630bce28822e08003fd2be724821c178a54008401ec04020e0810181000ab0802c2d91e80172080721101887c804e0800f5300caf8800c0800035080029517c8810012080101f0d5cb4802a0756d800200800eed008698805a06afdc000408b0c8f00005480a4,
  0x80137b270308818a9c7e24012212f410005405a8d80036036bd40006080077903f290803459ddc80156020934004e08006a100e4c080443daeb8003c080edbb0001c080600995000060125fc0001c0f880800060895a400cc10524c0056081014b00111880244585d0001c08468a1000318802001e5c8037c0800427010800801aab367c009c03d54400e4081f627000ddc821008005cf363184815608002c53cb200800c080074f163e98800a0808eeb000f8480320199f00072080089b125a14801e08003c734e2f08016080015b0239c480a8a4ba7c000c083b48300003c805a6b25d8001208015c1026e14800606c94800240800971024bd0803608ae85900002480540223d400360801697115ef0804e082e9c10000b4803c080026908cfdc82a20800ac1a19f68815c0815fa100070081240802b130005b880ec08002cf02b2a0819c75b7d80032,
  0x10617c00320b00d8005e0803aa5007f74803208059bd01616880ee2d24540084081de8d00011480062298d8003c0800a57024300805c08002390b62d8818634e554036a08251650006a880060802e9d04a4fc802a18f8280012240fcc002c2695ac002e08046c903fb1080e608001eba64474821c080044f32521c801801be840060ba322c009a08010f3022e78801208027770768b4800c0805e0d0004a48062d45d0800120f2314002a946130014241c82c000e5090f00024a2cb98001c080d1c30003f080020c5a2c003a0a7478002a08008330c2f048026081412b0029c8800c0800a7f026bc080ae080928300019480400b10cc0006080024b8a4ed8802447f4300012086c17b00002480121c3248004e379e54007208cea65000018801e0717cc0024039b94006611767801b008017631cf848804209ea9c0296,
  0x100006108000b303039d00062023c8003c0800f1705b7d08096023acc00420806971000840801214fcc402d60800fd100237081623e3ff4004808004cdb265b4801a062408001c035df000182de580000c0815511000a0880ae08023f900159c802c068e3c001284f2b000840800dbd0108588012080e1bb0001548018a98a04005404940c0018080345500a4bc84f20771e800a2080413f0008fc8004422004004e5fe350004e87d32c00800800b3f298624806a080049d833820801e0886153000084809c0392c4006cad09dc00540b712c00e4080bc8f00012c801408000e901e104804608004c1031fb080a20a0bb4001e08000830270f080120801e4902a68480b61dc8a0000608010a5024e6c805208003f104b0f08014086cf470001b8800401cec0000608024f5004e8480320849fb5000190803a08027170007148024080a39f0049bc8044141dfc0010,
  0x8050d500ac50803688425c00ce08004550d272883a602256c000221932800347b08100002cbe394003c080729500191c802808000fb0872c4808a08006179269d0806e084d4dd0001348052083af0d00009081b2080599f0051c480d802f20c02020802737000c7880de08005c901b06c8002084fd6f000038800c029bc00024b5d85800a217f09c002e08003b907b9d880d8063198009c08015c50eb5f0800c01f0980026080815f00f76c807c06825c015c08017ff005ea48098080ca39003af480ee0800e870514b080b41be9880020066d480054080d405000800801808179db0013d080f0086447d000070806c0817aeb0002f88276088e4e7000104803408042cb001ca4807a11d0b0003c08005990fb308818008009350036c880540800709005890802e02f82c00540800355016f74800c04893c0044059f8400160811f3300336080b0026480002201d70c00e4,
  0x801ca50023fc81da081209b00380882b217aadc00be08002f91200a88048080f547001c98804e0800373210e34800c080061f02dfb4808408166bd0012e4802410000591c0d1c802a13da30007a080042537ed4c800c080bdbb00076480be1b7428003c177090001e08dc6c00bc9ebf3c00c628091001e408001fdc33618800e173ad400420235d80078080135700786880600800e35679918801c1d220000aa187b64004808062170032b480fa29ffb8008408029210a9860803c080d7db000498800c08007131c9d7084c20238bc0014189c4c00280812a370002648038082d8b700028c802e81af680042163104002a086b43d000030812808010f3050da0801828acf0004674381400302371d402c608011a1031628800a080139d0f3c3c80620801db70055608090080004911320080c0080073709ba80802214a0e400ae080715d0025e080140aac780034,
  0x692b80026233b4c02aa080085f8c9c58800208033cb00329c804c08015bb000e4c800808004a300c61c80602f6f3c00248331640090d9a6cc026a080280700ac40801c41ec68001e0805a3b00047480da08028bb03eb88802a080037704eee4806406813c0048088c869000084801e0822b830002708048080008304a160804272360c00960a8cf0022a0a0a54012608016d30764b0803c8f2aa800340800017169d10800c05c8f8001e072f3c001a0800ad91a08e8800a152514003c080015101311c800c01be7c00185432ac00ba080015b1870e0805408a654d000018800e080063d046c0c800408241930008f4804e91e678001e08001b703a2b4801208020b9009528801a0803bb7031e04801c667d04001e06483000309a4070002c0801445001378807c080004f08001cf408c0100200eb64000b4080bcb7002648806c080d67b003c808024080271705f9a88096,
  0x8075eb0028cc800c6c5ecc0010080026baea16480180a1bbdb00000c80122ed850007e08000e900ff9c800c0803103001464803c0803e0502ff9480080804bf100064c800408007ed01e15c80300801e170033cc800c098ddb700000c8014ad2d2c001008025cf000bdc802a080035b530c288014090f46f00005080340802da1009e28802a081531d0010bc800e0804a4500209880340d5750000808000a32b484080840808231000de8806c0800101080065300dd2100de08005d14bf1cc80f008006556f593c81a40d244c061809d2c400581a4684006608007c31dee30800e3e728400180bb694002475bd1c003c58f9ac009a8b6ad00084080018d54e2c8800808ee98000c21f8e0000409838800260813d830016b4802a071be800280392e8003c0801f97020130807e0800c3100954c803c02169c000c7093bc002401e32400680805e3100087482268fa780003c,
  0x1705600012265c3c004608000ad101fd080020800d3f004bec8070626a84001e1caa900008116180006008014b70183408018099550002408004630079d8802a39a4540046080582d001d888096080ada5004ac48260084fd5f000304825869ed0400040809bcb0003e484d008010032801ec80420801d1b1ac7a080284814d0003623ce14001e0805d3101762880080a3a08006a3b4c0c004a080042703d5b0800a7785fc0026115a30004e08027a7007564803408011590053ac800e081ab010004d0802e080059f21dbe480480330fc00261ec3c8007c0817eff000a80804208000b501f3ec80260802849001f30805409c848007e71f84c000a062448002a127a6400fc0800a3107700480c8080e8af0003bc804c03231c005408030e500746480020800bb90025d88010137a18006e080059903140c81a20800655d58148873a08030c700119c8054,
  0x46cec00125f029803780800829021c7880262d4c64002408023f300725c802e081a08d001068802c4b6b0000b220acfc00125486e8005051b288014208005178779ec805c080160f002ce4811e08001a51fb4e081a404ae98018e0b70a400480800bfb0017fc80b204c0380054116ee0002408003594d5848802c020540003005cc60000a080006b03465c80141eb4140028022ac4003608002d701abc880080800d4f0011c88034031050009208186d9000cbc8016d220a000f80800683326590809a08003fd019524800e6a7ce000600800be900a8e080a6080358f0205bc846e08002775f04a880b40801d99002310802c01ca38003c080283f00394080700ce9a0000c2aff48000208011fb01d93c802408057230015f480340800be101a21480080805dad01214c800c2198e4003c08552c003c08002e309a42c80b4080078b07e724805a,
  0x80671f00234083440800e27038578865e080e7610002048020080072700d78c80181aadcc000406a4c400060801655184cf88012081fadd00084c80500802831000c64801e17aa88000c085224f000260802e0ecf04001208003ad09a4a0805c083068000a0800a9713bec480980381d400100800bcf258bc480722f41e0002a08058d500033c802c4d5334001634708800b692498c001e080c3bf009760830c13857800060e512400160ec4f000205798f000ee32b98c007225fb3001ac082a791000c8881e608002930b2aec80288bb09c00ae1bc0c0009e0847e970002bc808e041e6800600800a992bf218800608045050013bc802408006411aadec80549a78a400127243c80008081727f00147880280800d3f5c9ec88062b5ca74001608001df080041901b199000808041150071d8802201fe540042080040f0128a08038175c30000a,
  0x8ad4bf00005482cc5ede04013e080099b002e8881da07e7940070517344024208004450056308100080042502c4f08032080040f00842c801008008bf1fb18c8006080016708001bb010c21003008015b50037808038081e3550000d0803a0e223c00b6080ca4b00715080a68078ac0012763d40000e080e46d00176c800c081374b00032c800a0805f57002a78801236ba9c0042080705100b430803e04969c007c080059500d59c81ca0809c7f000308845c6fcfb000be085134000208001b708002ef015131000a1796ac008416328400620caf30004608011c500846c800c0803cbf014c048024a9fdf4002a082ee1d0000f0800808020a100f520802208017b30092dc803e08009eb0033208064080b269003d3880600cded800080a24cab000008804c8fbd70001e05282400300800d2b0369b4806201a770003002515000040b539800505cf9c8000c087fb00058,
  0x80206500a36080a608004ff36dd64802c9db3dc001008010f10024cc804808009c70035f4800808005ad08008690027ed00e4a0a52400282401d400de05a078001e08039a1029cac80a40dad8c00300736c40016bad518001e080146b025cbc80060800ef90246308036080355100cffc80380494e4005221579000600802b6f07d43080140b17fcf00000880520800d854beb8c817c08016552f4644812a099e53b00001880d80801b590011e88320080022300dfd88054090e76300002080366f074c005208000430736b080060810a7b000dd4805a0c43b0001e210cb4003e0bb52800060b9f8400520800ab53e41f88054080003b080003d76440100082f24f0009408002510a3ae880361a3a3c000e081bef30002c080040831d6f000498807e0c5394004208af397000018804e02ac0c000c0803455000bdc800e01e658001608a817f00003c803c08001c91e3ad4800e08000d3011e588046,
  0x800025080008b630d8100360809cfd0025d480da08008410a85608006080008b04e8ec80faa81fe00020080003b080031d062b6100b48d58d800040801bc502acf0807808006f1002ac0802408006cd619e78814c0842c6d0000e0801c4aa2b8000eb53da40010080026b0cb30480860802bfd0026e08040080176301566080d833c27001280800cf7032d208138279f50063c080059332f4f8800408001370560108038055b80000a08088f3000bac802a08017f303b088800841b2c8007e053e7c000404926c00600800a3102df84806810dc9c00640803ba70008c4801a09e5c2f00000880a608015292ba7b4806c93f30c00722398b0001a7b6eb400700801e4f00693c800285cc18001c0c7560009e08008bf1f074480161ddaf800c8080ac1b001388801e0802fa5002fbc80222f78b80008029be8003a080024b00fb7c8050080b1b9004f9c80a80801ef7001b8c83e49ab4e40186,
  0x8029e3008afc8018080220f0018fc801e0804f2500f0d8801a080103d00715c80044a754c0018080061f384aa4806608000bf08000df091e6100021f1cb4009408011fb1a582480542398ec00e40801a2d1d520c8002033980004e080017b5acd04820e081adc70002b880900802011000a3880f80ce9c80108082e1c500008880ea02e26400345f6a54005426d6cc004208001df0800371007bc101705542a0001616614c0084093a779000024812e080085100a27081da0800a993cd2ac80180803aa9002b6480640f1f8c0002086aa030001a0801e7a977402d606f74800123f0ff40022080767300051080060808c7b0034ec80364e4f68001a081db790001dc800a07e5d000024a036c00040800edb51e7fc807240602000ae08184490005f48230080dbaf00631c81ae08056d50019688134acf12000ca080e02700258c8006046b00000208041330003ac80046adea400ba,
  0x9fd66c016e4000002b3fdf8c0280c8af000080800377550de080280801d690c97b0801e0800df300132c802a08a840002c080023900e60880880433c8003684b1cc0090094b3a9000024815e0800b9902ae5085680fbc400002532a6c00180a4f8c00060801fe1006a00800606197c0052080059500beb080080813fcd000140801617fa9c003c08041f9021eac806e0800fd3006ac0803008006475bb6208058080025f006d5080240817a370003d881980803d37000a08807a08381d70001fc802e0832867000258800c710850000808011592e25c0800c081c73b00056880e84b7f68001408008a5005b1080040803347044358800c0804fdb0004b080e620b62401680800d1f02975c826a04fea0025c821058003218d49c00f67a32b80034082ec490000f08032099b4df000014800a080085f00b6588012412dac00a42827e40138081652900099480042696dc0048,
  0x80030100da20802838c070000801b100006a01ddcc0044930874005a14359000121d6564004004cb84006212d268003420ee6001dc0803a5b037e3880160800281014ae4800c6c68dc00183536340006cd8c480042020ea40012256a4000140800fd1033ff88042080089f04a9ec8022080076d01a730802c4f7a98001c450240003008000590800061d544a10078207ff0000c73507800020800a3100509c801c080503501c6748096096c30000e0810d3f0050748022027bd000661041cc003208076df000460802a7a044c003c08098dd0039f4802a080836f000a40858c0ce3b800e608432bb000044802408193df0005b48040080043f004b8480262ab3980006080293f0027bc8096060370002808028130c7d4080140a3262d00000880162275a4005a05fa7801c4085ff47000110801e0bb8a4000c,
  0x8c8407000030803c0237d800269253cc002a3f4e0800108ae058011604fb04001608003ad824c408026080015d0505e4804008003e506504c80501a006c00c40a77e40032ae7828000c08025d9002ad087d80800ab524f660800c08019a9204c48800e08686090000348054080a7b1002fd48018083972b000344803c6d6e2c000a11f208003c215e50003c1eb4a800320800277007fdc80b4080026581c6ac805a6b8558000a08002cf0a86e480260800577181168804807f138004c0808f83007ef0807a0800a570031c480367ccfd000280800133057de0801e18e2ec006013fac4002c0801693000cf4801008002ef0371048066080083f303a208078080098900bcd08024080017508001e70bc5c9000e6c4b94000a0800f0b0013c880de01db7400680800833004a14805e080a46900183080020802ae3005f9c80420815f9b000118808202808c04c46e468c01fe,
  0x55a3fc01fe1f6e40005808001d301d49080380894dcf0000e0804608008a5bee7448012261a50003e72cf140022080003db601f0802008000f115e4b080220a94940116080a80b00350080480800859003dd085380800ae7001e00800e0cd60c0060080149900134c8048080f50300130c80060800d2b007cb88016a4dc2400cc0802719019a94801e69dd28001a243b3c00160805bd50003188044080340f03c460822008002810e83e080c208004ff03ef74806008003e55c7d548040028344000608012d1001a70807212b79c000e04a4b00082080199701695c806e08006d3005f30808208064a3000abc804e94a7f000aa0809a8b0005b4806c080155f002654804c03c9cc0030080184d00150c802404eaec00380800371004bec80d003bcac043e080041901da1882f0082cb4f0000c88040026ad8004a1720340016080008b08005b304f30900020802e7f009c4c801c08002e70d80cc8036,
  0x809397000320803008000a308003f504840100825fd4ec010a08008050508a8803a0877a7700011480a860d61401b20809a13003140806c08772cf00005880f0080033708004cf0078f903b4080004f080042d0830e1001c100000dc8a1c8807208034ff01dcdc803e12dee80172080433302d5c480740800305014f3c801e080314b001400800a080274d00a17c80300800dab00255c8078b92074000c1a97e4001e839a7800301cd9580014080753d001240802a08060850009c48004080239509dd9481084dae94024e4636780034080ac4f000870801410ecf8005808000fb08001f3058c09002a0801607032c94803e0805e49005a0880be0800fb3004a3484860800c0b0b32e080081167700090074c90005a080186702b9fc80120803191000a78801269c4c4001802c854000608014bd01fd18803609a90cf00001c80581c2c6c0054203afc001408002ef3456ec800a080094d3a1d4880e608009c716807c802e080039702c97080aa,
  0x80002b05f3d08068082585900076080183c1970000a90e22c004406a1bc003a13656000660802185000fb4804808000c7169524801e08014cb1315988062080011503a0348066c7abe8003a081188100012c80661109e8006cbad560003202950400de6a438000c008002519935008004747438005408000a701ef3080a208056170031bc804e080b82100129081920800fe91054d4803c0800f31010fbc8102081fdd5000090807432b2f801e408131e700042080ce082863d0003c4800c0945f0d0000148018143ddc0088080099b0285b4807208028d50bc41880240ce40000081709f000c008000e5016f308118074f40021e0844621000034800a0800373060ff0801a08030a30050d4802208fcfeb00001880260802975004e5c805e08863e7000030808aaa66f400f028b21c004808019510985a48042a444080072080049d080067f005acd00140800647016e648010080d727007ecc806e,
  0x8002bd0800665005899000c0805897000300806001df4000540805b7900f1c8802607d8fc009a59f568008c0800cb91ba100803c07f3d8007229ce4c004c04cbcc01160803d21065260800a08004810037d4802408c41c9000024805a08002d7007b30800e498c7c001e04b4a8033a08000c5034a4c800229ef00007005292001500ed48001885c57b002080bb62000303216000020159140005408271fd0008f880760806949000a74806604ec600042365484003e10eb60001208007d3429c44801c0841d1d00018c8056d2e558001c6211200056a04d04003c08016330c556480161bcc90000c0800eb90dcbd88026141734001e2bff70001c784e78002a0801d75012c3c8036709f38002c08575b10000e0811a08003cb2985c483881a9f0400564796900120118b70005a2bc84c0286,
  0x802fdb0030488002080bcab000d24801208016bd1575208048080288104d6f0800a080080f8e20cc804408159c0040082aca300015c800e0800d55055b08800c13cf400018a7d130000a328404003c080a7bf00660c80960800481004938805a07c044000e080017f01c4d8807c0804723001110805a0809d3d00e1cc80780282cc0084080042737d25c8026b2a6f80430024af801440801ce1006ed0813a0c3af40024080041b004f3c801612b62800140885da70000a08064091668000e0436540018066824001014afe40036080201d004f808014080076d026ba8803c054fe0005a732ab4012c0801b47121a6c807c0804b0700051c800c080189b0055a4804408109330001e481c25e37980154080a4ff0012f0806208001a50675ac802802a774003c080c98f0026348014089b4e5000064808208004fd0066a8851e2c39a400460804135007ad0800e08228d9001304802e,
  0x8009fd00324081040800dc702714880240813aed0003d0800411a7680060080264b000b2880620804735006b8480fc0922c4001208011f5258868801c08024c5006090802a082deef0001bc811005557c000408039bb0010bc80020706700034026d48004408018371891608094080007109100881b80803c17006f2882dc08077ef000230823a08005e701573480120800fa304ccb880101f2dc800180800a3d1d01d8804a0b1ed4001c125b7400660d9fb0006c074ec8000c0800dd511a060806c0800097080025f04b259001208952ff0000fc803e0800d2105c0f8807608a0c0f00002480920802a9d04d52880300a2e3af00000880e2080055d136854802a0800065253aa0c0080800db7002390800c01e2a8000a2c88b4001413577c00160f97500012080c9e300012c801420ae2c009a18bc7000ba2cb9ec01caab97b800701a2db8004a0801a2d12318484ea20dd80015c,
  0x1f3f00022519b4c002408007091f929c8054a473840002026348001808884a1000088804208ec040306080006502315881680ad89e10000088028083c0cb000138804875b778001e080078b01395c802008013eb0072ac807001c17c002608019c70540e080340536b8018208508490000dc83bac13ac000a0111300001227e0c4002a08014b10036488024080007108004d5026ac100028c87d400161296f0001408001256566f880240802c69007760801c044268002a080017516f74c804a080048b72208080120800727685694800a01c1b80006b6e17c000c08013d5123504803c08000d30239c48026269420004c082f4fd0007c880120bed0400660800281026ec880b401c590033808220c10002008130082c347000360811009a48000720b6bb40028092f8c900000c80140801faf0e147c80161fee880084080026904fe30802a0801a870023f480ae,
  0x816f6f000934802e1fba2000200800d7919226080280800679014550800c0800059770b388074024170001808a109b0000208012050f1400780800f4700166c80aeb78f30004c080016f00b0b880e008618f1000058800408006b91099508098080071f01ee60800c0805315000e088010429a080002021034000446d6f40030080136718cfb4845e0800977081880817e080074f0197dc82300800665025f24800c033a34001005d69c00d208030910058988002080046900b1d4802e080025100b59880aeb1a62c00120803acd000e88804408003350093e080180808c7b000710801c080002f0611e8c086a3198c001e33637000584762800032094fe4002a081bda90006288046726edc00ce08002ef025760813e0815e45000194806a0bc0d0012008052150265b080d2083367d0000e484221300d8009a0827ed7000264804e08000d30146288002081d3770003dc806a080007f08001af421f810008,
  0x63680000427868800781153f8002a373d6400320801c4b096010804208001fda1d59c8012084d4f5000248801e4fbd3c000c18d864000a0800c41001a40802001e380006a6f719401880801583002bac81cc08016a900d9bc81ca08033f100db50810808005651b9fa0814208019790084cc818e0647c0003473807801da08465400480800a7b002cc48008080036d0786dc801008003a9367c2c801808043f100252c8032030850002408017a5002db8801c6c5130000210063c007ec38390000407aa480008080615700cf28808808014750045788018080346d0806588008024298002a0800b93002894809c1898b4001608019cf002a3085e80800b29002520812008000ef08004c1021661000e0348ec005a044c3000720800c89002d34802a050ca8009a08007cd033f8480560800bb717595880a80802807000ab88010bb0d580024080357b0735008002,
  0x9d6b60006e04d9a4001e08006d300c96880ac0800d2d001290828852fda005040800905043c688074091c3000583c570000020803b9b001874803c0801b5900107c801208012b90673a0800c080797300066880160813e8f0002ac801e0816d390002a0800c0343f8001208003df0802a48002090c571000020801e036eec0054d9210c00462239b000360801e4f0087e4805a080a229000210803202e7440094059c04000e080201d0a0918807c1dc730001808018d1000cc08062082e4450009ec804e08049ab043a60801e02caa4003618222800101ef4c8003608007b5005994803c0801f750116c480800622b4002808015412604e4812e0802a4f0296c881a2080a65d00099c80f808c194b00003481aab7f500036c080075508007db002c39002801f33800621fafbc004609e20800360805d41000f84800809afc40040510114005408006470274748032,
  0x2bc790002408000a3022468800a080eab9000324802609bd08000a08012790b31e480a20802ba5001890803808000df023f00804002cb800018c643b00038080032b0d30a0806cb99288002a080177b06e9a4804608e55a700001880120800035064c148080080c1790080fc800ca26acc004208348e900047880180801c27003a58803407581000628364c40448080370300086483c272288800547459d000880824cfb0003c080c608000ad036bc4800c0800511568efc80721a6568000e23246c00a0080064d131f94801a248ae80028084a311000138801e080107b071f1c802c088c9400060a2d9ed0000088058080028708003f500ef59000808756550000288004ad9d300036086ac8b00009c800c0800061069d5c802c3ff2d40010080095f32436c8050080174104ea84809a08003cb03a9e0801208df23d000054806c841c8c00fe08465070002c8801060cf48002c0511f00088,
  0x8001bb0196508014d56a28003608008710bfa8c801e0801dc5000a40806c048ff8000c0224f000460c2694000604b8880060080006b072258801408005ab26fef08054055f18000a07475401500802d0700267c8042080038f017bb081b8029e00008a0800b99097d6c80b4080457f00548c82a00800071033eb48198080227f001264804201be3000100802665002df0802a0d91dc005a5cbff8002a0871ca70000cc8006109488002a15cabc00b627cfe80012080772d000ac480fc019f7c004008005db0041c4804a0804bd9005828804c08004fd00e5808054142cc80164081c0d5000590801008634c90001508060080f7e7002850800e0800a3d03788c805818fcb400de08033fd00049881b60800293020b448492080024b7f37e8812c08001df030240800202941c006c0801fa5004b3480120e254000300807e29006620806a0409a400084b80a40006,
  0x84d49b0000d8801a08005f300547480720409f000066a7aac0040080002916d6ac809c08001af030b4c8068081fba700019c8018080dbcd005b0c801e0b77d000786b9060025805669000420800ae50015d482380de72c0012081a11f000618801e080122907c3bc803c30096c000e0800829016ac880be9c67d400240800bb700f92480b6080038b08bf4880e808010870032b881e8080017544ceb8821008529c100011880520811e730045b4804e080006102aa08801801d748002633f974003a0cad280048222b880038080163d04fd688016080013d0800191027985002c2f51b400cc080442900f3ec8034019e9c0008d152d4006a08123cb0018c080802be2c0036cb02d380004080009d080024101f6e10006040cbc004a08009eb0016c080100e50e0009c082452f000d38800e08123df000fec805a0e6e48000408000590e8110835a067b9c019233bfb80114,
  0x37c53800040807957000270801e040e3c009608004b100574880c00f38b800da0807b35005f8480fc0816cbb0028dc827001baac00280d482c002608000e9472100803001cde0003a08000592eea5c801e08001371bc3f08078062d00005c08a54ff000028813e0800355080046900b495008e08003cb069ff080fe08000b308000bf078755017254d4d000e66ca79c010c0803ebf01cca4803e043b100094080c3ad002ef8801a085217d00005c803c0a07b4004608018370ad1f0802a1156d4001208053b9006a0880480800d13141f18803c0802ab9029c70827601d13c00cc6f56c401800f7dc4009008003357672d48008080058f00f6a4808e08452470000c08012080ef9f00012c802608006492efff0802a08000170b65e4804e0800685011920801008009495af5408006086e7b900003c806e0801e3d0211d88036093972700001c800405b884020008004455038f480f008009d9002e7c80ee1c05780060,
  0x3d9f000400d11900054080047f00391880540a6080001a7ec4f4027a0800097103f0881e80805fe70007a8809a084700b0002f48054080cc23002eec803c08076db00069c801a65b40000e2032d84034808009f76482648098080aaef0033948096080cb090006d0800c08066410222f8800a0819dff00017480081345cc002805fcdc009e0802b7b09cfb8801e080f86f0063ec803408ac1e7000054800cc9737400864f39c000540662c801900804bbb0114488048b9bf9800080522f8007675786c006208008f900a0a880401ffb48000208089ef0003748030080021d02149c808e08012af18fe8880e413476004560800d8b004c7480841667ac002608025cd033be080240807c81000a18803c0bafa000d20800a6f14f1ac800a0a3c980014080074bb788c080660803d6f000f648040086cc40044080450500043c801e080142100467080062b68ec0006,
  0x7a662000220800283786ad480fc08008330a5e4c80360e3448006c0800805025320800808375c1000050800a0801369000ec4801880540400124194d8006e0800f95002294801c3405e400b42cc5a4003008059f500f33c8024081a3570002048014080098569ff74815a9b05c8005c080025700a270812a098c4c004e072780005008000df158260800c7a3e8800163ebb54009ed73a20002208006a300c744801208691d900004880740805c1d0204508144153f0800820803f670063cc808a08019491a1f30833eb95ec400a00800c0b0445d4807808001eb009024800803f6d4006601b3c800cc9d5c5002b808056f3002620800a0f58d4005c0808ca7001d5c80060800f4f02f638805405a520003408003fd0083888054091ac7f0000308048080002b08000d3759cc1006608004b1080089b0041ad006c0ce694001849278c001e08001bb1b1b90808008018e5059e108030,
  0x8023a70b94fc807803addc004a08245c50000b880401fb2e8005c2193400004048138003608000c1080013706dfbd018e03e530012a082ffa700096c85900226fc000c0800fa301a86c801c13db8c00060826b3f000060805c080028101b4b8800a08008e13c846c802c081263b00020c80185a2fcc004c08133d90002dc80328e51d0004008a5f65000030800e09f0dc004201b7300046a1838c01b00800115080011b13527d00141834f40034239f1c00266621c80016080094d020e44800c080bd59000b1c800e08153af0001e880b40805d0500f4a080720e4a64008808000c50f984c816a7640a8012c0800fa124a54080280800e5d004290807a0852871000034810002fd0c0036081bc55000150800205942c00d00800c2f004884805a086de790001088014080156500f7f080120e9b4c00820515b801b20802ff9003ae4825e0805b0f001c4880340800abd0192608020,
  0x801c73032c2c80128fadb80046080007f02a8dc80441d8eec000c32d30401420809deb000288817ca2abb0001e9d7aa40634133d64004e080032b01d9d0800e036224003c0ed844006c02d26c00304e016c00f40800fe901b09c80240800a3d16f6bc800e94aa08000c91328000180c3970000438c5c8000232c2ac004e08025d9001618805208002f502568c80cc29f82c000c0882be900003c800808006fb00507480240826c1b00028c80240292fc00040d9b3c0072081b5ef0017288054063d200024082672b0000a8810e16c104012e080008908000e309d8a1057008058df003c8080600801307008440800c080005308001b10bbc890210087994f0000f8801e0800463005d9480040bd4bc001e0818cc50005888042080120d03243c803e03d108003403fae000b60800bcb00877c8004a78554002a08001672d9c1880666f60840048,
  0x80575f02f9948126080078b003fa88054100001d262f80803e030ac4003608001850277a880460817a1f00009c809c081d081000b9480300800bb9005afc816a11de20011206f45c001e3bcac00452080892d00a45480ea08006d9006e18810808061c9000428809cbe6480002808051250081f08018080241900b1008002081bee700046c80c608006230090d0810208005dbb588bc8028080393d04e87c805a0815c19000168802c2c43d0000618b9ec0016081193f0003a8800c08011a700354080080c00700052080f4990001ec808a08004c716cff8804208217270011048042bdca5002700802d9d03bf7085602368f0001808001f3080020b031ee100460801e6d00246c800c08072550075e4801e1818c00026080dcbd000dcc8072685610006a1168bc00840812347001464800c0801b2504272c80146a07740046039c18007e0802dc5010d1c8020037c94002202485800240864d630001e080f2,
  0x8018eb02de50801c97a7d800d4080208900adf082100870d003a0080a49b002fd08018080468b000540805a080079d14abc4808a08001fd010398807a779e0c0006080807700930880160800581005ae4803e033f500012080ee4f0004e480580800a630256d480680800d4f08b1cc810008a315300003c80e41a5d3401320801a0505b980804e080467904493480080800095035e6c800c1ec604000c0e16ac000a08013ed354150810808010c100df80823604c15c0018080008393e62c80160800a2100241880020b90240024260f4400701f889402d808064f900025483e47b7264000469384c003c080c635008e5c801841699400740800481a3af54802a0816c43002dc88112262c8c00a40802f0900412c8016526e3000ae08023dd0018cc8056333e98001208052c700d1cc8016129be8001808002f90292f880141def60011204ba440020096bcc0004,
  0x8003ad245c3481260801da50ca470800e920b7c000a08000711a55008074023e28000a0810cb70016a483da0817d9700041080fc0a11aa5000008800a08001c9084534807e4e8ef80158d35b4800700800c310038e88038083fb950003988070080259700d0f8801442e6c000665d9124006009c7fc028e081e535001768803a08ad17f0000848002081e431000ce08022052ac4002005210c00040802c87048fb480800800161066664802e08003f150d9d8802c08014710034a0804c08000c50165788042087afef000054807e080004f1cfae880a8080fda90015a881220857ec030c9434d4034010ec6c0012026f5800240811fed0005708038080009502fbc08004080146f03af0880180811f8d0032b88056046d54003a0845b800440254e0003a0801f7b0219cc812808002410bbb7c807e0aa32000d6080091d00306c8012080085300819080780806859000f608026080065b0127dc8072,
  0x3f9340064086e5130001d4805a0c1698000870ee78004037c48805f40a69e0002a08005fb028a64800c082576300048c80020801df5002b10800a08006b900231c804a3b3cc8004208028bd0029748018080279b018bbc8024cbda94006c08029690005cc807e080009d1b92d8803408000e5080080f012b11006608006f7002664800c302db40056030ac0006c0423c8001e06eb9c00220816211000798800808023ad002b488012ab96ec00a20a933001720d6524000e0806ccb0148d0815a08004fd4de82481c40618c4001201b4900036080b43d00a5d4802408005819b9b6480300ba0e5f0000048142080413303cd98808c08040eb01946081680800e3514285080460803a5b01b2c480620801ec701a24080220f48b4002a0800925004e78800808c73cd000038801c0801357064e6080e68398fc0034033f6c003c080422f02ca3c80e608025010065a880240591e00052,
  0x9a79000e402ba3802b603783c03483a50b40096080d73f0037e08012080016f0177b480020804c99000ad8800c0801c2b002e6080541e3d58000c0eb5a000840819f9d002348801c080004f0376e08032080376102f404804027aaf40024033fcc00200805455001f84803a01c200003c0865099000078805a0248c4009808113650006748030080122305e5c4813001998c004a0850a950000b0802e080038b0ecfac8068c46264000a01cfb002fc080002b080008b07df6940a029ac78004408010a332767081ae18f5c4002ab8ffe000322f1344002808004cf0209ac806e08025730006d0801c21c7f8002a0a3f0f300000c8048080319902f7b4803c02be2400440e55dc006c9550c400cc080003b0722b4804e0825cb700006880120803a7900ee34800a1a9eb000204c2e900012080733d000d34804e5d997000341eebc8025a,
  0x82f809000060800e0803aa90017e4807e0818d1f000f08801c0802173137d30801e18e63400502a84ac003415c93c00c808001eb00c2cc81980800557002e9480fc0893a510000ac81c8080239500826480c00527fc002eca12980032080047f00d57c800c93074c0016080e7f1000180801208002ab7fe2ac80180801e4f0019bc801e85c0b00014145568003006c158005808012790985f8801208018d700351c804208006530185d0801208054fd002a0c801e26bd10000c08001c1009a98800808003cb024ad8804601a0dc004e0801877070da080960803d3f00eb1481da080015d01ae8080560625fc01060e9c5800c60800071039864820a2b30380132088d02500006c804801c2b40096080004708002ef072a390014404b600012086cdbb000044800408023ef002ba4803808122b30005cc805aa24390002408019db01208880540804789026720802e44fa2400140290840006,
  0x80094d0017dc80480852d5900003c801408025e10ddc84804632a7f8006e2f44dc00e407c99c02220692c000060c739400640800259291954803e0a3f7e300001081ba0b8f5c003006b04c0030d73124009817684c004208016ed007a68800c0800083080018d01f1310046396444008606ca5800061a8dbc014e052950032608082450009ec805424934c001c080006b03549c80062927b8000c080002508000e90875a1002a0aa46c0038a9a684000a080028d0ca608800217e42c0076080051b12bd78804808006ad0027d881a403a5c002660801f4b04037c8030087ae3f0000a4800606ffe8007008004690043f880c0080ab5b0012d88098457ee80012094c1c00dc08254c900017480120815cf1001068801e02583c009809c1d6b00001c821036e174007607ba80008c191ff8001635334c000e11c1e000a0,
  0x80016f0905d08038037360023a0643b4007803c2ec0270519eb4001049bd7400200801f3900fe9c80646382ec0002080170914525080280800925005e2080442226f80004080109308c5b080541a3f5800020819b0b0000dc801c08051230142d4800c0808281003cb4800c0801c3d0066cc8024080010f12bff480ae0909a8007e08016cf00d9a4810e028d4001620800359074f3480f60802683000bd08140088d9000060800de702a4ac800a02775000140802773012ad8806a3d980c017622a48803104b44b8003205be44001e36df2800a207b4940046080011508001cf00fca90018080026900b418801808006f10030a880321000029be11c4804208052190010d080060812079001edc800a058e30003208007733c977c804e08015170cd6f0809a9de564010a02897800220801b05002d5480f2080011b08003ad00ff21004c7c4fe8000208003fb15703c804c,
  0x8ad25b0000748060080009d2d0724800a198168002c0871a0004803d010002e0933b4019423c68c003c64f954000a080010d08001e70789c1003608cc599000054800e080bd9d002b88802811a858000208687af0000c4803a1409700044084f5d9000118805204098c0060080341300d53c80540800493022c5c80020801529003898801e035aec009a0800e9b067cf88110d63e68037c0fecd000c80f6740000c052fe8009a08001f30824ac830c0800ef913a52c80c21d72380024123f50001816f3600024c96dd800ba01a95c007e0da458001c07173000500aee300004029e080044db844000a009b280000c08011a14036388042083291700015c800608000a7144e58800808076330005188064080037738d900801253e0bc013408080cb0059d4808e5112d803fe07639c0034218ae40012,
  0x26f54007008038a7001be4802a11e6980002624d04003a08001b7453750802411257800062689ec0038034ae4001e0800851010810802a080070986431480ca05bae8006008001e70150188018088a19d00013880bc08496cd00044080e4044ae800c091a248001208019b10170fc803a0800c91003420809c08000c17f63388026080ba790054448088257e44023c0800101036e84802208071590004508032031334000608211bd0006e08028025530003008006c5036450801a032584000a051be8001e0800eb9002cdc8026311120001c08010c900769880540801981023340803006e9a000f0080dff100390081102d7ea000360804325009af4804608016b50049c8804a0802485004c3c8132590e10021c0804ccd00120880d6080020917367c837a0804fa902a278804c0800eed024480802401d3280024a21a70003009e1f0002a01fc5c0098,
  0x2f982400040b865c00062d0d20001e0800d5502277c80540897c3d00006c806c08017d51ae9a4802058c574000a10000294bea30801a0801c4b10985c8004039ffc003c17f49c00428f2de8004e0aec6c00ae080119b08712084ca0dd314013808010af0588f480a0080003b157b9cc0121ad828002008001c97759e8805208001a307140c803008013eb0097a48032093fd00004080042d006c78809e18f124004e0703f000187405c0006408022e1000d08801a5ce7d4003008176f500027480a6080cd67001ed8810801aef8010e1c428c0002080535d001108800c08004a9003530801008005030122d0801a0fe03c004208ade61000028826e0800b2d3a7a6c801a080127d0030f8800c02021000180802eb700e4e080780a65ee5000010828eaae96403900ce194003408000df01a58c805a8cab28006067b5b8003608001d30800517019e6d0038,
  0x481114001e081cc8b000dd0807008003a90f1050800e0800c0731030c802a0800aa90179808022404364001e1f8300006c080bbb1000198812e080157f032984805821e93400bc035df4008a0801999000fb081ae59ae9401b068ae34037a0800115014d2080120800e710054d4804601f35000320224ec002494561c0006083154100048880b8080139129788880a408008210ad8c08018080a837003d30802a08004a903976c8004086412900009c805401f68c0026080189b08e94080521eb994000808019db01de3480223f3468003c43bb70007e081c91f0001a4802a080009d0685808026080170f000dfc803ad34f4000de08017330b1c9c811008060f500045480fca636e4002e1000071080008b02dc3102ba083f46900007c814a02ab68004c0805293011970805a48c96c01ca0801c4500abc880c008276fb000ae8805e0800a310805448002080083f010e28801c0e9df0003e,
  0xacc08c002408206950001748068087e0e300002c8010023874001a080023360490080180800ed1017290802e3d6dc40006080085900610880262a044c000c462cec000a0800c07005550808a94e564009c6c4f8c004a6efe30007c75b148001e8d33b402061180f002760801c2d0081c481ce08002bda34438801c08005a711e3b0802c1ed898004c08000472fbf20804e0a518af00000c808c027a3c00ca08004cf1ec918805a080025907b3cc8032160e4000360806e29000a0c80580cdac4000230cd60003c3f3ed8001c0800c2f4dc370805c06ff5800220800445036f5480740866f4100007c804019db5c02540848c1d000074807c061d94002a08e0bf100007882960805d1300036480ee146e5000d4082261b000068800a08004bd035754806e01c5b8002a761924005e69c1c801681febe8001a1f4e04006c,
  0xcd5e800240800f4d0032c0805406b8e8004208078850008e48046080a387007e4880240800eb11296c080e06dd180000a0801087002a5480360800025080004914b501000208001d304487c80662439d000300800833035cf081fe27761c01540800be91efa14803c1e7ecc021c0800a5705f94c81340801445013ce480a634f7b8008a0445a4013e0513d800c6044424003802e024001220e498002407f010000408027770005e88044080bc83000140801e02eb9400480812c490007cc801e03cf98004c2fd4e000060817ba300009c80c6027dc800a27ac7b400081faf4400840800c2f00496c8064082b4570000fc81288f6984012a6c024001c412e0a800302c6eb80078045488004c06069000320813297003be482560807fc300354082420807ca3000244801808276f700090480540230d4006a0be8f00012,
  0xb95e0003208270710002a48036080092300233081ae0803d7901c77c8044080071f2a531480120803a870329988042910ad4004008008ef0df7ac837424d3f40226054750000208491ed00007c80100861cc30001a4802c0800251058054803a53ac600056028d74005a08028db00f400805208046090005dc800802d6440018080eccf00040c801c08005ab46c56c805012c6f40048cedf14002a475820002e042b94001e0800a1f01c36880a40b6380008a04718c004c0807f4b013dac80480800097980db4828e03c3a80042080307106a914805c0800bdd00137c806c08005db08ab24803408002ef57492c801e080096b0057f08026080a8a9000154804608068c50008e8817401f470009608b806d00005480f008210f1000dec82ae06b1f8009a080247900b1cc8002080080f067f3080300f4090001c080134500b5688090d52fb8000e36c7f40054080077900541c8006,
  0x803c1706b0b085760dc4ec003a04fc50000c08006d9003b88801ebc78ac00fe502280004232b93c000408004690a99bc801202c490005a080036d00b364802a0ab2280024081012f000780803c08007db0bce088030080038b370f38803e080013d01714c803a08001c170c668800c0578a0002c08005116cf658800a0800377009fe4801808290930000cc804a2bc5d0004e08e9e01000014801e02e1a8004608021c70f7bfc802008007b500425c80120a6dd80046080876b0004ec814c8dc064004c051a5c047a193e18025842d7e80024080025906bd00805008013270b4e608072328ef4002208b6dd3000018800234e70c003608000f1080026b00fe49003c081399f0004d0801c0801d99019e1880ec3d90400040a75140008c7a8198006c08038c50007308052080554f02b6a4806e080a5e90009508078080045d0f77e08058937290008c053a98001c,
  0x88e8400d2080008b08003290c264100b00b40a0014208017c9001e24816a0b6ee8001c0819f00008080116f00d840801e080bd19000f14802808e38d300003c805a080006d6d9200804a081c8fd000214812a01e1c80396080098f066b34811a101dd80014028f10000c341b5800640312f000140800a4914fd3880280261480024080042d0388b0800e4e14bc0036082c5cf00099880101646e8001a080563f00152c802a06ac40000c0800c77361b08803608010a301ff9480780801cf302996c80a60fcc00001e09838a1000024817a0804f2502487080b0080205f000cb0828e08062a500632c800608029ab00fab880522278ec006e08004490854f880700801f970021a8806608e7d7f000024805608001d3504010801e07826c0046082520d0008e880181111080042092432b00003c8002086a2fb000070803a0801d23038e148012080c253000cd8800ca5a8c00050080004708000e333b2610138,
  0x80cbe9000160811208011ab251574816408012c1003fec82f83d205400ba1acaf00008033bc00070080041b08005650095a1000647f1e40032080118128271080fa6e7c9c00680230e4000a0e7c78006803a018002a0805c87001f54805e0800c11007de8800e0895d2300005c802408095b900e41c819e35a8c800d808028f7006358801c08010c110bdb0802a0800581004eb4809008b49bb000054801e0801d4b02eb00800252a404005e0805cbd005940801408041ef008f7881122659d400b6021b380306206c6c006429fe2c00381c31bc0034216cb4000819c10c016c06e78401ca09794d90000208028030f30010208000a708003d102ee3d000e2f71d0004c081a4b300043880b428875000c808006bb0024e0807808007270b3470802808003c702922080680805107007ab08010080003d043e90801e0800269037884807a0800e3508fb00801e0807c19001a848070,
  0x81bc350001d8807833c9c8016008025190052f883fe1b5e8400b40f4e9401a22576a0002c0801ea10ee11880040835eeb0000c0801a080038b01213480d64e52e00006087ffc001208304af000570801a082c13b000bec8018068bcc0034080035b2daa04803208017c91acf80803a116724002006a8bc0028080fa4300018c8042080003d080015b2cf9e9003c061080002a0800b03003c24806204c0b80064051ae00044025d180354080c57700131083d81c67c000d80805f350025d0801608001a30386dc8032117580002802547000440ff89800ac08000358e83908012080f3af00012c803e080587b002630813c04a2f800a2080025f08005fb006c0d002c5081a40018080144d00db2c804c04cf440012020430000c08003130653e8801a5335cc00480384f401420846ec100045080267f37d4001008005511b0e1c8066081e15100007880bc,
  0x3d5af400820800013185f10821008162a900021080020807dcb00a654801e083f959000050800a08054190209048008019ae400249ddc3c0010d05b4c000808019a9007bec800a080001f1003e080320801da5031afc80700802a1304518c824608082490005d0803e080198105bb2c841a080406d0003a0803008022bd010ac0802a05d164005a08e9780028085b00f0000a8806e08012cd006754800408007cf025fec80cc080052faabc448002080de6100549880288099580114124530009eb47b7c008408091f90006a4802a08220030004a880645cadb0001e0360540092a3fab000540802c2f00798880120800d8510d77c800473af4c003c0801a35031cec80140c787400240b165c000431d52c0018080037301551c800e08144350024a0800a083dd5900006c8012080411102df78802c034c9000247d37280030163178006665674c000c08046df025c848006,
  0x802a9d0a6da080604dca60008004eb200064080095f4834088032649774001004023c00c608ec68001208003df0267b4807204af40013a08098c3007b14812636fb8004800800455014d80829239747c00200b6734000408000492b96a4801808365890005f4806c036f24006c080169f00b2448002080230b0e3170801e08000c10878d4801e080501b012ea8800a0801a7b04329c802a83c49000140800371004048804c036270000c08001990182b880480802969000c18803c080ff65002f7081d62873e4005808007f70acfbc80180805c09000aa48008083dd9f0000bc81240211a4002c14ff84000c01ac5c01905cc5ec00ae086a3c700006080080802335000890803c084ed4b0002d88088080226705a0a883200800aed002018807c0ed0f000aa548ca40016080025f08003b902241100360824d91000174803e0800557003548801e0801d4b0bf644801e085070001e,
  0x100000d08000658cd3f5400a092d6000020c061c002e0801bbf10ecc08054755e38003c0803df303672080020835a49000484809008044bf00ab8c80180804e0b0009048010b9f214003e0801eef0afe10801c31c548001a0800dc90018ac8024080092303b90c80460800aab060810806608000c701c6bc8002037ea0005a0241ac003c0fba34001c499c8c0002080a7650079e88046080154100c96c80080e9cec003c722794000c1b30a4002e0800e6b15cb1080a4117488023439cc80020a0580ac003409b46c0062081d93f000140839c080136d0091a8810e0806c7d00041c80fa08131a1002b68805072c02800180bfeb800040518a0001a02de4400ac08003fb0106bc802a080f6ad0006c0800c08000c703325880180831c910004c8803c08006170fb5808006074fc400ae095b4f7000018800e0862ebb00005c801010f61400180447840066,
  0x14ce14006e080059503ab68805e08ed68b00006c801a3e47b8000c080033b2a08f0800a080100f018e3480081ce0140046080c99700024080865e6dbc001c97368c0044046694001608004d5015e2880180804109001b78809c0802c4101f4a082be0aa574001214c940005c03c6e80498080257300816880d2080110b001f0c80400825d7b0000e4801208004bd02c3d0803204a95c000a08017950160f8806212e7ac002a2c0b00000a9684e4001e08005b300f4b0807aa66ba4001e080677901b98080880800071077a30803e0800905003fd4807635a6480002080c433000e2480306f51f400483a8784005e01a988006c09318000981fe6b000dca237c800f80f176800100fd39800600802d9d0006d8801e080033d04427480d208006fd8b3b18871a08001a51702ec800808075070013c4802a0816a410000d080303b28b0001e,
  0x80afcf00024480ca03ead800b60808041014d9480f40741cc055a21bb6000460834e8f0000fc804803b484006208001df010a808046085306f0001bc8090083a321000324808c39d504005202f1d8001a02326c000404c0740008080116304ddac801c3e1b4c0026081c463001c7880040803a6d000540800207d8b40010080092f00198c80300800fef00306c80860801cf300911080160800161031fbc801a08004b1003e30805401d27800f60605cc007c0688d40036080177700f768802a0ad30400d4080118d002d04866603fa7001f606da7c002a08000478e49d0800e14bc4c0052080006d08001df079b310048080092b4e1800806e080577d0004dc8076b85b28001427cef0001c08001916036a88002081d9c3000334804e0805deb01b398800a36e2bc000c6ce7240002483d1800460807a59001cbc800808000ef018c04801c3c753c00f0,
  0x8819c002a0800167029eb8801c080081500420080d4089f48005a7bdf84004c0801a4d0eaa7480a40409e4002403f3f4005a0373e800520210e40074080fbe3001d6c802e022aa0009682a37c000e0800e09007b288046080076d0237fc8006080059f03b7008090080428301fe6080ce08028db04bcf4806a9cdbf0008004e85001d8af62c001b208266e30007ac8376080040f08d63080de9243540050cf775c00100801837002a0c800208049e503c050804808031730482e0800c0805bb100dcb88004084ff1300024080ce02853400360857ef5000298801008000b303436880620cd46c001e073c18009c08004190076a0800c0d4af8002a10d53c001c08006df0d956c806c08022310008c4803c0251dc0056085aa21000040801c0800a39006528800608655c0020083d50700008c80280802fcf01d8448012080013d0800683013e7900860802875006efc8120,
  0x800737bfe504809a08011fb0031e0809c045f48000c79bd50003608299c9000264805a0862c4d000090800608001e701692c802a08008cb009690808c279e98000653153c0034365f4c006608004a3031a58800c9f01e0009c0803c17012f4880623699a400c00807c810011e480e4a6a9d401da33f5f803fc08004bd0031f08240413cb0000610ad7c00041cfe0c000603add0001850bce00048080034708bdd080720800133038b7480780802e01017fdc80181328dc006608002dd06ea00801e0810345000a148048080012509e964801e0800119080016f04ab990020d7fcd80076020fac003e20e7f0001813efe0003401bdc8004808f46ed0000488074c844400118740fd0002c20df98007e0813f0d0032e4802208005b3038e98802408000597cac70800e087cba900007480100bfb7400860801357001228817210f6ec053c,
  0xc3971500000483c009466c00ae0de3e8001644520c00360801c4b001f508060080eae50018908006080064702e2fc8036025098001a6ac46c00040800fa10447fc804401fa14007056765404320803209001530811a0800b7b2db61c8020329f5c0012080110b0015b8801609474c001e0800115084e108008080094319834080660bb1ec0028080080502f61c8110082894b00019c805e08004cf003fa881be070d9c0198088f2db0000c48028c5ba1c003801c31c001608051a3003930800e01a6cc003c120cd40030080095f011cfc801c085f30300003c800208f780001c08031b1004c68800e080079d3a2f9481140800d8b00132482280808ee70001fc8364082ee5b00030c800c080df3700180c802a08019db03b2808008080055d0029f0802a06f9ac002e0b70c00012145d4c006008032b3007c2c802c08029d70089d480521a90a000081c65d0001e,
  0x800aed04814c802e080003b080009d0858c1008408003b300aa28819a0801df90b930c820808015c1000dd4802c0800b5100b8848028080346d000aec803012d9d400380800a8500203c814e0803865002d60805c2c6768004c080037101b3f080540800443075138816e080194903b8bc802a0802f110017b88002066c8c00061786a8004008002d70607f880080800e8f004d3880fa081a1f100162c802a0939f000741c8ec800dc08000c5015630800e0d342c0046055c98006831b1e80010144048001206f11400300805b2b02d1a48392368bd000dc0c9cd801dc08008ef10bd0081f205722c002e0800233080065b00d741001802f070000e0bf6a6100000480c46495cc005a0802159003828801e08321c50001448032080e6cb0057e88036051c8c00100800eed00129c803eb68c30005e4b4dac000e33ee18000a080551b033dbc800e09ba5e3000008800a0807bc7000b648038,
  0xc9f42000120800a6707ad0c80a2317028000e044c8400e20332b801220806947002da481f2d4b55002500800101080022300f5710060144510001408131b3000938801e08054e90091b4801608001f70579c08042080060708de9480741b9d3c018c5bcf8400220800509080081500433900ba112e840080124324000a3a743000ae0802ae300939c80920822c5b000b50800a08024d701b1bc80329dc7f80052063f24003e133ad8017a0800acf0781cc819e3bcd98020ea60dc4001808009fd10f1f480c828b6a4010022df9400140349cc00120808baf001700802208002d70800581009925001e0803ee1055f8080149cb51800120c66ec010225045002021353840062081160300386880220585b4001a291e900094066978024e0800ab51cd23c80220966957000018800c1c0fb000600800623014190801408003470298d88066,
  0x35634002a0808ff9008238800e0844ba5000044806408003e557b6f4804a0805c2f0047b0802408001c104e7b88004083a939000540800603d9ec004a028ca0008e06dfa40054080933d0050ac80140802e57000b84803408001070111fc805408035c3002ba48012080092302c580806002f3400048080019102661080480802d6505ef20801408024cd0173d8806a023b8c001a331970010c043de800503d9598033608124450004fc801008000e919349484da0804f870013688002080f99d000904803a198300000c080bb090086b88074033e00000c03984800a808017cb1e2af880340b553000246e4d6800862186ec001633bf7000140216c8004c07a490005a080476f00558c805008007452279148076080187700123080ec080062b002cf8800408001610ada9080065c71ec000e1e11d80040a13058001a7c538c003c2a8ad4002e,
  0x800cc7004f74805c8a317c0078080017501c27480242f9ecc003c22556c001001c4640008dc13840048d5664c00e4074e0c000c04403c0046031a280008abc158003c7e142000a6086b5150000cc81cece7c7803f2042004000408078d900090c806e025ab0000a27a2b4004e0800949002700802a080363500528c8014123d84004e080103925d6d8803003a6d800121c7264000c080059f0aa62c80dc028bcc00b60bf468001c116610001408894890000c880369e7acc004208034a500caa880940801cc91351b080180800185a63c808014081e3a9000fb88024d49890007e51314c003c30e4dc029802331c002431ba2c0056a96078012a02193c0086083f46f0000f881985a53480384075ee000d6080089b00bf4c8012081fcff001230801e080010d493cec803c,
  0x800b57005a04800c080169700427c8030089394100002c806a07bc180104146da00484080041b0037c8802c0804ab10031c08054080016f05e40880d60800355016e24801408699ad00005c801c08003b9031434809e080f50009c03f238005408009710042b0802a04220c002a080009d0800185193bf9001cc06930001e457dc400ea728a0000080814c6f002e30811806bdc000502bdf20001659e65c005409037e1000054801e0801f9703f09080668eb26403b408051790003e4836263c96800107c2888000c08001b10846608080080055d008a20803c38687800280806fcd00a578805c080454900d5a0801c96d9f8001448000028a567ec03473d20800300e49a800b40800dbd2e6ad0802c0800b6f020ea8800608009f501d07480280800e5936926480a2083f1210000d8805008009e3004be8802878544801740b340000080b25d0003405da080006,
  0x57ad4040e15543000b00800841052b5080a6076f140038093ef970000148046080483d0152e8801e0800c9d0efc04800808023bf0fcdac8234080016f0114dc802a08005090035e0809405f6580074083a63f0004f0805208009eb426d1480140810bb3002e0480520800a97149be080308a2280007808009ad24a950800c0814aa900091880660229bc005a1bc4380074032d70010808000df01dc0081a4080a057000428837008011a5188f28801a080013700e5c4806c22a77400220acd8800300800f670119b880180800059064c6880a808006fb6c27d88038037628002a02bb74007c9f228c0008088bd77000044804e080016100a640803408011050010c8815001ef48000e054aac004e4af380003061a32001120804e1900041481d609be4e500001080300801c2b081a108070085590001a87be24006a14e6f800060800fd10040ec803c080004f4b846c8008,
  0x12058c002808006bb59816480544a87040060080510d0017dc80080c6d29d00000480880801471057a14801e080102500c330801a095c0f100001c8054021ae4001002fbbc001e0800ac12685488018080115f028ba8803cd2a4d000540801b310037688026080004908000c705440d00363f06d00178b0220000a208001a51664dc81d40801c4b02bd04803ec375e8024c08002d7053c008028080001f08001c10ba9f1004837e5a00060080022d00e9a0811c08002f9007448810c019f50008a0800359036bac8032080148d1ce1b880468b302c00060800a7f4a640080380809cd9002cb08048260300002a0b92e0100000481b60800fd1465040806c15c95802100800cf72ac158800a082245d000324803c03003c00500883b400060b7cb00022080002f293fdc801e7b35d00036312d4400060800b6500bbc8800c08006490d20008018080813100ae308032080692900ecd4803a0806d4f009ac88066,
  0x81235b00015c8002046af0005e080035905cab48024080146b0010a4806808001cf0084f4800a0838cd7000048801208004bd00717c800208000e308002cf023c01013608d91ef000054803c24af7400540273cc0048080c1cd0008ac802a0802c870182d080b408000a307e64880600800b7b01a8f8807408000b301f780810208009fd03df248064080051bbf1dbc810a3ca520008e0800bb916d514821e0cc698031c0813b8f0004508054080032b566d18809e080a4630002bc80540802b4f000bb48072080003518f6e0800c2caf8800180804bdf012f088088080024b0270d8800c02007000020e497c007e08092ad0086b080280800043080004906c661002c08040df000548800a0803b03013cbc80240801f1b007ecc803c034cec0012172d1000a408c55e1000038809c4e3070048c08174290002c8804c883260004208021e90469a4805a0806cf5000c1880560805e6900a49c807008006d9080073700381d00260800de50064f08018080014b01ee2082ee,
  0xda074005208030fb0009d8801208031c3001074800c080377500099c80180817e25000264803208032a70064888040023a48001808000a702dfd8804eb61174000c080349100066c8048083a03300027c80f808009f5028bc4800a080d4050077d0806c080035ba45128801815c5280072034dc4041c11a5e4005a080152b006dd8805408001f30698f080300800ce302375080a604c404000e89e8080010864768002a357ce4002c4145a4003c080060700717480a8080e545000184801cd6b8ac001e0800e17016800803c5200080018b9e1e8008a08141b9000abc807808d3eb300006c81820800251025790800c0801a21003458800a93f3b40018080078b07a28c805408811970000e4800c08000fb080011b4017e500fed8fb180234024c1001b0080044300a910824c09bf5a100000880488172e801d402caa0001008002e7043980800608015cd07946480200517cc0010,
  0x801a230c2424800c752814002608006d90061f080169668940032175a00001c0816853000888807e020d540002071638007c7abbf004200800101027150802a080125f0616bc805a0c3048001a0801f850013dc802409c2ec00460d9680005a08177df0001448072177d08008609ec0c036c0800fb50c773c80ac080029517361c80863e4820000438a1680020080026b0c26c8800c7d4d40004c0801ad7012c48804208329a5000144802404a22c000e100003b8c6740801c2453b8000227d45c0046080e2ff006528806008006790265988036080042700a83c804e0800a57102b70801a080028d2ee3bc809a024b88003e09532c01620800fa72857d8825e66a0cc004c080eed50015cc801208005d10d55d0800ca9ea980014080089f0109f0800a07254c0012964428002409455bf00003080240800af3019cf880121cf3740014,
  0x80024b026f44809c2b945400ca080668b0045c080420803071029214805408024f500168c802008038d7053684800a5379c001f84988d0010e67f6bc009c0804723005d6c8014080371b04da5c809401fa340032157ca8038e1b2a540084081bb09000aa48062080026b05cc2080060ed67400a20ccd30007c657018013e0803a270022a4803c100003b543b4c805a08006f1002eb08008238a200018080065b022a9080240807d9f00566880180801b6b06f12880f00800061110818809c0802add019fa082da0802cb3017bec80441ff594001001e68400180595d400240802ea3012c2480440901540048080048b08004ff0065ed00540800fd100164c80d2080a32100017880de08dae9d00001481ec0802c0f02ab6c80060f0598006008192e5002408800a0809631007d7c811408167270015cc8048080013dacbccc80d208f5f63000018801408006b906c8b080160802d4901221c804e08024af0053b8805a,
  0x8669d3000144801ac62978001601bd8c0156080478702acc081ec080024b02467880b026b08800540f3260000608052450045c4802808021c1000a8c8072060060003c080494500121881a443fce001260ab8d4f00000c82b20801ef700b790800e08013c300374c801c13f704001808000df8b0d3480502e438c003008a949b000074800601df20001ed4087c011a08002230d56b0802a080152500827c802e08009430828008072092e03300000c808437e60c00f07a4e04003c0809c01000324815808019ed007f248124080002b129ef4802a080017b2b0650801406a8680012b3859400368657c8007e10520c000a0800f4300796881ca0463240070a896fc006801e134009a0800a49003f3080fe080526100090481840800e5730087c802a0800e27004f6880ec0825807000100801007fce0003031008000384d1370002408104a1002098801e,
  0x803e57043194800c087f72100003c80c6080127d009eb8806e0fddd400400dba140084080a39700027c83921fb010014208002511c2bf481f8081016b0002ac8006080023913ab508048189ea00044036f8800301555d80006879c5c009008027c50007fc8022226368003ec47ef4007208062d500cb38809a082e41b000054807408aa8190000448048092e3890000148018080006b08000e9055b650040282bdc004a080030108004550066990136350d24034a387e480046094adc00061fc020001408007c3003548802a08090b90005fc801008006850a1934800e06fb9800881b1a8800200808ba30002f8805e08db7c100005480bc090aac020408003350185cc805e080007fb8a9a080980bfcb0002e080082700972c8026c27818002a65e51400d2041d700022080018d0096e4804401af5c004205408000520801d7100648c801e01a9a0002a,
  0x2997a400ba01c4d802e20800935031ab48012106490001808011d1003b0080240f15b800823bccac008c066fbc000408016cf0009e48096080010f069f18804202e554000208002f97e65208028080009708001512c0a31003c235128001208eeb5300003c812c0800a49077934801808182e1000c9c804a0800eef0662a8802a0a085c003c0803541034e0480221958280038080422f000898804608116ad00470480142f6624005a0800281015e5080308fb610027009ff7001243b00b8001ea3be6400362ee54000b40691f8011011f87801cc2128200104815df8001608002bd086a6c805c0214c4001804cdcc0010035e2c00540804ccd01fd1c81100802681000dfc803a492318003e0800185016ea4801cb8bc9c001408055b7001294804208000ad04e3088010454ae8003c01e0f000502b7050003a,
  0x8887cb0000508004095c85f000018802408025d90619e0800e0419e40042b7fe800070080289f01e2a080b00821c0004c0800b3f022ed880140829a71000080803c08008e12dba38804208009ef0141a481de08022ed033048805a0817fa5000204807443f54c00880800ac1002364801e162f60000c84c438002007e508006c0a58a1b000010808e08004190165cc803801dca400160802cff001878812e0800185080018d03565501c008e6531000054809ec8abe0014e08001eb00e004809608001392e354880541b3330006808011c3007e208060080f4210002e0806a08008510077648026028c4000ba0f899c00fc52df3c00049693cc00600800b6f1ff4dc80120808eb1004e78801a18a70c00280806a8d00d7ac815c43f44c039608001b108ca00800e7f417c002281fde00074080aa8d00948880100803fd3000438800e0803e0501720c80600800e2f008944800a05fa78018e,
  0x2b4bfc009a086b80002408000c7284da880121bac44000eac03b8000c019de00012cf1e14001608640a9000030815eb032e400fa39a0200008080a4ef00b170807605b2fc004e25945800143b9c60003c080cc43000268803c0805fe7002e3080780806a2b0025408024080121f08832880540805f33000670828033c5100018080016f02646082600800c5f0019a0801c0801b4101fc08801e085b07b00009c8038878f6c007c4ecffc00181cd4840020080042d3e974c80f408991c300002480180801ecb088ddc8044081dc4b00134c8034080002f080003bcd4cc5007408090e900728c807008030e50005648032080037300ffa083a008006c50130e0801a08013f90621a480100f8e44002608005cb03af00805ab3555c00060806b9f0056c08004068f58009208003dfa69d74806a080002b080008313fec100628b6edc0034080023b14eefc800e031d48013008002ef01c1b88494,
  0x800ae502266082b208002230244fc82ac083af0d00004c83900802f4106884c80186d9004002e0223980018142d58003c0892339000030802a080001718b334800c08509f5000174802a22323000184cd5e0001a7fbd3c00048474c400660803d1b006d38801e08006c509a7f4801204bb88007408005fb0a7cf0805e158db40014313124000c08136130003d4807c2ea4fc007e08033250050a080e60745cc023e0eef3802361e521c0148080fff1001a4c8218080359901960c8054081a8d90000948052080010d037320803205a3d4000c0392a4000a1bcf9000140b274800f0400028007608011272f12dc800e0b3c800040080022300a80080680803a8706f2b08028080ed6b004aa0800c100968000e849bcc0016190c80013a27e2cc006c0987040064080597b0041f483c60800833053820825e080092b3b44148038,
  0x8107db0003848044050f540022036a0800420815aab00075c801ac7c5200054294e98001808005cb0110988006080010d00df64c0245233640012360e90005208206710000cc802c08e011700001c801e080011b080029300d259006008005090335d8803a08003b307e624801a080df010034f0806603f8cc01805662940006281ba8007004c48801981e26e802d00805c0500421882f608071630050a4808e0a4e20000e5a37840082080003d0474c0804e0899c8900009c8020080166f05366c800461a15400540800133080020b0e523d001208009c798a210801e04554c0012b802300042326f4c000608051d3001fe080e624bd640018093128100002c805444ccec0040081ac0b0000fc80140802359005e3c804252225000100800869d53b708080080085f004250802a080bd610033348082081fb9100010880080aa67570000088006080062f03700c804826422400c6,
  0x81312900059c800a08024f7016950800636f414000c06165c008a045078001e0800dc9006894803687e91000121132bc003008278b90007a48024080091d2268b48054025a0400d4096d3fb0000148004080251900230480060800683d4b5c080c80787d0007808005d500c94080dc08075b900cfa883780eed28044c08000b301a98080ac0802afb005f28803e22222c001208f957500002880ca4c185c001208001d3009510800e0e573c002e0ce658002608126d7000f94806634d8c0001c6524880050072b6800041253a00032080138b072674806411820c001412d9cc009c0800c5f0c995c802e0862c09000048800801b24800162c0f040036080d28b0036f0800208016ed0449e480e80800bc3048354802657f710003428cab802040cccc005041a059801b608017a510b0e4800808226bd00007c80a608003770150308006,
  0x9aaa401800801a8706b5ac809c080b5a3000a04815c17fb34011e7f098003ba063264003c4edb0c0002058f10001c080018d0123a8800896aac8002a08ba90b00005c806008003350185148006789368000a03fdec0078026184003608005cb14d0a8801e0800b890345cc80240800ac1001b3c80620803701057cd0812a04248c012c080003d08005a70a887d00e4081eb6b0005948042081744f0004f8801e08620410000248008088beb500005c801c08015c506794480e014e6e40054360dfc00fa0800af3001b4880145d37d0008408002812b9eb8801e081c17b001004808e8f95b00116086a571000154859a0819f330001708030081da0d0001f0800a08008c370acac812c08018b306b13c80081cc744000c080195b002cb48012080103908bcb8800c194f80002a0b95e4001c6249b40048223e84001e9e9b680018025608000208009772e28548048,
  0x8000972c8f6480f60d68c8001e0fe32c0016080006b080008b109f510014203ed80016080015b01c2cc807808016750051b4800608026c3000ba0800c2947f80018080092f1d113880a808005db004788800c87e9d0003611121c003e080025f3ad06880285bc908003c0802d61016bc080d408002f90189588052080f115002c34800e0817603000d18804008c71b3000048802408007cf0158d08104080035b6d71b880d611d0cc02c4083649f0002948062080017f01e970800c080283d061dc8805e057d4400182d39240020022cf400b40800a67026674805ac381100058080034712360080d80800af10e445081e654fccc0108080001315cfb4801a08001bb3562408022080111500795c800e65cea00006083eaf500029c80120801a2321f0508028080236b00af208012ceacfc0002080315d001b98808a16489c00460800233098d7880020197d4000c0846efd00004c8108b2fd3c0060,
  0x80726700d540810c080034708003a901213901e20b24ec001c1430ac00360800bfb3050408060080008932a780808409201e5000018802408151bd000150803803e3c0002208032f9046344803208002f526165880640805c33001290816e28fa940030080008908002d703f025001408173710002cc8048080177b026cfc805a554878002408020ef04696080d2080078b0103248130083269300024c800e0800371748f40802a0802c23063b3c80300800d6961df0c82aa1f411802820804609000ad48014080062b12999480469a63800038d5c770000a5f529c00020801ea1002a58806c080015d00d2e0802e0833d3900081c80509f59b4007602a2e8009e3726d4003a08008693fb11880480800e590010688012081c645001884801e497c88001a086de4100007c80540e52ac002a05e62800c049e93803661d488c03f40a1a2ad00000c800e086cf370000b8804008025bd003528809808064150055488012,
  0x58eda00078080184304367080280802923008520808008260f30000e08006080151f01870c80220800449006c90801e080029502600480d20d4370029001b8300060080592100073080760800301080044f01283504a008130d900023c808e0800049346c988060080388f0083b8801e0804f67003da480142f795c001609b62fb000018806e0c01167000004801208091bb0028788028080013908002a1028de9008c080277f078230805a051fa40046620430001e0810d350008ac801408f6e15000064801e08001333bdfd0803c08f69a1000028801808003cb00455880280fa5d80008080063d080ab8802e3eb794000245ae980064080004f04d1c0806c056cb8008c08043eb000790801e080b8c1000184802218549000020813ddb002b24800602224000640a093800020866095000034802a0814fab00092080c4080007f0aca58803208001eb05f03c801c1284cc00200804aef03e4f482580800a13003d048270aaba8c01b6,
  0x94ab7c001802a99400660800eb91cc538803a0800b990059dc800c080d45900132c8036080018585452080140808fb70001a8803c080033b15d400803408006b9060f1880200802027007208801c0c4c20001e04c8240054080028300e334808608041b7004cd0828c0800083080009da90c69010e0807e6b00e6dc800208005ab5c0b28803c08066470099808012023a6400300803413087e548006079c10001c0d17d800b40800347007bf0804e07227c00087d5714000c07a8640012080024b30cf388018d412a8004219589c011208005096b7f30840e080086900ab54800222bd90000a8d126c007a0b0007100000880060fb3ec004008005111cebc4808c0803c0d0008bc801c0960dd100000c83260800985022fc0802a08fc14000c31af0c002a09c5800040617d0000ea02b95c013e080254f081c90801e08234d10006cc802c01b574006c02c9cc0012,
  0x80089b0046cc8088031f5c003c080a3c700081c802a0822741001248803208066eb0015a48058080264b010d648066080dd2300052880540801697017cd0803006e7900042058974002a52c5d8000c0378000006080089f05a7ec804a0d5fe0009c080013d24c128806a081171d001b5480080802ba500089c81240244a400128a0eb8006c080002b06ae00800e080775d00a31c805470813c006a08011e700991884200800e27033f1880f8055738020481b890001c08009f7061db880420eb8cc000c080217d069ce480d20801c8d01d448801408c787900005080341000059a4d3a880da0b8204002a3fbde000460992c4005608022870019b8806a0800133071904809ca9fca4004408152f30027bc800602864800960911d3f00002c8024080509f0052e4819008143290001a4814c66bc4400100ed5f402f40804a8f001f7482300687ac00820845733000090800e,
  0x888d770000c8802a069254000a0812445000ba0801e0b127c008c243014000a080cbdd000498807a105314000608953bf000028801608000d3020a248048080683900d434814aaa47980012ada3e400baa5cf9000200802a65017b10801e18d4a4001c080121f254e74805a0800e950f5088801a086a77100002c807e080024b01f5b8830a08014b105dd1480f03d86cc0020d7125c001606b5c8006231964c005e08004a300f378800e13a9540124080071391f5b480f00de33c0014080059993452c8016181e00000208174ef00070c80460e15100032243ee4000608190670019008018044450004c08000535c3d48810877e66800360800257080064d00863500380b83fc011e080664d000ff0827e1c5fec039c08006235541ac800a08364990002e88038087747d00006880240657b0004e31263400840814687002d74814a07c1a80012,
  0x83da1b0000cc807e56daf8000609702c001e08004492c4fc0800808016f915a93080a008006b900ae308042831aec00aa080035f22a078804226c80c008225b3900072297d44006c25e30c002a7c5180001854c990007a2502c4004e0349c0000c08003e500c5a8802826653800020b7e8c0030085bc4002275cb7003da08d9435000014809a08072c7001f0882c6080155f00220c80ae080507703902080460804c7f00333c80180800971012a44801a03d1b000241036e801f008001fd010428802a06dc5c00060800265007b18803e0802bf902105c8012087630f00003880720805e210005bc80340807ea700032480780b78ac000e10001b1063310802a900d9400ca080022d080024100e8c900660e27c4007253fec8008c01dbc000524557540176144c10046e0803d9d002a1481c2068a50001008a74bf0000308074,
  0x263ec8008408020110139e0840e08482590003fc80080803d0d001c548088af4c94003c0800239015f6c803c080b9510012e48038092194005e08008a5080bf880360802d9d000d44800618ce1000560800623015be48018019ffc001c01b3e4005c01c564000617559801180841eb100025880023931dc01d80801ee300a07480e008020e7006ecc82f40800469006b14809a032148001a0d5f74006a080015bd7e0b0808ab556fc000e08002dd007400808808089fb0045908090082ecc90003308026080b3c500736480120801c990107e080468025cc0048080cde70016bc817606497800421b3a3c0094062d0c001808000650d2b4c80120800ac1188238800c0807af500024080380cce90002208018df012024829608001eb098320809c380798006691a3440346080229f0593d0823c122428000a08052c701767c801a08155d7000e908040568b300006,
  0x8646970000308008087ea9d0000a080400800905001ce0803c0800c5f006258807e08002dd0545c480b6399940030c080da5d0002d884180800a3dd3e4388134080067910ab1080400803a7900dbf0804208002bd039eac80020800a6319f348800a048b34000e080f58d0005088042080c27d00017c801c01a73c003c0804a23009d2c801e08001bb20db88800c0800101012750807a4598d4004e080042700c1c08070080d70b000420800808003f501513080229854c40030088fd401145f7804007ea62f180008080fad90036e8807008006fd1032d88014c0f0b00058439ec000b61c52e400123678700070080052f06e2b0808a044544005608015970049f080ae02a03400f604799800485a01b800520800c1100aa4c830825a79400d60805999003888803c041ca00014080968f0003f88030507058000408062d50021f0801802d42000aa591a0c0052,
  0xa0c87300000c801e3c2fb801140228900020080ecc900055080540800f530f141880100af1b8004a080f7b100010c800a02202000060800647049d7c803008026b3023034805008003df01cc24804c0801607000c3c801208000bf08001190188e90012245b44000c0804613003564802a080316d004ba880aa080280704480c80360626680090080011508004eb028e29001608021af073044805a3c4968001209bf4c900000c80120800be9015900800e080478900059c84560806fbb0023a8850a84c0f4002808000d301284c801a0801591103ba0802a0805b6700c9bc803a080045d2242c880120800407426b6480540afd6400060801795006c00809c5399880014433060006a13a4fc000808019c703a634808208009e300baa8802420499000060807a9f00074480140814fef0035d4800408007c991824c8012085717b000090801e08c454001208021c7007170801e08002a50537b4800e192da8007207c7440022,
  0x8024dd0c4c40801e45458c007808002bd0053ec8088707ea400e4080399104a8a4808408020ff06927c801202fcd0000c08006a1016d5880ea080188f000ad4800e08002ef004ef8801e0921df500002c8024056c8c000603e4f8006c080187f0815e080780656f0000a0880fc90000248038280f2405981df04c0020025e9400660800de75111b0800602919400660800c31001f2880120801b730a9394805402d0ac008a026ed8002408142e10008b0800c0806751000848806c080a00d003b80800633338c006010b88c00ee199b18004808144670028c8802a0811b3100249c802418d0d4001e02961000784eaf80002408082b1000408800808034810480e880be08aee3f00009c8006080009d606960806e08012af2a6e8c801e0809a130016d8800c08002dd0068b08072400dcc018c080078d00aa8c842c08c84af00002c824608021b3026b10804608006d9026dcc8048,
  0x1000029a582008156030c7c002808014cb02276480b6081d5db000238819e0f44e402d4083bf7d0004d48030080055d00648c8002080c917002c30816eaf7f0c000c0808cab003b9c801e080010701eaa0800a08042f10006cc81040800a97046dd48094cbc8ec0140075434000ccfbb4c005e02a79800b008001a56e9588800408004250133e0801a0800cfb005d5c81b6180000d81c580c01633d704002a080001f0800241471f0100261e1c8400940246b4005a0800e87002538807808175d50000d8838038f6480064243360007e12b04c001408006a101cc64801e0800c772eb940801e0cbc8c004e080193302027880060806bef001bf4802e725880000c15cf78001a055f9401d201d6d0001202904c0350080d597007c9c803402109c003c021c5400386a6034000678fdd0006a2cd60c00c60526b001080b190001a0,
  0x91fa68011e080214f155f1c80720800c6d0c199880366b1a8c00740bf00c03721fec8000120801b4f00235c8228082149700010480122f96d80042080028729864c80040800a310069fc802a080002908000f18b77490014323f20000a0800d03002cc4801e0809031004fb080182aa56000900802395001140802c08008dd031408807e09d844000a0800a21580758803c08005f323ef208066bddd64004808010f300147c80b0bd3a3c000a86ac30039252ab6400ca14a7c8007803985800ec0811f33002030810208056f300d0e480167094a0015e6152ec000a082c03f000690800e19f354003c260f2c004e087813900002080480817b0f0019d080280803f8b01830080361acb8c0024080170f0044c4800808044290210bc81ba0c5358004e0815a99000444804408024a100f1548012080b07d000b8080521b9a2c00120802b69004ed880540801ab10085b08008,
  0x6a63f000300b1ef000180801369005a40803c2508580066068e54004e080064904c66081421e180c037e08004cf004aa0823c20000057d8ca8807008ca033000018803e0800edb00149c80180801b910bd97c8052080cf5500052880021328e4003a0800757304bc080680801a030073d0802408000e35c9f68801c0812a5b00015080de08060bb0006cc804e080a355001bd880360801d5d00768c81040d7d1c003a21a890007a2f692c0012021908000c0c5c80002e0801c4b0022d480b637a0780082083386b0000b481100802f290172cc80240808db500054480900800f67191704822603942001e031f0e0002a0800af100156c801408017bf0e78cc8022080403f001920807a080096b01627480540b92cc000410461c008c38a62c00180c992c02500801bd7000d2c80180802b2700929480200920691000014803a58815000020800c2f0c78948052080098f01ed688038,
  0x801ce1001914800ecdf3880004022710003c08002cf4664e8803c094260005408000a30190f8803801c4980004080001719a100800c083bd250006a880364a969400de0800061026ac0813a0c0eea7000004815a08008f95b38a8815c11c22002de71dbfc010c0e741400081099fc004601b51000020801dd705650480526408d8007e03759c00ce0a0b9ed000010806a3e18f4005401d70c001e01ca88003808fb4bb0000288018080026508003a9023f49006405b65000448ae068003c193270002a08020b10eef1c80a808711c021a08009d902e51880a2083a13b0001d48026020a5803a68bfd4c00c608000c565601080266d570400120807dbd017ae080520801ddb19f35c80cc099654012608ef6e70000188066080009701782c803c47f34c00aa238fc0001808162550002b080100800b93017610800e27b6bc0042,
  0xbc64c00080a91cc00de08234c10002a8803a0806673012a8c80aa0800647010640803408000a708001df14f989001211a96c02120800293484d9084a204e66c005608012b9004f6080401f032000080f7010013c0800af145007880ec8c434001900b39a000c60819d210004bc802006d66c00060807c9300b3d88012140d8c000a64e690002a08006bb002b5c803608002e30cc5708014080095501d8e8802e0860fe300021c8002abcf88004c03c1b000ae02ffac002008050ed000f3480c6080da8d0005f8801014047800240bf8e000860c0164003c0804bbb0016ac841208361db000078802a02cbd4009603925801040813f870003d082c4329b7800960819d870006a4802a728528006a0817c5d001b84800e09eda9f000008800c09a820001c08000b308000b505af490002080002549264c811e08008f5004308802a08007270029948008080013350fa8c8028,
  0x2a3600002a72574001602d750003008057d1005370802c01e958040c08000350e196082c6080f5b100259480be10ed980018080013300c2e880360801f1b096e648056094c70015a9dee640144080059908006f70057550008080833500034c805a18eab0002e045f84000e0879dc5000058802a1218740042080085d001f408028946fb0000808003d7320b6080102331c000923fa82c0022350c880026087fd330000c480662410c0005e0800e09151c8c804a0808eb10087708684031628002a05eebc0006080035f006cf8800602ec6400280a193df00000c800e1a33b0002a5b787c00a80802a8301ebec80340800a9f00201c80320800fd1024c2080361e5b1c000a0803d2102dc608030028bc0001a04ab7c00641f46ac0050ce420c000c4fe14c0004080206304b1148096dbdf3800301a90580012,
  0x801297028f2c800e08003fb26c2188112080268f003984801a08000bf080032b018fa10016440afc001808001bb00849c80061b1ae8008685d99c008a2e6b08005a02e84404a2080085954f1e080180800125d32e1080440807be900057880300583480084080cf7d0026c0800c04d318000a079614004e0800bc3687978804875b29800245edd600020080f8f9001ea0800c26e108003c09e4f13000010804608001cd1bd9a4803808011ef02508480106c87cc00a808043e10003cc8060041a240002082226b000fa081900800b51587a008084915498007e01aebc02580e64b4009808e4a400f40806ceb000cb481e610eac80020089308002e0b81c4002a080099bd7755880080ed898004c0800d012857b080bc13fd48004e11e054001e08001fd08004cd01f181001208002230390d48016080597b000a508002080b8d50005e4804808005c911fbb4805e,
  0x8000130800269250ad10054080024100c58880140804fbb000580800a0819f3f0002ac80322879d8008208192130002f480120804c9903afe0805c0a4ac800240805d4f00fbe0802242198c000e07c580000c0801bd10008988012080076d005f44800c08080e70011bc800c0800e270107a48070080244d01e42c800e4f43d8004c046980004408002e30c5ed8801001c33800a4080285d02063080e8cd0bc002485893700336094c2cd000014803a08003f5024ab08048080011b04b3c0800e40b5ec004e33b7c80070080047f2aa1b880cc0eb0b001760807e9100040c8064b678f400080829c450000648018022ad4002e1a34c0002c080038b30e2188010be3f98001e0a880400d2080003b088518800e034dec004e0319f0006a14c7b4001a0800e1d00384883dc6cc630004808003050481e0800e21b5ac00788adec400c403ef34003c,
  0x807f13002480804608009a9195a2c8008080bc6f007954802a0804115001b50802408008ad05bf28801e643054003c148e4c002808019b117d3cc801e0815e1b000b8880de07883400361975e001e6080011b17a084847c1d5354002460fbd4000a626ac0003c167e08002c7ec8b0008808000470a01a0800e03ba9400d60f253801b6087c8cd0000b4801e1473f00072598734002cafa134000c0801a4d0061e4800c031a8400301ca76400640806ef3005ab4803626df30001414d758000608066e301cd2c8054080040904174c803cbe21dc004608622a900021080060800107010cd480360277c8003808f0fcb00002880300936f8044208005cf01d19c816208003736fff008026082306b000a648048086ea6b000044800c084502f00032c801808014e30e92548048080044503f1c4809ac89d48009c0d61a001865e886401c2,
  0x8001911fbffc80020802e930757c0806a0a44fc000205a6880024027020000408000a304dcb88014080134f0059508028155be00074080277f00698880280800cb500f798815e080566b012b0c80fc0b99ec02dc0849ced000034825e08028bb004fc082940802f4b0043b88006080494502162c800a037d280036526134007259b96800120daa0c003e080064d00ff688016082e1510000848008087338d00003480100869a130000fc805a082d9fd000798805408016090b4db0800808002a5045740800a08032b7000f3c80080805e3900043c8072080238f000b3880700802f7d00a968803c08002ab02e7a0805a0800c0717af9c803608000e3090b40803c355878001a0838edf0004848042080100f2bba1087d201d9640038398e1c00280800b99005b44802a08002570997c880540818d73000f3080f80800c0b02b24080702c1ba0003c08183410004f8803008000c71bc8888002081ffc30000a4806008023c500114480a2,
  0x8021950142ec80a408196b10006d480060999b000482252e0003608186b300040482e80814017002fb4820a0800a812d037080161225bc002a080014b01827080c208014b1002504801008001670116c480240723e4007808027c1001374801208057ef000330802c31b9f800d01e46c8001e05e59c0012080035f006228801e080353b00f1148024bd4e8400860801993101728802e07328400140816ec0012080070904f4008058a7355000180800f17001e60807e08002a502f814804e1b7cf8003601e714001208001250800407038bf900540801a4d0104708036026154001aa7345000760ccc2400442c86fc0082080006ba0192880bca0f7c0013808006071f5a9081420803b1b00f77484260800b4700498080a4095698006608082df001e14802abe4e78004c08000c7013680803c1463e8005653084c00be08f61ab000060801297afac003c,
  0x80230306599c802e080059f00355880420f2994006008041bf00f0b4823a68a8d001222cb0b4001c08001bb08006cd0089f5000e0306e8002ab4d52c01de080004f0f5ec8824008001af018e28808408007cf015180811c0803be1002578813c081397b003cf0804a0800e570017bc8010080006708000890266c50008080752501c12c802a391a480046080e68d00021c800208000bf018e68805208005fb00345c804a08004931bb7d0802a08001e70a2cc480180674240012081cc130008f880340866d9f000060804a18362c00540d01b40030087ba51000154807cbe7b14013e0800ffd009c3085420800347006574800a080080f2643488020080c739005938800c01d9600066083c8470001e4804611c6b8004408006d9d6d60081ae083243b0007d48012080006108000b546de81006e081190b000dac8052241b000002046f34001008016eb000a8c810808016db000c24807e09b73000442d74480016123cfc006c,
  0x296c0c001ebef8800100cd3f8000565671240036080166f0013a880d80815d57002698803608ad8c100001c80102c5614000e0800eed478910800a2d8c4c001a5bea28006c9525b0004208fb8400420800a75003548807008019fd1233a880027029040054080592100086c80722695d80028229968009e080619d0034e4802a08007e100c818802a0805e73000e44804208097b100604080340802a8904dbf880ba1161b4006e08000c1355088813808001cf029c9880e40800a49b947d080400800445044a90812c080495500103880084445080076080c24b0045cc8018025104006642390001ee03734c0142080ba17001c20803c080007f03adb8801207bb7c008c08002b30ac9b482164210400088253fb000383a6f40000a08039bb000804800e080bfdd005a70802808000ad048fc0804208014bd00420c803c03324c000818ca1c0078,
  0x232ebc000a0806719001ed8802c0800359008e60800c081fd3f0001188004080013d08002b30181810008052f900024321688009008003c7256af880b208521bd00021c8030080cc8b0001ec8024080041b00cd44801a0259b80028080022d06dd588008068528004c080ba0d003690808aa68edc034401a1f400400802d8901b08480240818c9b0002c4802c08004b1032164806608000a301a878802208001a300b9ac83723dcb6000c808035b7078730807255c2440010080004308002f9086de500260437c000100800241008a608038791ad000b4864e08005e2cbd4c0042081f759001248800804ee6800220801acf00093c804461817c004008002bd0aaae4802c080016708002650763dd006008062510004348022080253d081630801a0800935023a5c8054082ae5300013c80420800f6b2f9410826208000f101686c82c408957610000548002081def10003e080120d360c004208002cf0265a8800c0329600012,
  0x810693003bf8801696d40400080edafc000602ae300022080360500096c807a02f6a8033c6fa880017e080011508003df02b3750024080025110a43c803e08005ad0131c080d8081937900059080d82bc8a0003a092bd4005a080004308005270c94f901dc08000c191a98080481da0b0004e080026b025154806608008db00377880340804f07000360804e2b8f5400020800107011780802e01e114002a08079c9001590800c75b56800060808bd500255c8068056444003a080008308003590d56d9001408045bb01fcc0800a2ecb240030080059308fe14803c168bac00960806cfd009e8880480800443034b4880668a89c4008a01d26803660800b23044dcc81b808034f100079480ae080166900bf60801208020ef042394802e1e1f20001808016d3002910809e0604dc0018082db1b000704811803e75401f82d8b2c003c083d445000414803c080091d068f0480140802405001d3c8060,
  0x98478006e03bd6400400803161000dbc812e03e210001255cedc008e0e5dd0000e02b45401980801c81003f4c827c02297c00b8080017f010c14808c08024cd00d75c80060801fbb000c28800a0801e2b15200480020899e510000a08070897480004808006a1002e5080ec3d4078007004ce4800442fb7f0005803ea000014080cdbb0007e8800408a06e70000308080080047fa5faf08096562c64003a040e90005c0803707006298801c080149f10c740800602304c001a125200003a01dae401be080040f130f7080c40814be1002aa88224080095f0031c083ae01dd1c001c2e5dbc002a01bcd800668cb4f40020080132d01c63c803003000400160802a730cf0c0803c0805b7900028880441e28c00010aeba600018080001d080009d09a4d10042080006106074480783473c400323dc1f8004c080060d007b008044,
  0x8004c100972c806208018c10014608024080151f0d782880880800f2509904880ea0800c9d00876c847c98979400a83f16b4007cd53a4400180804b59006bf480740802659006ebc80c60803079002e70813e080f8ff0008fc8016081e2870012a8802a04e99c00140806d0f0006c4802e0800191b6ed10808a0805197010f7480245311a400740800fbb01e1f4803a01a3e8001a0860f7d00002c80960820381000088801e08035a1013994808208021e900691880a8082758700028880062cf124003e08005152beee0812008001cd06d8e08006204ac4001c062db400c008000ef25f97481440267e40068080253d00cd24808849b474001a7f8800001c08007133bdc18800c08006651579b0805a093651d00000c80f808033c101325c82640801fd31055e48172332fa000a87fa9d00062081003f0002e4802a146d68001608003c7011604809e08000c708001510fff710118173ee000066070a40006,
  0x2e2c0c008045a534006a082f6db000270821c08048e50165d880184eaba801a611016402400800ac11cac3c808a7b3aa8000a22e36c003280adf00078414dc00022080319900156c803e09ed8000580214b000120524f400440c4148b000004800c080037105459c80180222dc004c080197900891c8014947c44005404c634000408001a308005090216850048080d03d001464807a2062e800be0800fe9112fa4808c0548d402f404b004005e25b6f000480874e0000608015250c024c80720800b151c425080060800a3900288c808a08002ab015b108174086ff050000788224080cbd1000ce080601efee000820550bc00ae080038b019d4080ec697df8000608009a3006eb48016045b70002a0808bff00062480060800fd311283080023b54bc001008000e302e49480020873c1f0001b8806c05aa70000446dfb80012,
  0x823e43000874804e0801f5101be68801608023510bcfc48048080087107f6448024080016f2657dc80aa019a50002a082386d00009482140800d3d07d9ac8356504cc8000c0273d0000a08c4d4500003c804a080044f54ec0880360827ebd0002d480be0802d1d031f80800c11f7d80014080003b05f3c0803008009714570a0800a569f1c00540801bef01068c80480802d9d007914806008064c10005dc80140807033001b1c8018080b2a9000674805801bfb4007886295c00140801d230018bc803a1827c000e08c588000120830d5100007c80a8080327704075480b208004fd003ee880920a558400d0086fdc009205f5c0027024c8200340aaf3a00140190420000627a40c007c16d484002c252e2c005e08026dd012768801208003b908003f500b9dd00140801867019c1c801e08006df161d40805802dd5000240918963000018805402baa0006e1291dc0100,
  0x80055d010158802608007c300c77c804098b38c006603306000120847d3700027c842005397c003e024040001c237048001e081f145000f24800e6bad30000c430e38000a09ccb400562cf1280066080c22f0002fc80d0080382101656c80c208000a308003d106d6a9009c08005177fba70835ac5d68c00289ecc4c0006032ee00012056f940050080ffef001b64800a177b5800200801c3d00c2c8802e080062f328ee4802c080059510447c80720801d5300ac90802810007bb009d20807a72ac0400400bbac404d40804faf000dd48014080564b00f53c800c6b9f74002e08000df4469b8803e6b69440058084239500005480924480d8007e915c44000a0800101370ed880200800607023cd8813c11f5b00360080073748c630800208621fd00019480120f46a80048080686900eae8801c08031030473a0801a155fbc0024080625f00ad148030,
  0x8002ef00fe4c8048033b64003c03416400420815eb30007b08078047ca0013808083cb000690800e08008db05749c8022080008908fc10805c0815605000118805e08002a1050274804e76230003da088e253000044800a041b9800200803c010268b880be04a9ac00f00801f0f0439a4804e0800017080015d166501001a0800283070a548004c8e6d400180b4c840014a4384c004e1bb4d000220729b4002601ebc0002808ceeb700003080ec08026c305a908819e08e6d4900002c819208001c1676108809608010511ce85480120800509067dd881b608ec66b00006481a40800b4700ca94802218c99000060804b0d00bf7c80f008001c908003fb026bed005c1ecf34004c1350cc0036ccf9a800443235c0002a034d5c00520800a9700d9c880562bc2bc0070080061f017664800cc129fc003001de44000c0c9264004a0b80180004132cf0006c,
  0xab991f000008804e2154ec000608011a5051880802806c330002ad55a0c003608000fb0145b08072080ebfd00039c803c0800115025aac806008002e308002e700afed01406ca54c0222080e135001c708046080002b08000e50584950212058ca001fc0811fab003198823001a85800520fb874002a08002571b8970800c2994180024080061f2aa71080080804c4b000ee08004019a5800b60801b2305653c8018080103d00254c8042c4e728000a080025f9cc1148030080040f05b74c801e08000ef348888809208001dfb7800c81a8029184001276197000aa0802f450058fc80ea01b0b800a80800bb7ab8408801c05cd00003c172de80036080035f0f2ff48054080069d08961c803c08007612d2e5c806850a55c02460800ad90018a082a66bafc400160800071044a18801a08063eb00134c80c05166dc000601e628005e430c8c000c0800337284334802c2a476c0070,
  0x8004e102d02084481b3870001408274a5000848803427cb4000620801c2d00e0ec800408000b308223c805a082963b000240802627839c00160801e6d000fa8800e080008b08000b507f60500221563a80020,
]

theorem S0 : RSFrame.seg 52065291000000 52065291997940 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014041144510411054115545155414115555455415451415455545545555455555414555444155551555555555515555555555555551555555551555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065290991808 0x0 D0 7656 = true := by decide +kernel

theorem F : RSFrame.finOK 52065291000000 52065292000000 52065291997940 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014041144510411054115545155414115555455415451415455545545555455555414555444155551555555555515555555555555551555555551555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065291 * 1000000 ≤ n → n < 52065292 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065291000000 52065290991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065291 <= b) (hhi : b < 52065292) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065291 52065292 RSData.cov b hb hlo hhi
