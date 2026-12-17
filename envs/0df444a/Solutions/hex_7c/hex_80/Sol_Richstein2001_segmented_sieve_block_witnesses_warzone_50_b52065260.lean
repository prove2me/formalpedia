-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065260
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:40.152481+00:00
-- url     : https://prove2.me/submissions/89287062-216f-4fdb-a2ff-75be39248b9c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065260. Every even n in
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
  0x20658005041cf78002a080661d00071c80340801a23003ec4804e0524400014a64a2800ac08001bb015fc080600800f2509fc00800e081486300020c80120800151080075500adc1003436ece8005c248860004c0806ee901b288804a080569b01bd6c8012081be17000c10801c08001fd07f7888032a8ca3c009a0801421040f8080aa4b2744004e0974ee1000010801e04fb94002e0805afd005bf8814008001cf08002f500a7c907d2b9346c00c02c56740026080098f00bba880301471d800060804e3d0008cc80240495d4001e2cfe48000a0465b400627d7a400004080003d17eb788012080180702fb5c800c82f47c005c4e7ebc001210daa000120839973000064802a856ac8001e0648a4001c080002b067ee4802a1e0c600014020f78004c08431b70004e0805a0802831012d7480240804bb500438c8032080158f031dc080a6080254f0ae4d495be,
  0x275e800a4021730006408f1a8000c129c900024039288004e0255840074080671900e53c80541be94400f6066070018608009fd09e3fc800a0f83d0005a080021d01956c803c068fdc003c087af9b00015c801a08005950048f8813e0803e0f0006ac80f00c27f01000004802e08b8127000060845607140c004208114710002d080140800ac101641880522ad8b4007eac7c28001e01dc34000e080be5d00047080100623100020080287506ae50800a08076330025bc8026080091d00763080060d6364000403c2dc0014080150b02764c80040800a930305f4800808004c10bded48022080064d10a2388056080a907003764801e0237d00004081e6b90010f8801839ff480140086bccb000058806a0a9df8500000c805603635800640293100018080006d0dcb60801206333c00560801f850f407083520801003001a9481da08a67cb0000188420,
  0x80023b009048804a0803be1001c3c801c1b33fc00122327e8003c0813d510003f0803808494690001c0800a0c2d540012a70208006c080058f01c110800e08069a3016c3480580803cf101ee7c81a047441c008e0802e07000d98803e039a0c00a8080197903d66c80220800301119c288008039cc800a69794f400c0035fac013a08018d9000da882d0080c15b00144882cad3579400480fd9e40004024354001808034c900330c800208003a902ab98805210d85c00060803aa5004068800208082f100d0ac807808009ef008944803401bcfc00267bb650000a33af2c00260800eb9085f108010080226705bf5080a87e498000ec08001f702c3c880b408035170005c0806a2da8b4000608003a100492080720803565006b6480600830f4003e9a384001c80800223080069d009cd1028e0820e8500022481c00803c110041dc80b41f5144001e03d3b0006c,
  0x9227f000be04c20c03660833fa100070881400800623004538849e0a628c00420277d800720800b2d25c85c80100806e8101b1bc8002080009d08000c52c8e41001608003d1074664801a083b4df000560800a0805c7d001ca4800c08030df00099c805a080089f276f008048034650003808022bd004000805208001a3012da480080801d2300093480241cc2f4001012870c006208001df011fe080d208051f500d874800c080052f003c8c8016824478003c59f1c0000808003d700bf90809a0800a4954a5fc80800801c73003d8484680341fc02b208000b5023a28808e0801fe7001044803e30ee700010039d5000182959e00042080116901944c80900800bcb119f1c8030134d9c0008b292740046512ac0000e0800a932476cc806a219d500018080001f08000b52c92e1001a601fe4000408059f3000bc480a8224964001e050298002a08000d3016e9c8032080013d010f608004,
  0x392c58001403482001269aedc4011e1378680024080010d07ef90800ea19e6c00060849c5d0002a880161777ec0008080010f2d7fe48072080071303f328801c08153e3001e9080e408000e9037a2880180324780038095c7210000288072080024108003c700aa9d005e08001a38e57988084070bc000e679c62403e8080086970586481b20855e0700034080180800679103bd080420811989003eb4809a084905b0001c8807208001b1332dfc80021079f0003008013870ce890805a0ffb7400523b0c58024e13c954004c15d68c00140811dad0001cc803a0800e8f001188802c8a30b0005203bc4c003c080259f00ba6c801e11bd88009c0f4b0000fc08d44af0000488008049e58003a08346870002dc802c0d2e0c006c0bffcc00120800065063950801646107c004409ebe4000a080085f198f188054084e84b0000c08032038f6c00c6,
  0x5250a000101f2480006e0a65a4005a08135230025d0801608001cd06549c80420800aa9015240802c08001cfa13e88802e6a1fac002c02e0e400602a91dc000c08012230434cc80700800f955632bc83aa08038d502d2f8801e080ffa9000104801e032e10000c080cbd10003c8800a08050a10063548074080d21f0075f480780814aa900214480420800fb300762880240800c950038e08036080310300056c80220800f4f000f90800e2e0a74007e04d018009a1f608c003e082fb4900005880ee0812f2b00186c8024026064007e08763690001988038080059304f9e880c0080058100416880e404f5b000282c844000180800cfb00aa1080140dba78005a111c04003cb5afd400100378fc004e231f00004808007eb316d708098082e4e700034081f00802e0001a08c078b00001c81368bd04000e0511f0002800802363004200806008008ad095340803c,
  0x818e210016e080742f2948000c08003a1042f20809608006fb047b3c800a080022d0082e081b6d7535c0014080028d199b14800c7048ac005a0807b8b000200802a01fa8c01e6080b45b00122080a00801b31015ea08002883354003c1e9cac004c08017bf00ce34805636f76000105bfa40001402ea18000c02f48000520802ea500150c813208001bb2b009880202de6080078080092b670f18821c0ac51002560800823016e548044080327702b27c80460cc2d0003c08001cf080064700c9a90006088a6400380fe6b4001e08006b99f2720801208026d50abfdc800a0ba64800240803ebd0074a080369db51c00420d215000624436b4012a080048b0202388134080028d00f13081d808040db003480813809ba300002080810d001564803c08050d50005bc801c080c32500435c856a08010fd05710880180800b7b01b2288026080025901cc64801cc4f14c001a,
  0x801db70046148030080025101fa94801808059b101142480420800fb3027e40805608003b300a33c806a23e74000c6088f2210000fc81920801d7d17e8f0803008011591cdfd0800e08002e370a564800c1a08fc00420802cff005d98801808014b1062c488126023c740336080094d2adcd0814a080149906e6cc81621edd78000a080599902b83c80240301ec00722a5988001233819c002a0814e8b000180801e0805bf300027c803c096478f00000c80a8914c4c0032074b480286081d647000174801a082de450000b8803c2e486000282b44f0004a0800a1302b1cc8016080000d080006539d7d100e00800dab006d7080420800aed00bc5c801c09438c00ea08008cb0c2d008066080565f012234813a0843de9000040809c989668006408092d500024081b602a4bc01e63f7c68014c08017b9007d50802208113590003248060080050936234c8080082dac900012480483ebb4c00520800871006378800c,
  0x800a9904e784809c08149e100175c800a0803a87014d4880e66b6c3c006402934c005c080040fb3177c803c0800f0d0018ac8016080260f07ff38800e0c09e47000004801e080b40d0044b0800a0816103000534809c08005c92066648090095184000e0803c35001ac8803c0806d5d005a7080b2080020b1370f4821e95647001f008001a32af3908122393df4008808a0a3500002480181f93bc003e08000e51a4cd0807608043bd007e9c810a0801a6b00c890826a02c08c000a0a0c980042080150508e41c802a0800745be8930801e0a38cc004802e71c00080800cbb02af94803c161b9c001e140aa0000c1f953800640800049080006b05e0810020080359b01bd40803003206000580805beb0004b0801e21be5c01040a111c00d00bae94018808de77b000014823a18df580078019c58000c087613b000040802e04d664000c0800c5b351894802a2dadb80012,
  0x9753ff00001c814212cd98000ea7b15c001ebe28c0009a05d8ac039e247f300220047fd000321e23cc002a0bd128001e081cf400360421900010089c7970000f0804412e9a80070080283d0019c8803c080035f08006850096f1005a08001df0fe844804a5d49a8008255da24004208003d709222080320804d330023b480960810bbf000f50805aafee5c00180800107080017b010925005e080018d16f65080660800dc9059c7c8036368478006e080c42d0005bc801008001330eab64801420ff6c002208003b300f5d0805408e45800b0080b309001d4880240800cfb0094c0815c0801c3d12fb7880040800cbb041400800c08006179d8c788018080009d392c88838008000d308001910465990358081447300025880661e1d34002a1180f8003c036d500008080061145f9e080300800049035c00803409f23fb000018802a0801381003594801e080ca9d003d38801e08005fb0265a48104,
  0x3ebfd000660802d4d0074ec80c60afff65000008802801a4a8001a1adb74012c0802fd1057f7c80280805539002b14838a08000250a1d7880320800223080040f00a0cd003008058c1006814805208007b5004770818e0eec5400fa080007108001d30b3281010a080044912feec80060292a00088b0ed700048080084100d2c0807e7c7afc00500a5b5c00345fda5c005a47380800440800d0f1aa580806019634000361f30f4000a08005e78d78c0801a086e1c003a07fde80420080025f01be5882d6080082300c41480780d04ac001408002cf00cfa4800445366c0050080074f2662fc80ea0802bcd004648800a080082100c3fc800808020890021ac803c04318400b2080195b0176e8803c08001f700d9e0808433187800cc080003b08000619f7801001a1c9cc400540800bb90073f4803c55660c0042080548f00af28807642e78400022b1df8001208009f7a71eb4803c,
  0x8009350170f4829a080fc6500061880bc080653f000c7080100801e07029f10801a5886bc00180800c310095fc806c8836c4008a080058f7903608028295590000c08004275b14d880b608016a901b2b480068e03000072084e0bf0000bc80720800ac1160b0880060800dc9098dac80d003414c00480801319006e0480860800a9f0102d080360919683000044800cd77b3c009408010c148746480480232d40024080591b00684c802a1853b800420b04fc013860a0a40066081231f00358883303b803801500800295080052f013f99009e02503400060d9b10002484576800540806e77000b2080480800a67c476b0800a080483d000654805c085048500002c802a081181b004cd0809c082e5b90001b8811208005654a2d1c8102428cd00002080015102c6d48022080db6b0001c8801812811800203e040800780800377080059f008b5900040803901000420800e06797c0042ac76c00018,
  0x80366d00777080bc5c91e80226080f8ab000324807a208fa800220997e6900000c800621a12800600804bcb00aa28801e080235100542480262c71a00042ab88f40004b391fc00ea08034570081c085d229e2a4001208003d70637b8802a247d5c002803b67c002a0802051014e80802408009c7001ba8800e081a61d00019c8036080207701b410806a080055dc60ec48018080359b0079bc801a080204d00ebe8801008036f706d4e8802c083c1e100010082620801307005c648104088193500005c803670821800e80801f490014288104080099b004150806c61c2f8001e0699d400420804c9301c018801e29ff740004ce2af400180806b5f005e2c80300816069000bf4803c0801d7100a44c80320800277021ea8816008001cd00ad58813408220e5000c808082a632cc001208c268008c07a9c0004208812cf0000f4800a080472f009af880d8080024b00eda880fc080004f08001333339010282,
  0x62d5ec00be0800dcd002f888104080118109da0080a6099a12b00000c802a080006b4a8da080720803d9d0004d4813e080092b10fb00825e081aed3000cb4804808000c708000e3035b75003c0308f4003e080eaad00454080160801e25006bac800607744800200e57a800660b3b4c0012080010d00fae880120d433c001c08025730059dc807a38bbe80030080d387001088800a23fbec007a0801085060c208048080013d0a29d081240801f91001c688284082d1910004408090080003b08001c109fc210024ce5cb8004808077ef003778805a8213ec03184970e4005820f10c005402676c009008030c7000684802408000ef015e1c81940294d4003c032954002405686c002e08000bf030660800216a234001c089bb0300003c800c08000a3052a04802ab44ff80018843f18005a11c6040002080181d070a308030099a141000010805e70b63c003c8a40140066,
  0xdae618005a02cee4008a26d6e00048338d70026a08052610050d482dc20f08c009c14c1ac00120800fd3003808800a080079f0afeb4800c0800a3912f17480300802ec100507c803e08003050a9ba0804608000e507e9b4800c0800655bb2b1c801e080036d0e8c8080120800cfb065874800c08000e30168fc80420935400020082089f00028080340f3978005608068090007cc802404c62400f60800665075328817a0801d5d000fc48354080f8c9002b84804016ebc4005a0800827006498804a06760400040803445000e7c8024082f9e900006c802408147b300327c80560814ecf000230803c0800137026a98802208001f31000d4801208005d5132e10808a0800047094b9c801e08029ed07a3a080480804ec10358508002453adc0010080275300326480300800755008f0480240804603003dbc801801b74400540800125080023b08b47d00320803491001858801e4c660400840857de70000d481da0adc300126,
  0xa22b38000e08b24fb000034800c0805c2f00452c80540801d7b0031e480361ef610000c0800a930636f8803a08000c51094948024080293f0011c4800e0809af7000ec0802a080004905462c801009897c003e08002b30056f080840800cfb005738810c5076300048891ae0011401a838018e08001012453cc801e0ecb6000362394c4002a03d5200012080085901de94802a0800463018878800a71edf40518044b64002a08013af0373708016717084006208fb60000c3730780024530300000c0e35a8007c0ec7f0001a0803cbf00611c803a0362e8004208067270027e480e416097400060800853202d10800e080013708001fd00b925005808017e90e2734804a57bdb0004608003fb17504481020800161644700818202ffb4000621d73000420800e590013c480280800eb100675c809608003b9016cb0800809ba2000887677f00014,
  0x80004941d42c80060806fcb0010c8800e080039700496c80180878e400967673600028087588900003080123760a400483a3fec0050185e4c002408269b100076480340807d63001d4c800c08010f3428b4480021000017653cb08012080980b003d3481b608a22710000a0805808003b30057f082160f9fb40210080017b01d2a4800e08387a300008880280807fc9002d18801e08005db002dcc80060801e17014af0800e2394ec00600e806c01a861944c028e08044f9000fa8809c071130006e0836125000044805808009a3002c1c8032080024bcea4c0802a080373f000524803aac8138005c99b3c0000604b514001e080195109f628800c11c1e0003a080c461000ce4800898737400160658b00012080159b03774c80140465c400662c0d08000c0801f01024100801e01b2a400a8cf5e7c004e0804ed7000ce882c208001df009324830008328c016e,
  0xeaccc00481034dc00c00267e4002c13fbac000a0ce208000e07181c006a0802ecd0042d880680800f250357e88052285d2c03122a36900032081b8ed0003ac801c083a3d30001bc80749020b4001e080b65900187080061b754c006402b23c004a5b4158001e08112e500122c8036b63a800016cbe38c046e0801cc90009a88008081a4e30005d8802a0800da334beec8012080833f004090802e49020c00060802b8d000588804a4209ec003c05b97c000c080110b1d89cc809409363e500000c8144080427300063c800c080d0c100054c804a0801e890036b8800c0809f430036b0803006be100022087ab9f000174800808001334f96c480760880bdf000030801a2577ec00b818846c017c92e9cc00b40800ef9031334801004353c006eb8e85000580807ca3000ae0811608000d30800377066fbd0082db1f50002c085d1bd0001d8845a,
  0x8000970800371092a9d000806ef3c00120fea98002228391400388d176c00160800943b88fa8803e5f3e7c0042080266f008f68856e0803e1100bae480240dbffc00560533680040080177b2846b880140d1f50002e0520bc001e08000bf1e00788014080032b004f1080120ad48c031ca2d3a400687a0144004c992c040024117b64008408036cd003954802004456c010c080e1ef00479480ce0801b2500c118800408002a50162c0800203ab6400180906fe500001c80ac08009ef002184805a01e00000301c63e0003808002e70f5ad0814e080064102693480e6a8bd28000c62ae30000a08005cb003ffc801e0800617009f6080a20937d0d00000c8024100004993d3148054043254013e08017950062708044351658000c08238fd00055080581b43e00002080c6f10001cc802a0800e21761eb880489a1b28044a08020b90531448148,
  0x8020b1032e38801408051a700131080360827c1f0002b4806a080004f05325081160bc9cc02140801fe1061c7480500810f3f000104808e18000074cc8608048080146b012150800e080014b08001a500b0b500401df7b400140ab2bc00481029040022080083f003e88803210f08401ce0801a87059d0881364e00fc0212081241b0000c880d01c1208003ca27950002a1275b402a803d8ec01b64ab3000016080b2d300477c80022e94f0009c0e676800700818901001608802c020b60002208252b900108c800e16d8000046081473d001044804e080ca730076988026087904004ca2b4fc008608058b50002d880c008000e5080019908e55901260804c79004f3482e20808095003ba8800a020514000c557cf400720802e0d02f958806008005cf03085880b4019fe000385d98f0006408016d900313880fe9db4cc011808084e301014c80c20801e4d000a48814e,
  0x8038e10016348036080254b0d3a00804808024f7003bf080301aecf000a8087732f0001408034923e3800020b72bc032a0a9d00001808088f30047f080640800043080035f07597900020804d8303fafc8360080286700070c802810871400120802185000930811408010f147d978802005bf1800280800bdd3f220880086184780004db660000b609001c0096141e4800400562c8000608000652fadd4800e0800611005a40808808081b3000450802608062fb01486480c608072950070a880fc0b3360019801ba300214022de8002a08109570007748018086034100008480b40ba5c4007210ac28001208027af08f12480ea080016110e54081aa2ae004030e080d9a50002b080240801e4f003bf88024080683f0002c080240800b3f00197880120818613000bbc8016080689f005b68802a34dff400020801505001a3080720cbb0c004608023ad0c01e08072080006704b81c8012,
  0x1605d000162429f400300800fad4925648032ac2b0000220800355650dcc802423e3bc004407bde4018608001a5615aa0801809e8f5f000010801c07e108001405b4f000040800d01001cc880246dec00002a080083f83a804800608026d500b1608006352bb4003608017a50021d880ba02a054001a378e8000a0080025901dc408212349f7c00be095e200096209784002a02baa004860810cb700182480020199d00034054dc80068080012501fa3880060218d40072063d1800fa0a122c009c080115f01524c802c081d5750010e480480800f253d5c5c8028081c17500021c8026085d780004050c70000c080062f00b718801e02bd1c00080807e710008748012080086941246880360800233011cfc80641318bc005a080098919af40800e08137c90013fc803c03551c01000959040072818b38006e,
  0x5cb54001208003b3021778808e12bf94005a08f9b80008080049d007af880220801d4b0d16f480f60800a63002d788012080405d009594800269a2800016080021d05d3e4801e0800371c0754880ba0801aff03ae54802c084d72b000044804679ecc0005c083ef45000038802218165c00ae3c676801ac058250034603c23401d6d4e64800f4080594d01e570800608030bf0092348020c1f00c008e14500800a208024d905bc8c80780802bbd00c324801a08097150003208012553de4005a08015670c5e48801608084cd0030fc805c080035501885480280836011000084805a080006d08aae080de3d452c000e0801f49001718800448e580001a083285b0004ac800602e9c0005e0800089080008b03b82d00060aced8009208013eb0019dc800c0800c6d0145cc8226080b729007b9081e20808d010014a483a2374528021c4a5450001004ffb0003c0589080014,
  0x50164400a8197f54000a0807d53000588805c080371b0724c08028bd975001b0029cd0000808007f708de00801c064908001808023f3005748803e0800ab510ef3480420800a57025468808a0800f4d31484c809a082ea390001508096059acc0024acb9b4000e080057700ff40804e08004cd3fba4c81e439c87c02900803e290398b48018080017b0114648030080e4a9000554807808017a50009bc80640995dc01ca0804e9b0073a08028085d1a30000f080a2145434009835e84c00889cd9d4003c08000f104511480801fede401120835a730001b080480808b070007e0800ec850cc00060800445ae08d880826963b400562b211802f20815be10011dc81d602dd58001808002c5009488800c9294b0001c08044650006d8808c0930a000720dc2a4014801bbac003e08000b503b2f080a208024af118bbc8024053804007008000c50783cc8014,
  0x80013d290a60803c0d2678009801b8c800640800a99056e50803c0803347000d98804440811000a232143c005804290c007a0213680226b807f4005c6faba400164bb2f8001a080134f007d8c806c3b8a74001008010790bd24c80147299a401660843d890000a8801a083724300041c814a0baeb000d6080951700018c8134a6b044005808025f900207c802c08008e93533e4801208002f5094ed080a008003710301b081260cc42c00ae81d188000c7c7c70005c080e5cf005998802a01df5c001803df4c00064906a800060225ec000a080001db474b8803ca5e5b000080800d2d16820080be23f3f4002408007c950220c80561147700070055ef0001e02ea4c015c0800f7f0606e483500801105002e6c809c1ead8c004c125d540026081db25000700805208006c501ff2c80f208042230027b8804e,
  0x802cb700b370801a08043a501938480580800305b656bc8006080010d080033d013501001409bb880058080038f008e3880243d99e000660814e7b0001a480200813987000194806a08000130ea0008068076e1000841ea74801f04e5fe8030608112cf00314480360800641003810801a08009fd2383ac804008198e500020480060800be1039c30800e07171c00360954f8001e2601bc000c09c664000a0802b13013020803808011d7001bd08046245a54001e08018df00e71880444e59e00070080895100ac80816208005a7b4fd8c8242367d98013c0800b03549e40800c1d73d8002c0758b0003a08053990002f4803808002f54b8f1480ea037478000608015250021ec8070081205f000c6c801e0804327006630802a0b6c34004e0801b730016808014342808004e08007cd00b9a480540301b4006008005770102bc80186be54400d8d3e52401420800419006bd080a8,
  0x7f5750002088d95000220800185042834803c0801f0d0082d48024569c640006080068300a320803608024c500a14c80246e9e5c002a2c3868005c8352e0009429f4d80344080e27900065080180806d270007c08046080028d0335dc801a02cc800064700c98005a0e4cfc005c1e8084001c0803e4101032c801808002ef08004270170f5039e080150b0112e881cc4894b000480800101757380801e023064004e0800065025728802a0800e5904ccd48014088346d0000648018080085300638c8004080044f0da0dc80382a6814005a08037750020f0803c0800ad9030998803608007ed1aa5d4802e02b7100042080016714175c80260801421140ec0800a05708401b008012790164f480fe080056502711080280800047080004f0e8e0100c20507dc0246b2a4d000720801a8705ea6c8010081db6f0001a480140814da3000514801608006d3cc565881fa0a57b401380c97ac0022,
  0x80605f000390830008003d7006f90821230212c005808007db32a00c819a08534190000588006268fb4001ec9e020001e080044f0cffac8036080006d080010d0fc8f9000c0800c6103ade0803c08856800340814fab000480800608008ad029c7c801e026b98000608027ef0005ac80cc0a126e100000c804a080b3110004008006080074f3143148052080004908000c71bb611002c193a780268080350902aeb88002bc611c0088603dec011a03e760003208003472311e4803c2f7c7c01060801e95005f888042082dca700033c80680800a3d02ef948364081c54002a0800209080039700b7d9002403f3c0008c084c98001608006f1011bd4800e08005d5025ae0803a0509940012a0ac5800200bc2d80084080715d000400823a0e22ec02d60844df50000a080180816769000dd0804c080092b0066a880140d831000dc080007108002f515ac990030080094d023e08800c065040000cc0e448003c,
  0x80b6b3003fc0802c080385703a3a8806c293710001008004a3003f30800208008e9b7a64c800c9d3e1c002403cca40028080148d000c54803e0819345000140803002c4e0002808016390ccff0807462a11800100800347262de88032081a69f00008c80dc0fd0d4015e08148a3000190801c08008512349d8800e1488bc034e0801d7500e0c081c816b2b002222a97fc003c03db1c003608001990e7b688094080035b012720803c2d78d8001e1f4784003c60e57400480711cc0032438940001c627948003006871800360800be9010b2480127ce858001405f810001004fa70000c08043e700331880a2080c41f005a9c80964f2498004801aa7801aa08005a70645b480180808a0b006fb4806e0802531001418801831c208003411f940005c1a4dd8001e08317b700059c80160800125703fe080720809e2d0006b48126,
  0x80ada5002b8480040801bd1014f04808033b7dc00520ad5f800560d1e0c042c0804fbb00210482d60738c8000a08025e1001c8c801208006cd05dd508008042a40001ca155d80002137f54001c07716c0002080189b007cd880280800067057fa88048707c580012080e08f000384801208060e901062080420800751011514803c080023948c66c8024080014b00fdd4802a0800ae70bef6880241a424000362fadbc008008044400ac40434c00fc0818f3b0002ac80740800a9f03898c804e08000ef022580801809619c3000010803c08005990037588042087713d00002c803c0a3204000408045f700e0ac803e166628001c080b6d700a9208020080064704e0a080280801db70a2c3082cc704d38004608000356015e4802a08f2f8002a57a2e4006008116b900012c80de031ed801c80800fef00727884340818397000110802822b300001e09a1ac0042,
  0x39ebf8000c0800af305c40080c8132a70001c0806ff5000258804454aa30004c096ebe70000188086259a6c00102ae27401ee080099b00c4d0800c304508000a0801ae3089b5c801896a83c00680802113003a2481cc08006c50095f480e60826f0f000980826e080065b6b6c648002352e2000100800b5110368081740801acf000d98821c08003df11efe0800e0800101080021d01ddf500245f3ad4004876f094000caaf60c003a0c16e0003c16ca58001a080033d2ef9c4809608001bb015638801e03155c00060802ee700454080820a6082b00000c800e9a3d2000840800257056ba880180806a930074d8831008018f510b498803c2557500140080973900031080dc0803cdf009408803c080a37b0056a0805608098a7005c8480460801b3b005088804402fa2000300800277d8c20080220802047000804801a05de08003a058fec002a99ad4000127e4aac005c,
  0x80ae8f0002b0806a034c74002a081f7ad0007c881501a09e801ce080016f62b1dc80da1b0ce800365ac9bc000c0813ab700029c80361664c800460800013080079d0bf125010a020fd8018c125a70026a0387a40006080164f007f70802205e6440006080064106c00080a4959ed8003408002ef0800905004bf1006608017b9000aa48078792fe400f293d1f0007e1f3b64002a01bca000340cd5d80042080729b00909c805010003710074a480404494fc00441e9eec000c40a8fc001c081a60900009c80a8080112d0065f4806c0800f6b0dbce481c8080005304020c80c60829ef30003d881683bc898010408006c52eeb60802a1cec8c00040801e7100275480f2c8c9e000d008011a5065e8081a608000b52e322c81da0827e9b000080803c04c5f8003a0ac524008c0835d7900010c801c08b0b310000b480809985ac000608046d30005f88010,
  0xc50d800b862797802c009f778004cc76b60000e8a7f2400160465d8005a0ed39c005408007730026dc819e085fa6d00018082d0080004f04f9e0800225729c00ba083cb930000c8808a0802e5b005044801002c3dc000e08019cf008588803420bc500068245120001c01ea98007404f3c0003437471800140801fe101199080b491dc78001e0815e45001c848012035528003408008a50a500080200801d8700f9408078c77e70016601aacc03ec0212240022373e78001408015b5060bc080f00824ba70000e08006080cb53004864804008023290014ac805406a74c000c36f35403c80800641a1086c803a08142db001d10802c0c1118003a0802f7500a89c8006080108500b3e8800e0801ddb000a6c8012080139d1af9c8800a085205100030c80140800c250bf75c803a08174d3000af8807408006b9009320805e08457d90001bc801a,
  0x80c937000d6880129865a400560a5b9800c008026f5002648803a080243d001434807e080a5dd006918802c080069d00ca6080180800a490056308030080f077000190805214c85c005008034570339ac800615490000180e0d10001e0800fd91a858c805a7d8e200118c72b1001e0080201b0009308014d42378002e0e145c00200800355009cf48012714ce80024082d77500034080240800943001c4880160a9fd400020800da3005ab8805e0282b400fe080009d051910806c080136900fc08855e08291550006d48028020484000e081e29f0003d0802206b2bc001a0801afb001d1880a6b6b62c000e0256d00010065a3000062d639c003e0487e801326c595400703ab81c0032080014b0a9a6080180757f0002e0b75ac000808092f30023a48016080045d00f438803608375e500015c80a8226374000c2d40bc006e,
  0xb8b188009c08031ed026630809a081ea01000204815c0800e7101098c80200800e210019848006031f5800600a7442d00000880060628cc006c47182c004612eb08004a0582bc047a0800985018800800408085b7001728800c0226200018025110006e0567f400220863923000030800c08aac80092c53bcc007c01ec0c0374088b4f50000a48052100000bac37d08080080b7470004f0800608006650228a480608bf394005e762138003008018d902a5288014081468700034080a00800b5d14e9808008080046344da90803a080003d0cba6c80680be0c4004608001f368346080240e4ee8020c081f4000162988cc001a1163e00064057468004e083509900005481321a383800320237ac005a080009d0800175036501402410560800160804f7b010434852e0800665005f10803e0804e0b001f04801c080008904d70c80240842fad00045c801e,
  0x7fe6c00ce403810001e0311440088032cc402cc02894c01540813dc90000b4819a04565002160823dc002263a4a0002a08018350248c4806c45d7dc00b40a359c00200801609001414800c08afec006c7dcbac0030080982f00379c80101ada14005a1ad8b80006080008b01f6bc80080801d530780ac807808003011906e4801e1331e0002e062cf40024080151703698480da021de80112080215b001a1c801ac5fbd000100428d0012019f29000e60801525000fec8364782a6c005407a5d40036251538002a08002b300524482a08e857c002a08298130000c0800e082634b0008bc800606b36800240e44d0005a08053fb027164803414df3c0006080034701e6d880aa10bfd40018259d5c002a22a1700046030a1400782c9c1c006e1521c800a8,
  0x80026b008e7880ba0a8034009602f968007c0802867007770808c0802e970045c88010080003b05c8c8804a080c63500191c802208003a9021540806e080116f012adc806401cc2c000c08017b300666c80664ea668009c08dd8000c00800185018600803604cb9c000e0802ec30004e8802e080159b01cefc803c0de6cc001e0802629021258806e2076f400285d3c6c004408008bd00755c805a08006f1014e00810e0ca93c001c0809953000ce4801e080b0cb001950803641d72c00d8080023b036b648002080028300c7908046ad577c00322ce420001c08002230cb2c8814a083d69300003c83240282fc016e0800067078ff08210083db13000090814408001c9090438800804e4a80034080106901b9f08024189d38002c080227f0c21b08060080220300215080be0804db3008d24802a34cce0000e1a97ec005a0aac90004e0801cf91c402c800c082d4e100007c8058,
  0xaf57d004140800d030a2d8883a81db16800400de40800360196ec00780962c5500000c800c08002a500756c8012080003b080007f03f7e100c00800dab049f20805a304cec002602b82000540805d7900080880283777a800240802fe700bee0800601e594000601fab8000c080370106efd080500802975001b50808e080132d0010d480300800cc71517dc80080801ce1006cac801208a69bb0000208042140e340030b4a4cc025648acb0020608001f705c27c80f4032934012c0800c89016434820a0800251013a70801e080035906b9dc803801cc3c002a0ae1d0003a080005312aa3480120a36f8003808002f500ff8880240801f490202608034080282105e36881aa08032ed004284802008005bf04379c802a20e210007008017b9002d308008080009502ea20800c0690880036080029306064c801e0f27200018080109314737081780485400410080004312c4a0809c,
  0x803fbf00233482600801c99000aac8088080a44d00156c81da0815ba50027188012080b7f50049d4802ca1b664002ed114b0000808018550048a0800c28bbf8004e082656d0006dc800a03bb68003808017412ae7888058080c3bf000a6880300800611a4f0888110839ae800700818b4d000ee8808a9a06bc00aa1845b0002440322800a208019c7001b94807803163c0082080008904cd1082464614fc005c08080bd007114803608067bd000d40808e0800779847d94805008004d53c8764801c0800f07020e8c80d4099b82700001482020809d9700222080ec08002ab0e8c88802a0801cb700203c802a080eea300592081904b270000180800ad9019fb081a403bce8000e080091d0018dc812a814ea8000c0d950000380804bb30224f080600800b2d0516b081a208014cb00381c80380dbf5c002a071ae8000a0905c400860a96fe7000008804e080329900ca3480281a4cfc0026,
  0x8001f3080062b0129e5017408165e5000d1480922eac78026e0d893c000c1b17940042080092b005850811a10000352f529c80d408000ad080010d07732d00069ea808013c080305b0026108054080244304117880021436ec0048080138b19ec748034c45534012827ce3c0096080bacb000190805208165bf00204c801e08089230001b08032b5ca44002a0802bbd0021f8805e32e20c00601d826c02f414fd0c01b809f22c00ae080023300f338800401b5a0001a0804f6700197c801e06bcf000120803775002b54804608000e50239408042080065b0ad48480360815f6700111080bc1e8a9801a448b89001b6080040902ba54802e08000d3080051b02c41900440802777003a408064081c669000f18803093da28002a08366670005f480060802905003fd8802c0802c0f0a9960801065724001c4207c68001c0800d210099008006bd57b40060080040f004bb4801811b284003c,
  0x80266907fdf080ee01e81c007a3c280000480809feb003ef0800a0b4aa4006608536890000908008bb5380001603711c000602d70800662d69240012032208002c086a6b10001008030affd6000c622e0d4040e702928023a087180d00004c802205a240008c2f43f800100d84f8000e08040bd00703c801608000650d4f408044657478025008014b13348d8809c6e0460000c12cd68005c035b70000a0c0bdc007e09fd8000509b1d60001c0800167207288801a0321d4000408003b937f16481680923dc00ce080052982c10082bc083441b00037882420835da300032c803008051110006a4805208001c908002bd008401001a08007bb017f44801031695c001a0804ecd003db8801208111df00011c8016082b36f0003488014080026b00730080289e9670006e4845a4006608147b300036880841cd80000a6,
  0x8002f5071cb48004080bc6f000594800e0805135004478805a0802b3100680c80660862b800305db878003608032f900e44480060800e756d9a9080a60800f47053544801e08072e3001b1880140808ebd000ca0801e09962e900001c803c0840fa90002d481da08043a5000ad8857c0801079055a80807804e8f0001052bc30004a080076d089b3c804c08001af059184800635bdb800388e91a8007801f298002208068d10004a4801808002f500ee8c80022054e000580800773015f30800608000891faa6c80367ce498000267ac14001e287fa8001c0805437000fc080062cff34004e08002390096488050080035b08003c700e4b900e408013871edb10807612a6bc00600732240026080137b011528801202dadc0046080540d001158801805290800360801efd005f34800608005cb05652080420e17bc004808000950800107121bfd0044080088301237c81c00800cb300c72c806e025a1803cc,
  0x807217005798811a0803865005b54817208061390008708018080002b212520801e080157d000b648008080735b000224807e08111e50020d88006086f817000044802208005db051fa8800201a414002208002870e52008044080305500564880522180dc002601eef8009608014a1006424804c0a9086100000c80320a466000c4090783f000018801204da54002a0802e6f01c6e080060802dc7000d5c807208002390167d0801808008dd015fc0803e08574f30000dc8004277704003c080d951000c24810e08334fd000228851cc1869001c808010930d062080980b545000040813b890002b88008040a780012083504005a0c0940003c0802cef04f808801e08022b702c7048018717bd40030080214910c094801e0b1040001c08271d9000ca880a80806b87010a88800c091e6000de08006f700ba24803c08006530054b480083fef6c00a80803b810094dc804602610000680ec1b00012,
  0x56b140006080890b0001c88024080e7cd0005d080240b3f88005a080263b06b79c8054076e5401280eff7400520804429001188801e081013b0001d480240807e7900207c804a08020ab0085a0802a0801241103f0c8010076c14003c0801a05066fe4803c0800b1100189c8020080510b011054800a17a348000601989c009001fecc002008005cb1aa1ac81fcce5854016403bdd4002e09d0200068080e14f00029083306051b003340876d8006e27c764004012dddc0042034038005408034bb014100800e0800a93004c84801208003051156c0800a0800ceb0161ac8086080030100976080280802fdd000d50802408000c5017e0880265a1ffc004008002ab026b148042080621d0226688018080029500748880200801763003a78807e02f7c400400802c1700059480c60a6d4001460b29ac03ca080048b0266a0802c0c1b9800ca083c4130001748086,
  0x37bbb400a208bd2001200800f6708faa08544080274d00d728800e110c6c01c20809aff001318800a49d7b40018279ccc003e01aa68002826f5980048083868d000138806e154a5c002a2cd088002e08182c500047480260800577049a008034073b18001459b73000b205ef8c003c08000bf080018d045a8d002a0804b6d02ae4080480300f000083b5a60001e080552b000f8c800c0801cf30842fc8030055b7c0018052e94005408014b70010c480dc04fc5c00901efd2c00500800f5b464ec4801c01c1c4001e08041210037c88084083c9f5000060803e1b1d6c00f40a452c0042080092bb6ec0880300814167000288804403c23000b208024c5005c34803e080020908002cf036dd10360080010d01705081da080101f1bc7ac80d806a99400302c9f54001608003fd090e408086777c940022389d9000620800301004d448124,
  0x8005ad009ca4802a210da800c613a02403220801ab1005fb8838039dfe8022c081b1ff0002a08054080029513e5288020080103d005c08801c08008db0081008002080e80700148c8046067a7000a408377510004a8800a096a2c0060cdb504000e088a6070000688004080164f000e708002080107901d07480660800821002c2080788c2b500006080033d00fc1480ea08029bf02e430802e080265300faec80060800ce514aa98801208007551bc86480260804111008ea8801e08006c50c718c80340800f43002c64808c19bb2c0094080dcc02661ae58802f408002a11eece08220080009508001fd03996100720b24f400020800c9100f0c88034daf790004808000d3016200801e080b4e50046748056080a3a90012e88012080025f0207f4809008003a9008b3c800a035f40004201d8ec012208006df0c3c988016063bdc0078080057709a6148008080090503ea2c80040802467071a9c80243c91d4002c,
  0x20bf7c002e0437580014080015100ecf080820dd42401406791bc00060240e0008e09738c008c034afc005208013911494a880c208073e70007cc80e806afa4025208008c30138f0827612dac4002c24a51c00160802417010c2080b608f15a100003480160800bb717df7880080800ae70023a88084019b700112058d1c00561fd02000040802e07005d78800608024bb000c84800e080006b08000f1047a7100040802a2f0b8cc8800208001259b4c8c810208088610002e08012032e4c006c08014e70061b48136143268049e08a062b00003c823ccd28440034081d1c50004a480724541e8009c080007f080013d4b76810012759654008c134eac0096029f9800340326100012080078d03f7748008080137b024464802208186830001988038043a08000408004930048c0804ad75eac001608003d7216600800e0800cb502360c8010055adc0014,
  0x80023b0c8d9c803e0800fd1003c50804e08006f108007b50039ed009a08021b3000c60801a08917ef00004c80228dc25800bcd4edb000be07d424003258741000ea0800bdd0080148126080166f07a410860408023bf0011b8805408022bd0039c0800225bd84007201f8e8006a0805c7d00033c801e259a880038686168002a0806b4100021480420800c77048400804008001eb957a80803274faec00100801c45006564801e08001a3c4794080900800097080045d0610e10030080020908a0c0804808028bb0114f0803008005d52319f0802a1176cc000c0c1d3400087eba1400d001ded4004801fc14003e080b9b7000f98800a08000433cc024802c1cb1cc0100052d040096d4433000ea0ebb6c008608027a70006d080940801d710a165881f408256ff0000a08012021f7c00420800d8b029b88802222e024004208168130009f0807e0cc54c0078189bc40008,
  0x8019c70040b08008080002f080038f17cda1005446ce28005a08261e3000d248012081863d0006e0803c08000430989688094080013900e1c0806810000bf040fd0800a0800db700f75c80b09c2a8c004204af4801300802f450575b880200807385014668801208010c1000f04801008021f502e65c802c096b2b300001c80720822f8b00056880601fbde8001808075a70015f88042080215f0380e480042aa6140008080484700b0cc806415c78c003208001156f5fe0811808003df0296d0802608006470b977c809a056fd0003883de8000340dc4880018a4f7d8011402544000b668350c05080b8524001e08001a3008d18826a081d4010000cc80ba0800d032c88c08030087010f00006080805f12200018304f10001e08003f1080044f00650d001c051bdc001e0800185840780801a15eedc00642d3744002c401a740060ac35ac0060080296f0147648024081aa110001f4801c,
  0x801e8f070578801e0800dcd00336c804e08001511a0520802a36db9c008013b82c00de0375d0004c33c04800261c3da40028080059500e18480200f6784003c0800443080062b00678500340849675000054801a0d587800a209d9acd000014814210aac001100a15a0002e41b5cc00a2080fbb7000c00803808018f50020f0858c3835c8007e190d4c0018d0bfcc002c04ffcc0006080085d00e3d8800408016cf034e6080080f4b500172021c3c0020049bd4003c0803341027904803a08000fb1fdc40802008016a901fd808006029ca4007c585bf40056080b9d100035081080813f250001c080c0021bc0000608004c7c1a5fc8058080a60d0012cc80060806f6500a308800608072f5001e3c803608019930024008162080a8a900c264802a080012508d978805a080018502916c8084080077901d6c482b803e33401e60800115080079f0145b101a45f3538009c,
  0x80205107f14c80360805fa1014490800e080671300ff7c803a0800071025f8080b4080010701d718801825dd78003c02ee30006204f24400160799800038025490014408bc18500003880282fdc48002c080476f004360802a82b374005e080085d2f28908062082ff7d000904800a0a29a800064c67f4002c080094903403c802815f36c00320800107011ae08030080047f00ed80801c09a2b7300001883803c76a80028080c1150015d88026021434005a08060bb00894880ba51d124005e0e2ae80024021a80000ec0984400dc0802b69001674805008149c500201482280800d3d002b24804c113e74001e10e348009055aad800380818a75000b6880820d839c00da08011a70fc9a082dc080079f013718802a0800823001c4c810c0803457052b84821208d748005402c210003aa26c2400420800199064068800c080020b08004cf01e5a10054,
  0x86a7cb0000ec801008e3d400240df07400120800061047058803e080079f00c23c80100802f7d0120fc80500801cb7000dac802208ca9fd000018804401c0d000303cee7000400801cf9003ff0800e67d4f400fc092a2c00be4dfee0001e0800355033c84803e2ba218002e08000470800059069fe5005408156d700114c857e0821e4d0006f8804611463c00021943a800160f5fc4003c259944005c024d54009c07d6a401e00805c870028b480de08020ef015ea8800a08002650091d4800608b6e0d000018801a6af73c0018d797140004080037185d28c800608004fd2c8590803808001fd007a0081664abaac006c0803b1b001d4c801846f65c00261d40a0001e0801ec502162c80160330780008032bd8001216ce5c006c35e11400a00800713004914828a0807e71002ae88316067344028a1b1658001608e47a300003c8018,
  0x80b56900093084f2080e3d100542480540800eed0ebd7c8026080871f0148d8800c0801567067240808a080062b002674803a0802047055848804423d8300036083f48d0004e480160802dc5002a78801ab7a78c00180caa1a300000480b8080082315993c819203ba60020a2be744003e021170004c26347800141540f0004e0bfb017000004800c08005fb0838c480300803e1d0006d4802acbf6d800b806f7c800060db2f4004a7475a800040c4110001e1e6f2400140a1d5c00ae08197bd0001f0804208009556a774480181cd4ac001e28e22001781f66b0034a080092b0566bc84aa08002694f6928803c080187d001c30800408ab12d000018800e080961f00988c8012082d91d000118801c08279050003f08018a2ebe0002008005bf0054e0804608108eb001c8c801a08005f30141e0801c08101330016388074080016f02f000801c0803dbb007b78800c080013d08002650139b10026,
  0x1c6140014080247d000eb4807008001a504547481b80814bb100374c81a2ab0ee800204f18d8002408031730016d08036080016f080028701d42d004609494b9000018803c671d000006089601100003c806608001c10372d88002d1a17c004c080023902dc6c800c08006cd00e28c80120802e7f026d90802008092d500083080f0080095f016a50803a0800abd114f54801e02e680001e6645cc005a0c4d10051e0801b59003ebc802a4ed700000a380a9c0002080800b005888804004f54800481ae93800de5ff844017aa525f8002607ab3c002208009070a9a2881a4070b30002001d5f000242b3658010e08740e900008c801c080008321b7fc80380800d3f0998e48030080035f0050fc801203bd800022081be7b0000848026080c919004a90800c07f658006a080074b0bd6b4800e0a6c7bb0000088018020d38000c080046922cea080840363280034,
  0xa293a80024032a90005601d86400b4086341f0000348004087170700002480d2036f90002c080543702e4f88606d606e401e6cabb60010808001a5020c90809a218ab4003c080065b36627c802a1554f00030080077900d3b080068a34ec001a1537900034067848000608018e50068dc80020803f7d0238e88034046cb000480801297005b80800e080078d036b84800a0801afb0046b080240800397255d388008080224f0008f8801c08000170c684080c80245900208082a3c10001e08170080064d7c94c080c408000ef11b3c880260807d330002cc806a026448001405b7300004764478003c0800755004590800608009ad002394803251868000460800337307374800e080125f0382d8833a084d0c500005482360aae99f000008805409313000960800529002d34800408004090fdfec800602d390001a0810ff70000d48030065ddc002a45be78003a,
  0xaca094000c02beb4000c060ad4003804702c006401be0400fc080568300252c81a008000e5015f3484f21dcc5001d20800a850b6094801e08012b3008bb080120800407093cb4803808714d900011c801e0503e00006082a0e300010480d201d6f000460847ec0026033758000401f230002a08003290112d480cc25863c003852c154003008000fb00e4c48034d6014c00067e0360003008ea40003208010390173d4805408039b300d004801008001bb00cbc4805408009719c7bcc8074086d30f0000f48786080240507863880120801fe1003c1c801608000430940088024080017508003b3042361008a0800c89823284814c080032901df7480760820dbb0003a8804808013c309148880080800fe90509188010888a6800560804045011d64801e080058102936080221000017bed6948006082dcb50002d0806808037010056008010080083f0277e0800c080b48b00022880562561e40022,
  0x80022d774fb080ba0828297000eec814e0263a000aa083c1970001b480e404c2f405020800101087d8080140870b2300017880a6080124702853c80de0800067070470807e05ad740018d1d80400068faf1800141ca6f0003c0802eeb074a9880720800b2d0022cc803c494e640034080b179000ffc809e01d9d8002e0363b40096080491f034b30800c0657480086c2e634002408016eb005ce4803c081cafb0002e4804608011ab025080802008020b9017140801c0800469581e98808032afe8001608001510163148078080c401000474804408103e50025ac80480ec05403c0080228701843481e408445c0078086db8b00005480aa08058f1008e28810c0801c81047d90805a84cb04005c25927c001808001f32d3274805a08019ab0031a0807008000612b2000814c0809527000238801e08004c700e56480100802fed0679ec80362a8520001a250a2c00a208029a702c0d8800a,
  0x800a5700f610802808000ef08001150cd3e101020c2f4c0644080164f0056bc81c00a3ac400c608000c5042c48803c0803ee10004b0800e25e904001204f9d000162ff244009208000491129c0801c08007c3707bf8803245664c004c08009eb002c648086482a800040032700003c08002f502728880440800acf0f500080300800fb31137e0804228a86c000401d34c00b0b49cdc0030080052f011bcc80160801d4b028e48801857688800a20814899001e3c8014080110b04da94816849233402105ce78c013811590404da0358e800460a07e8f00000c80380346b400520804b59025f08802a0b934c0012081d71f0001e080180802cdb06a110802c01df9800280f19f800060800c1100f5f480060800c732fad508008082e95b0003e08046080099b0329ac80240832a7700005480060800fd3007080800c144f480030082c5e1000618800808630890001788024,
  0x80020b01d6c0800a0811db50029dc802cc0c0bc0048082abe900008c820208015d7002dc08030083a28f000060800844cd70006608008db01348c8010784bcc007208000df0c090080060801aad000da4810a4009600072080f53500031c80660800851121d3083720d439c002808003f100ed3c801e0800cf72040c0803c081749700220880440790400022050afc00c80803c5300430c8004bebc3c00960800653003678803808002ab7945a880220801d530a30a480540800a1f02016c8290b02d6c019c08002f50083048048117e640006080d565000138808c01bd100024080b52d00a47880040800373010200804a082cbdb0009a4801629a6c0009e033a940028098f4c006e36c8480064325c50000c02890800600be2a800440804ffd01787080180804f6700068080160800a3953175c801e08014750017288008080a577007bb8802e08001c10cdc14805638b70000a8,
  0x194a2c006a0800b230a3908805c3f38c00006d470d400ae087d1800a2037084003a0472e00032080e42b0055e481060800709010dd08158b6a2000268080898100e61080a439a3b80016901cbc00ae08089450003608038c087d003360802a970083b480a802317c003a08301ed00084080184d3f70001e0807669004d4c806cc90cfc00020225b8000617da940036080024b011000804c0442f8005c08026ad0220108016142b3c004e08000d308001f7031e4901c47c2a60006a0813fbd0000e480180800047080046303db5500620800d2b38d628802a0800c5f969e148042082c3db000ac08040118440007e0800359005cac8114080210d000c2480c811216c011e0808f4b00f87080480b13c0009c0813c790005e882ea08036ad0005fc80721866b000781078a0008408ada9500002880402aa6080030081a22d001128804e080205f00120c800e,
  0x2bfee4001208001cd01ec608338080015d1f57f0801cc21f78000c891060001e14c8ec000c031284005403cc3c00b60815f6b001fb8801214f434011401e04400060802dc70046a0802864a190002c0801c810e91688006066cc4003c08012b52707548096080262901376880409d5528000808007db045548803a0800cb92c8e54804a082ed3b0008f085441adeb800d208003fba3c5cc818c0801f9700246c80ae0802b970165f0805008015250626f0801e62b28c00100819f4f0003248020236af4001210bf1000520800047034404804e0803a2b0016b08020080144d06ef50800a0800a6f01df4c803203ddd800121cea7c001608000894ac928803c03ae30003c100002bb58fd8803cc72cc0003cc59b08003e080121f354adc8006073ac000280835ea90001b0802008007370fd5708028080048b004920801e080043f010194800e0803ebf0041d8801e,
  0x31668003008011c501b4c8803c080005308e92080600800577002a6080062b9f2c001aa2c6a000400806ebd00036080063dc3a40066080004908003590698590062080122b001b4480348042dc007e0800259080d60801ac11eb4001c08042f1003774816808024c5000bdc801e2c6748007e0800727005634800208275d1000118808408003fd242ce0801c0801a870b2278804e08000890cedcc804802718c019408081c70004b4803a3c8d6000560361fc00d8212c840030163e0403ae08004bd004e08807e08002e300c6d480ea6b1cb80060080007f031f88801c0800c950039c080060804a1d029afc805a080004f0c5b80800809b28c9000010802e11d204001812f3e4008a3ef0d000261fd14400b4057b2400fa08018eb009af88006055d64001e08007551f34a080246981d800a2100013d01e98483e60800d13006ce880580b8098001a26c39c0010,
  0x8001cd24f5d0812c0860457000138806202f1f400580800f4d0601bc806c1a897400baba57d800140800b29077890804e08007c916147c801008009490b7dd4804ab98940001203bd1c000c54a60c001e080099b04d5d88030081e8dd000668802208043f900f2c4801a0817527000d70801808000ad0fa6c0803a0806f1f0073d4801e080dc7500273080084f6000001e1ccce400480800f4f00509c801e03875800580a1fb8000c08529f7000030805c1de978001c057cc0003808058730169f0809a080443b007d9480020800ffb026a68806008011f5001978806408000e500fff080bc0805e0d014f9880426eab24020408011c3034bd48082080078d237288807a033e4404621d059000405e2ed0007e222da40006899bf80020594a1801387f3a98000a0507cc0006101418000c08080c900066080aa08014b11a5a14806a7f45f80060,
  0x81d3e70000f4801c037dac004a132f50009408dbe8002608001cd008084802a0800dd32b0cd8800c4acbf0002208205af0002c4807e030b70001e0810ca90004a4800608450e3000258803008006f7004e78807a077efc0018080008908000c10596a50010080481300065480120800dab14e680802496b11800240800251058c508284485d8805fe02f61c007e2c049000060816b49000a148014256c64005e08000e5080043f012f01001408016e517edf88030080188f00a2288030d928a8000a32a6cc0078080157d021f0c802a0800509113f4080063629c40096097355d000018806e0812dd3000914804614d8a000b608004930227cc80300c70bb50000048034088e7b30000b4800c0934440030080006d0340bc80e0066efc00360330c8005a15154c008208009ef017df08018081f00d001920803c0da7d8002008315d9000448802807dd1800380800bb952c448870c,
  0x8013d513e26c8036080045d04cb38801c080010d0d6dd080300800d4f0029d0800605388c002c08a1b87000034807c080085d05cc9481640802cad0424fc8054080018d080047f00cf8d017808072110005948222080059500c3908140164ff00240059470008e1a736c000853e1fc0066030a18007608009552494ec800e295af0009a082317f00015c808608002a5029cf0803a0800239266a9c80080806e4500023c80100a69a7900000c801402389c006035d0a400047b473400ea6021180054066f60001225e5f4000c080457f02a81c803e081d9dd00095880060800409009934801e08001af0d08e08036080387d00b63c802e31b078004a4550a40010022ca4020c08027b30013848102959e4801c008003b304738880022f24140300031aec00548f340400f6080e951006a90801c045eb8002408001519a9ef0806e089d0ab000034802eab4de8003e,
  0x25ae800f008383f30006a88014025a20012a05b91401b2080ae2300018880103c83b8033e02254c00301a968c00227fa088003e366f4c008208013d90014588132082208500012c8014808f0400161cccb00044080046301b0f880a80808207002ca880960800c5f00292481d2507618003c0800449d418d080500804f8501999080180425c0006013fb80001e080a21300820480120806f0d000d60802e70f9ec001e0648a8002a08029a100102c80440817b9900016c80540d79cc004208175a3000880803c4e6ed800040810001001800802408a313b00001880200880f77000028803c080c5c30005008036080065304249483f6578f6800c008a6e8300002880700c4ed802e2023e74003603c6a800120803dc900126c802a08000b3121020801a032f14000c1cbea4002a0800371137f0080120800d8500284c80ee080010f2a5d008026,
  0x800709077a6080fe98d16402ca2562d000de0206840288402884000608105050002988018d1aef8001608035bd03177c80500a216fb000014809a0800dcd00e958800604a31c004e080039701b360806004e4e0006c080474b039ca88044081a1730019008004b519e8003c0800883002e80802408000a708000c7061699002a080099b002e4480e410b2c40096080f1070013b0806606344400081fa7ac005203a95000d808000b505d54080a45426d802a00801e95176d68810ea860f4000a3a1b680068080134f36a888801612c6cc002a728fe80056c4920400040800427076a94802a8291100024555708001e0edc9c003c97bb3400a2084f6b500027080620807f4b00026c8046080051b05f8208008080044550d1f08004080f7510034c8805a448bb4002a080b40d009c008038080004f057fd0801607fdac0030cd0cbc01ce,
  0x15f2f000882a8340003c2542380018080743f00073880ba7dbb840186351a68060e0802f2905b294803009766400300af5dc00665b6eb0004c089568001a080085d004a8c806001faa40004080018d0169d480b408007eb03f84c80080541fc00280819bad0002dc807804e21c007e0807381016938801e08019c704ca64802079cfac00160800a67860d00800c024528002402dd2000080800a813b8c30802408078d9000388802403700000a8080582b0002f0806a0803dab017c4c8380514d8403e846e09c00361ff260000e404bdc00400812b11002304803e08020fb009c28800615780401f80814651001604802408005fb0116848016080cc910003a88038183a88002e0800e5d00b88c8012268c68002a083737900033c803608004e135e81880243055e0000e080048101da64802e08009770182588012053e140012,
  0x82dfbf00034880185dcee8002c0800bb9003dc0801e0658fc00ae04b2680034080271900084080540800827058038805c35caa0001ea463fc005208002e3b67900808c0801efd01a038806a087e4450000248050088670700001c8004be0fbc007a383b4800100824cd7000258811652256c0004081631f000f54802a08005170082b080300245100078c7ba8000aa021014015408011e7167334803e08005fb16c40885d60800607019b6480480803daf0003d4800401bd2c00cc47e52400380867ec00100ea18c003008255f50001bc805c080017b0f643c800402190c00360800dc7093c308032025e5c004c0ec58c000e0802ddf0005d8802a0803e81000ba4801e08014e32121b8800c08006df0033d08078c2bea0006608000e5080010d15d725004608030e501cd588042080a9430003fc804e08017cb011898802454b3a0003814f050002a080489b0004ac8006,
  0x15ef9400c6080071300bd4880d808044801742d9f60000208006f7002734854616cf90004805764000220802d1d0a665c804a0801727000aa8803c08006f12584708030080031d92d6508046080062b00ce7c803c080004f362a5480620800c256cf23880d6080006b5ec29c801eca3da000ba0e853c0078086c3910000fc807a08019c7001108803056981800240803d3700fee08006085305d000064802a0802fab00148080f02a2da0001611fc640044bd859c009c0222ec020e080207700e47881ac080263f00914080460809d610002f48012083ae8b0002d0800804f4800028034050003c0803a31022158803c08003f100d2c0805c080055700417880f408006470631208042080152b01395c8134080047f0f21bc800c0bc69c0208080d2a30001a480de08b1365000030818c0944b8002c0800251007ba08048ca3f9000366f029c00a60801b41001218819a08004270c8e84820e,
  0x5e7ac00440804307020f44800c0800db70144ac802a08028df000568801c7c9e000002080025902bab48010020b5c0048083ca8d0000e48026a75d00008e8e8a740014080077302b65480060a51a1f000010805a210bfc00220556980012022254003004703400420800a39beddf080440801d7502c48880a008006a1002f88800c084d059000030808a0815d930008f480f0084dbeb00009c800808000c517e77480780803413004de480820ec298020056b528001c08071db00f1e0806808001d31c013080780928e2b00002082040812aff0000c8837c08048790025e0800c5ed62800866933640022080004f080031d0b35f9002a02e0bc002c01e28400040800d3f6b8b0c801e5933b800080bff18002a0808003001024802e0801537002778801a11f05400b42d3f1c00cc080102b003014800a0e38800042193dac001a01eb680016080109300a6bc800c,
  0x4abcbc000c048504002018a75c00064bbb30001e080c46f007364802a0f5a800060080022d0136c0807c020fe8002020acc8012c080982f006fd0815a08005fb1ff11c813408134d70007248010080920300027c84f201e69000200d78d000521022f4007447442400520807e710002a0800c080019101ce188038080563f0008988016081546f0009cc8078080419301341c802008481f900004c800a604ff8005a080089f034bb4809e021e6800243604d0004008002330f2b5080d408049b5001d1880a0d28da80086080068500ee1c800c394f7c00be06cb88000e080041b06580c8012037748003a36996c00080805a2f001844803401aff4003603f69000b408004630058c882ac253350001e035f94000e080bb69000518803c0447400448277cb0029008023b1005dd08088080006103138080200906753000040800a,
  0x76b04002e08000bf0800599016ce1009ea738e40010080085d055fec8014082a3470004048066086262f000050804808003cb1a4ec0801c08065a1000618807251a9740014903d9c013c080302306228c8206080033d0273b8800c080132d1320e0801808001917f52308046080211300116480382d51f401da0800d21001a808216ad161c0010080018501ffd48074080215b00ddcc80e809be1400121e0bb8003001e1980018171258005a16ac7c004e0800a630074b8808a6b229c017608036110191d88010036a98000e18956c001e080252700860080482a895000cc7afc7800ae42de1c02fa080b21500c1a8825c0802a9d00111080180aa1600002089ab43000034801008042b500e754803e08001eb062500802e036e7c002ab2557000fc08040eb0079f880300679f8003208038b700f7948016583ae80096642b4c00a826091c003c,
  0x800185011ff8800a08008c300b07c814c08005db72423480580800593004fec806608038990020108168080008b09c3c080140862c03000098808a080004704fc54806606162803f00a007802f808019790334c8800c23f5b0000c08009590b1108808c0806ae101fc60802e01b7ec000e0804b130028a8802208008f901aebc812e080074b004df8800a832764004409b4f400360801a23047600803008bd9b30000a080a808048f700757080100800c95001a7080ea083d6870000fc8048080002b08001e7076855003c080dc9f0008ac800808000b5015b0c800a4d1150003e0801f510008fc80be04189800140802be70025d080580e21a0001408011c5005678804c0801237397da0804408004c70062188046081363f00306c832a08003a103769886180942a8000808007cf1141a8802a080ac8b00197c804803a6840012a142b0001c08003fb0813a880083b8ce8000a0811c3f0009e4802c0800841001d3c801c02664c0044,
  0x5d3b88000e0b27440010080ed11002064800e04d27001920630a400ea08012d100ee18823208002590994bc81403ac7e400fa080024102a120800e27811c00880801091125bec80200801fd30030ec804c080534700d464800c082b777000b7c80300864549000024800608014e3015048803c08006b90025e0803808005990077b080d608004c111e2b481fe0802c8100e38880a80800a49289728805c378b0000180801543003910802a0801f4901d09c8016088ebf5000030802001ff700042080009d016774813607ab20004a4bd45400363bcde0008e17901c05765093e80020080051708006bb004c1900300812175000548803c0803143017300802213b084001a08045ef002818804209d4f9500001c804c08047dd01449c802a0838aa70000488050674cc800240800dc9001550802e086aa5f0000fc805008000b5017114800a0804d8100036080180802329003150800208b9b2b000014801c031554003e,
  0x3351d8013e07ed4401380859bf3000084805a0802c590bc208801a624904009a833df000260800abd0023ec813c0f6f9c05fa12d3f80002080003b049354800408079b70009e4801204e0d80044080003d0e25e08012152a14000c49465c000c6cf884005a033148002408068570023b0800608019cf002d348018083d157000284805212b5b0005a08019450012fc80fe1e1280006a08018ad067aac802a177be8000c08041210177c080300803cf1000ba081be08024af0020fc80dc0e2e6c01380696cc00500a4f24008417d614006a08007554f6ec0800eafe9ec0058080032900585c809808000c1080019101719501027871c0005802127000cc080055d17ffb8806e08007f700d39c81980800b1500170c81440196e4001c0801d95000f8480420800577021708800c0801391174d50801e0802e9d0018248096085bdb10001688008019ee80028,
  0x80059300b530864808000ad036920801ed542ec003c0739240012080011b1abce8802e024b4c000608011f504182080080801ad5000a308022080032900543c80065778c0005008001b100c0a080220287ac0044080060705620c8052080005904995080a8080bd41005be0800ccd63f8006e080008b08002b30a552d004c4a574c0024080204d0034ec80ce08003d704ca90803044d250005a081bb1d0000ec803611a8900064080092511ce38800806efc80334080fe93001ef08086088a51500001c803a9ba2100074080375d0326c882b80323a80234376cf00024093ce800101624980054526620003c01c248002408002f501626080d2996e3400aacb5f48005813ebe80054028950000c08025730274c8800806f5f8006a0800e2700cf8480240800185094e848014265ba400043749c4000208595910000288030080021d0070888010,
  0x800bcf45a03881103864f80016080246b005574805a01ba9802f408000ef64e240819264463403863347900006080028322f27c801e0816a81000c088028080155f0633a8809008013490167288012037fec004e08069490037c880a438a2f0008808019cf000b40803e0c9600f000004802e0800209235158800e01ccac004e08871ff0000508012080013dc0ec2c805408e358d00001c80340858c8b00023480140804df900046c802401d0ec00460800d4f1a568080bc082481b000358814e08004ff05fc04833e0806f4d01b9b08048c912a00006080080526131c8004085452300035480240819d8f000294801409635c008e07ca400006089e7400e60806c8f02004880040802a2500066080e60800b11002f5480f608001f7119a98805a080475100f074804608240190000d88024080072700be2080740801df5052148803408010f3000d50800808029750008c0803008001af0800283012221006a080035900ec94818008037f303c72c800e,
  0x80f8cb000804810a080016700ed808246080c6cd000124847e0a5be800f0025818004e0824ba700012c80180801f9900a89c803208003df293ed880363c41bc002403554c004008014a100e604800c14e4ac00080806fcb00313c8070080010f1720148026080084101592080608c6120007648c65400b6080047f73af18800608000170a774c8022080138100823880bc080499700278080480b46b000543ce318001040939800c8080dc270015988040051078041c03926001f60e21dc019808008e90487ec802608008bf00ef688048097c797000028803a506844000e07a7c8002e08441190004d480f604bd50001a08005271fb10c80120a10a8003403a6b000da1be13400060cbef0006c57ee180024029350004c08002bd1ce1c880320801afb0138ec8004019c2c00020811c3b0001b8806c08004552886d08004080443f000a388030,
  0x881c08006c080089f0041c08064080003b0800577053e6900740e041005140801f010026b883060bfcc4003e0800b114e09a080465aa1dc000e0d1828000608efac003c0401fc002e61393800ea0804459000e34800820c564007e085c4a700003880ea0f79fc00121c3b80000a08020c3001b6c8012240b88003636eeec0002080833f000268803c0800a21045620801c0802bcd00094880442dfbe00018080e1bf000fb08030087d491000110803a0800223050ba48008083628300036482160706a002940801b37002608806a937f8c001a032e9000300805c51028450802a08006df0102ec80f00ba3cf3000004824c042404003a080020b00717080360800d870944f481580809feb001a9c806041539400065f02580016d5a3ec0006080119b140130801a080031d645904802e08704350001e0800c100002978d338806631ca640060087bf2b00012c8054,
  0x8046270008488208282be800780806d7300133880180800223116bc880320972940006434798007c7e17a000120802ac501a2ec83d40801a2d01db9481b008072cb00106c80180fb26c007805b24401b052498c00541a8444000a052e48001e782154001e0825ac90002408092251d7c00040806f3d004f1480180801e170294fc80060806b11000948801208002f908003b300bb75003201beb00006083d7d500010c800a11c2500072080018d12033c806c456ce403600803e0901d54483569ed9f8008ebdb064000e0800167019610801c08033eb00172880380ed308004c092a300024100000b8bdc8880e60800c9500c04480ee08001370149a08060080ec6f000ae0809c080019101ace880500809ac30039f8802a26c114001e0800a970f1cb8801008003a91e06788078080e90b004f98806e08001cf0403b48006081d11100098080120800dd30734cc802e080007f9357008074,
  0x7be800004022e78005a4331c4003c08237290005c482360803925040a60834808036e300041081ce083525b0005fc800c03e17400c41000071362c34805a1915e0002a669204002a08917800860804ded0366bc80060303a001020801d09004994811a0802f5700210880462809a400260802ed30121f0801c08004090129a88054080bee5000510800606d86c000c080353300cfb48006080010d6dc380802037ba40000a080045500cabc804e0800acf0042f0836002691000b0045d9000462cd8f4003e08005cf0039088022080040f01439482240803661000a6c81f208032f3007e688054080011b010f70811202a29400ae02b710005c3b9dc80040089d3a90000a8801a080321703d3fc80120800dd5015440800c0b1098002e08000950399cc803608001af07a22080d2d0b00c0038131794000a080d355000bb8802a080521500075c801a08103630002f080fc,
  0x80b22d000cfc80560801b7f00d9108094080061f0b99e880ba080184d0017c480ba08000ef0e23e080b4080ff8b002e088072532e54007a08001b100c62080180837f25000490800a080bdd100015c806e08007eb08ddc0807206d25c000a03b32800f203f8cc001e433f780018100004354bd3880220800565052554805a05a1800164080380b005458812c0800b152220a0839408000b5019ed88032080446500da5c80120800d8d01f3308028081e39b001320805a0826a5f00006c800608005770202e0803c080062b2686c88012226aac00327b8c60001e08000b501d3cc800a0f2a9000140867380276084e4310000748178087a74900005480427f62d800300802441000c1880021a52f400420816d3f0004608004080037700abd88062080894d00790c80be080508300079880840876e6d0000308008080135d00a180801640ff2c001205a0900008047c20005208002f500f7a4813e08077410078008140,
  0x1e822400180802f0500a18480ba080034708004cd00f4910064bc57e80036081056b000d74801e080195114880080f20801357000c14801202be28001c080296f00d5c08018278f70001a030b74004608001f326a57080a81fb18000420c86c4008a0800ab5005f88804e0803577004bb48260082e6ff00004c814a0a3a7e70000088186080469d0010ac80400800665012b1c8006083aef10000608018080336b06ab90801e0800c7300a74c80aa020f6000a80622f0001668fbec00780800fd90585b480bcc2fccc000419b38400723d00b0005a214d1c00f2080002b82d818806c0718a0001804b4f0004c08001af076518820012a0e800be27789c016808016b500f834803e08002ef0e18b0803ac7a1b4000e0e174000946fb59800f072aff804163f107c002208011810b7e2880020357bc00240b050400a85951840028,
  0x2e78f800a82460a8000201c4b4003c198b0c013e08000ef08001750145f101c642e25c01c818d56c04a44d1f3c001e07d430000e11d02c00701f14b400ea048fc00050080110500286080040815b69000648800804e818004e081a1e300031c80244e5edc000aa107f000081a8580006a0807b3500fc84803208345b9000778805a696e440022082c6dd0000908014158ab8004208003d70077448066ae1e8800540803f7d0007f0801e080addb000494804e15df4800460804ed7012dec8212080d5802a008001f305ca6881c20800bc304f6c4801c39201c001a08013bb005108803408000b51275f08018020220005008025f7042340801c15fee8005a049fec000604d4d8000668529c0054cd806c0050081c30d0010c48004080074f010b9c801e16abb0002a16985400380804f7b001694806c,
  0x20d01800ae0800d8500105c8038089b4c00f408031ed00b4e483620802e1f000cb0806608029c300f94c801609975eb0000188116020ecc026405a38c000608017b900323880c408015c1177810801e0820221000c24801e0805dd7002e3880500813b80010080003d075eb880540331b0000603474c003e237fb800be66b694005c3357440028089e2810000248024034ddc00360801d8904f6b0801e0800761d5f99c8014080051b01aa1480040800fef027e4c8048080017f72269480a4828b6c004c047bbc007a0802eb70022a08034080047f198be8801a98885c039c080055713893483604eace40022b521c8008c080099b001a3080667b7cdc003608027170146988064031ef0002408004e10289c88008106858004608bc6350000248026080002518c7c0802808000c5051db0802a0be47c00a2130b1800240800241006f9080020806227000a7c800a,
  0x804d27001878801acef884003c570c44000a0803e1d062cb88038080187d12db5880180233a8007e080473500b4dc8036080016772c260800a08002e303987c80622ee6e800300802b4b065f1880360807a59000cac80120800e87001a08803a080b94700030c80080273a4009019ba3c006c076624004608006475219d080140800611006ce880ac080326b048330805c040228001c080002b060a208056080009d28e884808e0800c7360c048805c938360011808e890001e1ab9bc00481512fc0008080434f0132ec8012b6e31002b01638900060080c2e30035d0808001d950007001de50012808003f1ab1c6082e82dc3b00186080024b02350c80180b5334000c0224d40028032154006208005090062c88006d819b4000a1570f800680807f43000f988010177c18002408a39000123da2140036080187718f900809c,
  0xf079000100f03300002037b7c0018080080f01ddac80100803a1303cb7c80da0806ff1000e18800647648c001801c6ac001e081a8c3000a908046026d6c00362fc7d8069608007572361fc810e080094f099b70805a0839379000204802409ca74003c080065b02b20c802608000832be1d0801008008db00d530802c08014e3001bc880660800e4b015f5c80361237400108080011b04e730803c165598002a06635c005a080015b0a3c1080060d627c000a0801183071d90808608004ff09de1c804208098c9000280800a06bb5c004a14658800780cc5780006025cc40028080069d009204801202f1d8000e12752c00760800fd904ea208096080030500d50c808420676c0002080008301b77880180809b450066c880484ef09802bc01f590007224cd7400fe04e0500004080005908002a50458b9022e08000610a6194800c08007c90027cc84b6,
  0x800ab5032460806624635400300802ae309d56c8044080928700f55481f001ed14026092e174001015786c001a1881c8001e029c9c00100cc9fc045e14c560000608046c9000a94800608008ad0c31188004080042d006f0080324625cc005a080268100068880040b46600018110f10002a0805e27003474809e080009d727460806a08018fd01707c80380b0b0400b23293b800060807f6d0028ec80240800aed2026a4803202c2c0000a08004251e79d4803808000c5038c5c8096080071f0d8d1080040800d550015a8804408002d7080041900c68100ac424cc8040e0800e3509021c83ea4c48f8006805024800220aa85df00000c80c8039d34004608066eb001ae8804266c83400540802fab0387e48014080582b015b8c80100800e1706f72c80380826aeb0001648018085fdc0028381d5c0002080033b005320801c060d68002008009f70ab7e8800c,
  0x80011b041068808a08198e50003d48022080075100a20080540800e9b0648d8804a020d34004c22955400d24b30d800e003d1c800940f852001ee080eb8500016c811e8846b80384056b80004a08005ab06d84c803036ad9c0016c141600092080a0df0098e48012441e08008e5fff64003608014b1002970803c08008bd013518803828a2a800300810799001f28807c0630f0000808041f9008fc080220324cc00bc0806d7300304480dc08016f900282c8132080881900637880d802ba8800564a3ddc000c08002a103e97480480803fbf0005e4800401e7a4004a0800f25008cf8851c21a7f00156081a05f0003c4800a0801307174810801a08016eb000b24808e044e80001e08229f30003fc80480a3ed4100000c80064b60d80006081245b000c548038055064003608001fd014e4080c408008bf00ef8880140800a6f01171080a80cd5400070,
  0x22b6f00006b924c4000e0390e8001c080115f0cec70810e0846d8d00012c80781363d40084080026500615c808c100006d0800071049ae503cc19d1ac008a0800509003b48806c055b4001f80806aa300a930819e08151190018ac80280484d4005c080cb090001cc8022133c08007e080038f004254804e0855b47000030807e080033702d39c8038082ec4001608002d70088f8800c07c800000e3ca7740018080b04001c206cdc00aa080018d066328800a0db024021c08009f520b05c80300800e8f002a0c80ea08081050003a88020a10078004006067800380250e803a608b2c1500005480f2021ae80018080006b08000c70dc91900100800359006978803608000530b68a480c81729dc00a80800d0303caac80421ad09800900800329059b88811a1a4cdc00943fdb84000c08492cb0000e48008080089f001c7c801c0803d2d00e2a4806c1aacb4000e,
  0x8023d50035bc809008015c5000eb48004080059319a634807e08027d100067880cc08002bd00f6c08020083d007000680805401f028000c023b40000a05be3c000e080f36700043081b408000c70800551011d7903d808001c107afb8806e0802e970150bc812a0801c2d1c4808808408003a1091a40802c0819fab000f88801008068570008b880360805ebb011694802c0807087001294800a080010f00dbf0803e08000c508001cd107d65005408002e7023c3c801e04a89000400806803000e7080480800a970d8a808044085ec1500003880060800c9d084f34800c09328ff000014802a0800c890245808064134298004e56bddc001423f08c032a080389902ba2080b4ae0da8002808003d7030318802048419801320560bc028208003df15e8c081e008006fb03d180804e6e3824003609f698001008053b9000318801e05e26c000e08001b715f500803a0802b970008ac8048088881d0001148042080eadf001ae8800c01e9600048,
  0x8001d30210fc8054080109302bdc4801e07b348001e081d0f900078c80263b65d0004208040db008d64807e08001016256f08166081acfb0014048458082d7ab00023c800408003a92680ec80420810e770000d880140801069006080807e0800f2506b1ac801c4376ac002a08004192cc65880621327f400100800329014a6c80fe0800b51002cc88052080607300989480b618023801a4081047b0040c0819608032d1029e5c804a23600000480817d2b000a708028c285600014080083f001b3880220802669005e8c800e17c008002408009f7005dd0804c08448af0001c8801e080035997565481200d115400d808155dd001bb481760ceaa001840800065094ea881d061763800060633bc0016080052f04d04080740803401000718802a08004eb03992c801e05b798005e49b23401b602cfa00174080249b01f30880140a3870009c080035f1c6bc8804e86c63c001808026050017ec8048,
  0x8041350422a8873008018b90009488006082d7bb0001ec80388494cc0036b69140000a179d54003c08012970150fc80200800cc701cf8480180849801000134800408092b900027c80326d7a9800360800503185e548084080e71f00020c81e01431ac00780815c8b0000c4802e1a2bd8001e024fcc000c0808eab010e2480260807075000578808e08008db192b4c8024080090704ff44805420931c004208046f90028988020080228500075880640801acf0385e080320803d7b000d0c804e048220006408d2ca1000018809005941800fc080020900a5c081700203e0048448f6a8003608019fd0020c4801208010254fe0488078080003b0ad4a880540801ad5000e70802c0801a93012ab8803c0811221000220805a06dbac0048082c6a70002bc80220800425085ed8802408001e700b13080c808013ed005c808028082c8c70000f080500c61100072080007f05a28c8004081dcc5000e04802c0e768c0058,
  0x9b510002401aeb8001c08116b9001b90801a55435c00780800095023a4c80160800a7f0041a080027f12f400460806e9f010050812801c18002e8080f4ed0053508030334910001e02d7e40004080007f0865148038081d587001004800a0523c80048080018500cbb8801252bffc009017fd0c001e0836b390007988012080008b0800595046ac500204a9dd400ee3bdfd8001ab71dfc007874b07c036608001c900fd88800408001b104a9408008d47790004608019ab0015cc803c285b7c0048215f94001a08053fb008738803604d71c002e0737a0009c0800a39312c7880600800745737c8880544fe90000246eae88014052c858000a081448500030c8018081873700032481280803ba700080c8052192900002619a26c007cc1440c001221b3b8002a3ed5ac0014058fc4004e022580003c,
  0x567f8004e030e6c02800800761035034800e08028510c34a0802e0800b5d11f2ec80a20804c6701c680801a04d1640018079624004e6d2b8000dc080538f00142880da077fe403420800883001cf082b20801fbb0b7cec801c4a595c0018080044f0054cc801e0800f0d0081488014080028d068de08058a698f0001e0805e7502346c800c3db2dc005a0800eb70024488078154ab8000e38c21c00040801e0b022104803c080ff2f00548480265375500030080004f08000ef1518b1022208001192006bc81c63ac860005c0800167b688e88022a0afac001e08005770238f8800e2c983c0006080010f0a3940801c02d6d8002408051df0039c0805402461800060805a4d00eb5c80420800083080016103a8a900188dd788000c1f6440004a0808447002e0c809608066b5000b80809a08018d70010d480903070d4001a17e8e8017e080051102fdb48300431eec00e6,
  0x80067f05346c80c205cb1800940227d0001e0800a390919d48056056f7800180800b5d0413c880580be84801ce05352c0044080004f210584801c453f3c00201fd7a4008208001bb0fb0b8800e08080d7001034808a1bd928000a08005db00bab4800c022f5c00147397240018081eba7000d04804208001150105b08042080204d004bdc804e087d935000070827c0848d6700009882f20a2842100000c800e0800b03001738801008006f7138048803c0f9f00016e081589f0027cc81fa080062f003f70800c056e18007e08189b300052c8016080177b044070809043ab500062080139301858c800a08002dd749f88803c08010bb004f80801208133f70001a480300801d1b0feae4803e0801aa70ec680805405ac88001208047bf008fb48058080169f0c150c80b4080058100aadc803e081460f0001a080340bc5f8006e0815b77000af4804e093ec0008e1d1774000e7ac0180018,
  0x14da98004a091ab5900002c8042080001712cc80c1d802a45001a001a23000780805fcf00062080821eba9c005c0804945004de4801e3edc58002a0800529004a4480300801c73080264801808021af037b648012343e20000a097aac004e2a4d100050080247900541080460802ea30876548120029a6c0002080292300a780808e025c8c0186821088023c58e0a0007e053e940022085eab30000608008080098530e0f0802a0225d4001008000ad8d1b0c804a0b4818008208acdb100008480aa38f6f0010e05c2dc003620000078c1db88028374dd8006608019a305c454801e08020b116143080540805a5b0095e881640801a3f0096a080e4080424303e858800a080082714dccc80500808b2100034c80460808d79008cb880688885c800ee239b8c0426285de00050163e4000c40756a8004a90bf6c003a0802d49098670805a,
  0x83deb8002c0ca270005e08000ef0194ac80a801af04002608030230005a88034c39c90005405d4380162080089b0035c480500cacf400e236516001f43f4868001c0802c0901ce0080200801733036a40806c022778005a0800337009d848028080277f03386480922752c0031817b6f0001cc351d80096cbf8d40066080009d6c7320803e0831a7b0006ec804e1935e8001c080015b1409d0806808016f91618c080fc09fac1d00000881540800137047b20800684518400541c0a040042080002f595e48805426acc0001a087ba400480800e5d00248c806a6f3078008c08018fd02f3308034080079db43e58803e080280300895c8024111cf40060085c9c50001b4801e02d9c80046080043f08006070060e502600291a4005808001b101b51c800c0800b890060248096037ae8000620210400540800cb5367584804247aff001ec,
  0x801efd022cd4804acdedb8000c071de000400800ed15e1d608014a44a18007c129f00005612b69c00280438840012080f653002d60804441b2e800180806e9300b30880f00800dfd2d8348841e1de56c001a080088300bde8801008051070066a880320831f7b000104800408000c10170dc804e02f0700038043f400022080036d2af6cc801208023350370c8803208001df08d89c80dc09755400bc0800305006df48066a127c8001608001eb362844803c080078d24366c822e316398004e08000890800175131c6500aa0d715800100800e9523fd1880564c9dfc004e08073bd0015a080f4080150b004668814005ced8009626641402aa0800de525bb2880120812db70015e4803e08062ff0031788010080161907a8c880800809f890027b8802401ea70001e4daf7400f0588c8c02d61ae20800b808000530675d8804e08000df2229248012982c680018,
  0x86b771000038808e97046400663fe97000140198f800824e5b8c01e659acd802b4249f50004606552c018e08141800060803f0d0093f48136080cf07001a10807e08000ef0534e480a401bd0c005e0800095080031d05691100780801549001b6080240a4418001408056ad0061708018080002b08001eb4ef801004201b04c00428de57800a80802a5501d78880be0802f41003a14802a02adc80044971db0000c5d4c88001e08251dd000b2c8016080018d080027700e911014c2838f800945ca9f0023a0801b550019bc838a08d3453000018805c6a4410001e080092f004ed48012159970001e07bc5c000c33b8dc0078080052901aa2c803a0563e8002c06032000280802cff0a6f5080123b937c002008004d5b42d5c801c2c01b4004a022a2000120800aab001a5c831c0b86ec000278ed80006618931c0034,
  0x475d40038080152b018434804008007272c0304836c080222507d58c80300804a8f000e6480320943e51000010807208140770024ec80160870600072080048b0155dc80ec082d3010000c4801c080094927ea24802a08024fb00217880260303d40136080079d00b820827e080076101b79c80040801459007f8c80260800e95096830807638ee24006e08008270068d88004080006baa9ac08080080047f7b49c08012083621100058c801c3d4e4400320800a49055180801002c520013403eba800160800c5b001884801408001670c292c80ea077f9004741ceb680022080904100018c80060802c8704606880360800a750095f4808a172488012c07ecc0024c0809cbf003ca8803804ee3800788fe1a80100080efe90019c8800e0946857000034800ad94bc8000e0800089080012527133d000c0887089000064800a087308b0000f08050080cdd3001310801e0819f25000104801e0800a8547aa188040080284903214880e0,
  0x18f1a0000408001d30e68f8804a102c940004371094000c0dd13c003208000bf0a4300810808003fd27cc50821c0823bc1000e48827c0f46c0001008098f9006ae0800c080af0900bd78801e45a80c00501c45cc001608007d32d3a80801e0972b0100000c801a080377f000eb0802a023f54001c565554006678c1f8001a032aa400360803fcd00053880b2080003d08000490b63dd00440827ed700028c802806357c000c0356c40014092bce9000014829216c7e802fa080016718b85c802a02dab00074028f1800280800283010f08804808006d9008ef882948082c0003e080094d06a3ac800601f178000c080009dd27ee08018080335b002a108004069498009c080142f02ac9080c81c1120000a0803979018084806e08001cd00d7b080ae0800815b9cfb4803605a2980046083d4b70003b4800201df08004207e554015c0805a01001f9c8010,
  0x8000d32471b880145387f0000c7312d8005427dd900010080109d17e77080120800aed2d8b5c802001a714000408009550080f4810e0801b2500ae18800c080127d000ff0800c080152b1306088012023424003e71eb580024080a98b0056b0807e06338c00b40e44dc00281274040042481ae8007a0cd7b11000004804208059bd000ce08060b589e0003a0202bc00389aaf84001040d2a4006ead05000046bc6514005408766ed00009c80480807603001eb4801e080031d14370080c0081045300108080780b715001e20805ffb027064819608003dfcba66081580831a9b000130801022f65000800800223024650803c0eb138000c0c4f400058674c700020080013708ed50800a719f94004408002ef0074748010080052f0176dc809203683000760800089080025902a505045c055ddc001819a54400201ed96c001e,
  0x80f79f002f208040080144d0094e0805c08021b50583b8804e2257dc0060080043f010994802405044c003a02415001a00803f3d036df081de01c0a40006285c18003e06208400360800869096e2080464302b40038080006b13c32480460430f800141c0ed0002208005c9004af4807eb1657002de21c96403002ff9ec00a208030a30013f08010080028d30aa70801e0804a030004ec801e080049397e528803c08076b70010e08030080084180b200800608098dd00ca1480084c1b94001202b840001e790f54000a0803ec3002df0808c0803fbf000c08814e08194e9000144801a096605d0000288022485bbc0026080221b0c42b8801c08000d308003fd06e64100440758a8002408004e108007090036d100240800ae568aad8800408024f5003960802408004ff02e7e8801208afb400980800b030015f487440cb1c400a8086ec7d0001e4804008006070045fc804e806010000c,
  0x22fefc00a80800eb71503e481b20802cef043f0080e42a06e8047e0806e89004ac480b6080010d082390806a0804177020c34800c0806557002634802c08011d148520c8010cb8f2c000e0d54100096080ae05003844804c43e75c000c0548dc005a0825b050000c0801a0cf3f4007e40bd1000365d503c00160334c8004e05fe44000208000bf03ba8880907bb7280004dabb30007209d0c8300000c8066080052908a180801a061864009a080079d65c3e880e008051d3000ef880ae163e7c028641fa30008c08004cf0607d880600801837089e48802408001e72934708016081fd4b0000e4801e390e280066080063d19fc7480060802ff50310b0800e684d3c0022081ce59000ed0809c08001c90c79c880cc0818d45000de08420039d20002c223e5800160800175037adc805a0dfdb8006208014590520348016080007f3b47c8800e089fa6900001c801e,
  0x8000c508006a301f591028e0811c1d0003b480ce080011b00d4f880d0129f18004a3fa2a400ca03d350000808083b900b9808042080fbe300361c80c40803e11000414801452b8e4001ca8495c007a080bdbb002b60802885bd5000ce01a5f400fa080006703a5c0803e0800e8f00196c802e05b6c80020aaad48001c12dc50002c0800eb1002fc8804c080074b92b500807404ae7803520908c4009c080016f08002a101d04d00f202e1480028398b08001e08002ab009294800cd16de4000e08d268002e080033d013f8c808a08dd681000018804e7d4114009823a27400ee03b88000c0081702d00090080b663de8c00040216fc000e080183501273080108904f0000e12625c003c2c9eac0060d010a400040ad4cc0008080be270002e4801e2c1cf80030080a98500678880180838eb70001788078084dfc3000128803a,
  0x2d1d4c003e08001335f1328808a0800aa903ec9c803403a3d400060806e45000390800e045a0c0028080490d002d9c801e081780d0006d8800810000b335f5e8803a080163902bf8c806008008dd03da4c8012080115f093540807e0814bff000f6c800601edc8003cb685c00078b6b3b0001e0e5b240044080015d1c83648064080238f00456c80b6080392f001738837e0817d0d00299c80649943a4030e35c398010c0acfe0004207c9ec000e08675f5000040802802f010000c0b0478002c081881b002680801c0800e213fac98800c0befb0000e0b409400f60b15fdf000008802ed87f5c00cc08edc4001e080036d6249d880740700d000221cacac00620a3b7350000088010103db8001867de98003e0338840024080043f69008c800a1298a0002a8cb4c4002601fcc0009487ba78007e248a840006,
  0x14c67000d202709c008c080457700328c82140808ba90009b4801468e9fc05e64352280008622078005e0fa02c00620801a510abb48800a0806e8100a5fc806cb6d29400de0760e0001408051df000b7880840802755009fd08024080d811000a78800a080063d0373d4800882d0540018080030504744c8012080187f0be2d0800a081d85700012c8008b53f540028080007102391c80d469e0ec00460805e2d0091c8802c085783b0002b0803001b2500028080a3310002408066080071300bb5c80380392ec00540804a87000914801001f5cc00322285f8005808007f7126348802a0800047080037304950d006e08722830001b8839c08180490002c0836c903d78015c3c84700048080327b0024e08016085f7bf0000fc800c08006490af85480120aaef8001206ab6c000e08003fbc03e18806c080653f0025608034744f4800240852cb10000f0803008065f300051080de,
  0x2de7000445cd1a80052a1975401d60800c110031288018080368b027de880600851fe30001e88006026944003a08017e10016c880d20800e2f001254813a0902c5b000010805a7d28940076080081508c5508018082065d0006c0804e256134004423b3c40078272b1c00ca080035955ca88821e080d5f50056bc8312087975d000028800c080667d00e620801c080d943005898809e08011f5002eac800c0801931001f54804608013ed239628805403342001320800647003ffc8048080561701b2f4801e7da93000065b02540050578d64000608001d3019e68802202b38c0002088adff000050802208058c10005f4804e0800de707ee10801208005570100a4802a0be0f8005a08002810227c4804809cfa5100000c808a080009708006fb01d40100a813e93000089a28e0007008000250918c0800e76fde4003c080003b04c21c803a0800dab002928806208004cf01f1bc80586bf19c002a,
  0x8000c105af5480143c700c00040800d550034d4802a0800c5b003e5880500823f3f0000c8802208001cf0148a4806c080122b03dfd4801225dd48001e0800107021624803e082c9f5000400804c08004fd5161c88018080021d94069880300803dbb0019c8803008000950238688024a3b990004202da14041cba918401b40804a390261b4800c080132d0026ac8018dbd4ac00060801a930aa4d880140f8ed0003a01e78c0006149430008008255410000b081241ac208012ca781d001041199d80036080387100bb348042080332f0199188108087887d0001288078194bd8000a0800805007a64806e4e5ac8002802f1180002080100315f37480f41d30dc0014019a9c0010080d0e700495c8008080112d1710ac80280805c87004824807a16c150008a1dbeac00d6080321d0116d0801a03f7c40052080007f0305e8811a0800b3f005b8c827208003291d4a008088,
  0xd373240256a69b7802420985e40012025d20002201b5dc003208009c70033288064080033b154d10800636cf6c030e3d3b280040080010f01b0d8802c0803c4300dc7080160803ae503582c806c103ecc000c080008b08000971d379d000e0801d3917ace8800409531000420b100c0042aacb9800081b5b880096080034749369c805208001cd01bdc880b6854f8c006a428c2800200667d8004e2438cc012408074e10003fc803208006d35d59808016081fb7d000084805c441c94002817978400324edd4802b8085238500011882ac0b61a0029a080519700f53c800c03e89c003a105360002a0800a49010c44800640e900006e08001af0612048010080ac45005c0480244cb06c00cc08013bb31740c801e1429f8007e081f4ad0006cc802a7ab12800440979f0015c0d547800ba080169f06d7248064,
  0x820fd4001e080065300505880080a78a8001c1c548000200afc40010c0f35e800c022a0e800d20802e19011754806e08244250007d8803408061f1000840800808334850005b08012046564002206d27800080293080016084611b0000cc801a080059f0f57f8803408006d90284d0800c11ae58002c083898d00010080225cc28c0164245b8402c208018670016b083d80801da5015fc080500abce0003408001eb04b348805c080035953f900800c52a43800120803e2900545c804e080819d000de880341dd0c000200804fcf00c680812a080015d08003ad036f0d010a080067900360880225b5bdc000c0e54f4004e3a39e000060806139011f0480023f2ff0009686a57400480800427163ccc803a080038f05b860803e6e258c00d008003cb08006fd0043bd00aa277db00016080035b079d9480264bf848009a08001b70bc2ec80500bd9d4b0000048078,
  0x8003d705aa4c80060800ac100234881360801af30032c4805602000000120800ce31d7a3c803a07c03800320a10a4005e01b4c8006e080095f01c9848022024dc80182080cd51001b0482ac61d24c0466d3ec0001080839c9b00021080020806b3900303480280387840002080035500b1b880c6080253d080a34803403d254003c0800373026d9c80068035200002080006d098bfc800408077b900053480b04c53740012607850000c08002e703e6988070185478001208021f5000b04806c0801f4b000c24800e0821b0f000380801e080970f000ebc800a08015050ea270800c0805917005a1880060801feb01f4dc807a43abd8003c08004c15fa7a080940801147007a5880b672cefc009c1174540022021210006e0800af3008d1c81ce080509f003968819e0801b9d000b3c83e408108b30037cc80b85cd3cc00d408001a508001cf05701d003a080035b05aa68802a06336c0018,
  0x800fad01932081d60979c7d0000148022083b7bf0002108006089208f0000b4801e08114a7004998802c0e03f0001ca410a800142d0d3000060c52e400661b4658003c2f85a0001c08009c7124758803824d6a80018083b9990001a880640800c0b005040806e0808ab30037c48016080008b0bdc18836608043f100111c8090b301240272024c9800720f64e40102080d96f00778081860d34d4000608001f700a498801008009850845e88056080020900d28c80120801b6505fd28800c080009d08fde080340802a55000678803001f248000c01e480000c5633b80012084386b0003cc804471c03c0040080013301a55c80a4080c03b000c14807e06a1c80088080b4130034088044080017508001b700f5e10066471c4c034608002cf0fd7e8823a0801d09000b9481da0800df3030960805004b2c000765c4b1c001e0815e35002aa8801813b67800560800b115220ec800c,
  0x801fbb0374dc803c1c269c001a080095f001ae081020862c3b0000ac800c0804d9b01435c80943a3b54002a815bc8001201c7c4001a059f50007e08059e90062d4803a9cf7800366330b04033e023a9800c008000c70800241023b19000a1f6fbc004a0802b9700199080120801733007304809415804c000e0bff78001e080ce0b0010ac80580801675002cdc815008009072443bc80380430fc001c08886c006c080002f08000c507146d002a73477800320e210c00640815f23002304805a041448004208008150eaa1480200801b4f04bcbc801811b384006c0e4adc00780844c89000074803a080005308005a70373990062080020900b59c8006080119b01005880543dfc40002e08007cd0b56748086098078015a4586f4011416434c02ee080010f04e2a0813a084bd1900003481140802519009e5c80220803d330006c080ae0800b9900333c805640adb8004c,
  0x1b8ba4000e054ef8004e187d1400b208000650800071025b49019e08169b10006e481d423444400ce08020e7003f588040081cf5d00112884761b3674004c080127300245480320812f83002260806c08004451baca88042080e5750008b4801e0e4e38007e08158690000dc801e036470001808007453282e0800408001cd1418588066080059900380480260800337696c8080f0933ca0002e11e86c008c0c3e3c006a0802c170c721880c008002e3004e78808c9389c0002e930e1c016e197478006008000c50530e8852a0b1164004c3d17fc003c038b74000c08000e91f101c806646e78000080850f17000050808a081c9c900188c807862ecf400060802d610044e0801032fdc0000c081aed30004c8802607f6fc0046080078d0f7ad0808608010790114d4805e0b19480002058b4c0004080015dd4d594802c080006721c4cc800a08003fd1649708042,
  0x800f673c6350806472e328001408006fd2a4240804e0802b270052948256081a915001398811c080283103bd4081d235b4f4000e0800823027400807604d5bc009667a688003209615400120800071080032b0c4e2100240800be921e068812a6e961c004204c140006669ff3c002c081ef6b0006ec80ae13a2c0011409e3cb500000880180800f17003d588124080269f000d20807a387334000a08008c30023b8800c026a0000ea080042d0073d480740808c3b000314846ec21fe80048021c28001c0f92a0005c238f48000a0801271001af480cc08d8dc00260800e7d202db0804c0801525171b88803c08007ed012d20801e354f84000c0820cdb000e4c80a202170800260803ae100060480580801e4900540c804808002696cfe9480200288140064080074501ade4817408014cb26e704806208122ad001138802402cbc000040801d7504d568803e096f4c004c,
  0xa382c001e408004a30164e8824e0800a85638bf4800408002dd03fc84805409e55b700000c81042182f400a00800ef90051fc8006080139d001698805008113e30001d880068f46140010913854006c9ab57c003609d608003001a65800140409c000125b36f400de08064c1000460807c0800e35485da8801427e54000180816543000d90804c5699e8013a0801e25002ec480ca0802b3f010ef082d2080009d046ffc82c2072d98005c08075d9000cd0809008001c1078d10801c0811ae5000138809803aaa8000408000292f8800800c08006ad089418804804807800440914b0000c080014b0116088042080e7f10002cc804c900ad400f605073000621f9b14015408021e90016a48038080007f02f144804208095890007d0804009241e70000308024080c42d0027d8805a28503c002c0834ed30001e4811e080064d002940806e0806037000b2c808e62ff88008c,
  0x8018490eb1b0824c0802c93000e18801e09304bd000034806a08725ef0000488024340ec000080800815001ff080280800e7501a8e0801e08054f70213e48006082f9350002b8807408003970233b0805a03bb1c001e0de4c0003a0800ddb01056c8032055298000a220b24002a08003fd038580804e064df4005c0803f91018c64802e0199b0000c08002a1015348809e08026c901bb5c836a08120f5000198814608003b903526480c00865a6700014c80dc9ae3fc0012080017f02cc408026080116f11a50c80040800269008724802a09790800540801acf008670809008009c7190650824e0806157001bdc800c08000c508003d7015dad007c0800c73003dec80143d5d3c004805ac94000a0800617003c788018086ceed0001c88044080123701f760802a032f54002208038e3054438806e080076d095eb4801019bb64000e1b85d0000c0808a850128688034080871d002f70809e9e4e2c0130089e47d000084810a,
  0x808f1d002ed480205714e400fa47f4f0003c0800d6926dd38833808011ab021b6880040800209086ee08018080160903b91080200800bcf00d67080061bfbfc000c0803e2300ce8c80580801307105c848080080b0530052c48262080d4dd000318808c6c0940002e0804919026bd48036080027700f4088098019ca80070080021dd60cc882180f82180022087994900009c80447529fc000a0800095427bd8803e05aa24006608009a30f575084320800b8d03a3dc8022090e1e7000018801a0800de5002cb4802403b6fc000a0801b05004398800e081a50f0005cc805e08001eb01f20080d8080374904ac10800c84a5a8007a54844c00161dcd18001a033914003a1bcf9000b408043250012d880560199840010aaf94c0078084fb430001a4803c08211a50005dc82d20803bb9000a70804c171558001e2196e40098b1d29400a008115d9000924810208028d500991881dc,
  0x80004703423c80620fcc1000460801997018a748062db7f000064080013d656dd880500a79e1b0000088004019ad0003808030e5009220800608003ad0328c4800a08028db02d300801a08000b306025c80701dfa840012098e6801daa4799c051208043f9000f1080a04994d00014140d58003408012710985208026081ab0900055480600802dc5000754814208002b316d73080d492ae08003a43470c00aa08021410006e08016082c31b00039c801e137aa80008080757700039880160802e9700d0448026080049d0266b08004bbe2b800500800a31001ca8803a18bcc400083d813c003c080017501ff54807008003d1871bfc80b608000fb05bfc08006a4a8bc001c0822ae900033c803e08016e1048080802a0800ffd08d524826a0804a0f00ca58824c080944b0001c080b86bc19000324b308c00940805c330009248078080036d64e4d4800c08008591da03c8096080068507e7b08006,
  0x8004e10241d080960f11e4000a080094f001b30800208a08f500004480160800a8502a8408074020af800040800eb126f2b08026080148d005254801e4819180034080042507f7a080e00800d875322a081360ca7ac02ae21e09800e208063c1000f3c82be0870b9500013880e60800ae500175480c411ed040092080033791f060801e085a8710000a480ba080091d00343080169544d40056228bf8002a925a2c0030345bec0040093ac3900000c800808020110120348046082387b0009d8800c0aa7f000300800371057f3080a404c9a8003a0801bd900287480ec080475d000c5c802e08001bb08004a90086a1001a469e5c003abf6ef80518080531500051880c40800959068d0080c0125e800048080554f010230808002765000660801ca300cdc48084095404001c0800e35010a94809c0b829c005a08cd47500001880200b4f280022aa304c001ab110c00016,
  0x28c94002a0800097080051501c301000601e7ac00420800c8325b2b080b218831c0146212980000479f63800203e20a8002821445800620807e91000a5482d6081a25b000148807208007576378dc81962eefd8002a87d14c000c08009eb0148a480964e51900012080024b0067d48032089f32f000028802a080068500787c8172080034700e610815e0ef8b40016195f48008a09390c002608296d10002f8801e08007c300fc1c802809a9d4007208029e9086a788018086dea1000048802068bf7800220801a6b0eda8c802608017230013a880480801c2b021568804c131af0006204f1a4002e0479d000b40866d0300004880560802c09029dec802a6ad848003003761801240800233006c008006905604001e663108005404725000300800679085e30826a080303700875480f27d70f8004e4922fc0060267c4c00f6,
  0x64aac00360800ce5074640834207c08c00f0080480b006954808408179f5000714801a080028d1e2da080840802eb100960880120e4e6c000cba98140024320ef4000c0830341000064801e042f40005434161801ea08121db000da4802608017b3002ab8800c0800b1bad1520803a46707c00c0083566300008480320e1a48004e05168c008aa52c38007608012413e7dec81b20e219800c402c700000c5c2d580176083fac70000a480280802a6503b1e4802c0802fd105b74480ae0806601014d88804c080f8dd000a2080180abb7000bc08164650003e880a0083c22d000078844a08001df08ed1c80740801a1100d4848018b221b4001805a9bc000608593390000d08010025290003c08000f1018be88038089458b000028802804d7d801f808133390025c8808c254a7000b80597c00038165470003a08054df0029c480420965e80002,
  0x56b440008918074000c9e440400640db36c010201b5a000240801a350e4eb880389ad19800182812b8010242067401200f2fbc021608026cb002ba8807c080130d012210800601d16c004a8654900024154f4800764514ac0030989bbc004e02f70001040a22947000008823266d44c0134080041b02b5ec80660833fad0006e0806c0801da700b858804c0333900036444dbc00061a1438004a08015652e92c480fc080010f025d3c80461aa360000c2a9078002608033eb0083cc8070031d0400921aaa580022080057704a0048110080014b02cce4803a080fa7b0011a082282f40f0004a0801d63000dcc8054081bbef0015bc80480802c7705f5fc805e080410b002bf8807e47ad14000e080109d02da30801831df000010243660003809ddd4300001080220800f430d5474821e080006103bbf08022,
  0x8005d100ef8880143ff250005a8d7a0c00de45bfe002e003612002b408016f700147880be08642e300021c800208000c50139d880240807e43000d90801e14881c002e06d9c800240802a01007cb080aa26f8f4001c01b27c0078080269f00203480c8080092f00ea64802e08e4e8006238c30c01ec080076103bc14800a06d90800420801af3039c24801e0801591270df88044c6aa500028080052708005cf005ca10054031f98003008004b10376688018043de8001e0458ac000e08aa90002a0801b23004c0481062b4c70003e0800dcd216b84866601f2280016080033b01e27c8006080045d024db080540240480018080db67000fd880600825a2d000198801e08008230047ac80060803c850031b08008086ac8b0001008060082c1350002c080120772840088080006b02472c80204e38ec000a08000d328a6b880200199b8001004900800a2,
  0x100002fda082c80cc0f17940006022560002c241cb8002807d4a8000608089d1001374803c0800bfb004f7480260505d8000a0ba1a401a60246f801c68c93f4002608001c908002e30312b1001e08012cd000c74803a080002f08001c10ccd810200080023981ec80801c0828fcf000348802a08075d900024c804206bc7001f40802bf9000aa880040af6800170080152b0a10e0800c0355b8000c0805171001d9080720800841011dec802e041a30004a1ee824002e080f0a3000e4080aa08010a3006f1c803a0800551067a588354084d80d000270801408504d70001d880788e8568007209ac57b00001c8022080065500921080b43baa9801140800047095a00810a080481d0065d48004051024002a08038ff0004b080080d9880002ea1ee3c000e0836780046087ccbb00006c81f841313c0002080254f008e888054448960001e095ee4000a08008bd051e10800c,
  0xb9af4002808005d5006e4c800c0801c33008124800e080bfd50056f0810c8e153800a80800581005d4881340b4ee000460803dcf009084803608092b900b3588062082c56900058c826211ec2002480800a6f46ed90800a0a9dfc700000c80140dc13c0036080009701e1788090470a08006a088ed270000e4803888fbac00048608a400f01893e4008c081d591000434804806393402020800cfb01c4708018080015d080025f00c1810056089dc4002e08002d70daa48802c08003e52b4060802e03eae40008080021d1a60d4802202493000e4080314305e8a88084039f60002603253c00542319a404020801c8b176df8808a901754027c08368c5000484801c9823a4003c6ecc1c008a080055700acf8804e0969b4f00000c804a559b38003a126f9c003e71e8f800c61a54b400b23e2698007e08002cf08003b300528d000808028bb005314801c,
  0x763158003c080008905ebf0800e06710c0592080006102bc50804a0cfa9c001e08015110012a080f64aac2c00a20cc230003472a5a8002c0800119012650801008132d9001c5080180800b030bf520800208015431e5104801608000831cfef080ba0ca26c000c080006d109104801e087d84f000168800c08003010153f0801e084dec100009c8002080269f0024d080ee455d840006080d343000288800e0912f0f0000348120cb233400c6837a4001b0b9e06004920800e0908cc6c80040803e0f05a18c806c07f614001e048060000608000ef01473c80143a71ec0004080061700282c80500803ca7003434808a0374b0001608388270000cc80a8081170d0042cc808c3e9b94005208ab9a7000018800c0804289030ba0801208024f70036b4801a249158005e24b694017a08007450dda18804e080003d080018d1ff56d00140801afb015fec8052080014b08001cf00b4f10078080003b08000652616010026,
  0xa211801ba0803703046e0c801a0800e3b02512080c60800d8d0aa05c820e60f528006836fae80048b4be780040121b180006080008903bde480121338180066080043f00ede4800e4528c000b408003050f1a0880240805c09014c30800425bd980014080a31f001f60802e08017bf28e90c808c080800300dc3c801641e44000e40b56f800d4080694f011e30843008016f7000bd081f80805dd7001f80801e02106c001a0802719001730800608000d30800161027b3d0070081bd31000aec8032142fc0006417a6780050091738000608d401d00003480160805afd005fa080203481a000288c7150000287c614001e08011810052f0803602a19c00c4133aac0044bda77400f008b31c700002c803c09e24c000607b470003c7643f800460808a85000bc48018082c3fb00018c803088d13c0002a02de8003c080006d080025911aa61001c,
  0x1b820000a02004c00a408010af0035e4822c08385cd00041480260887e0006006d82000040800089080033d0a0009001a42dabc001e1aad280034298ec000120807489000594805403fa2c00aa080130d19f42081500801e130ad000805208173ff000ec4800c080016f151f148062080010f1a108080940803541005c2880c80800397018578816208000dfa6948c81180696e400982080cc002e225fd8014a521bec001e08044170084a880864ee4c4047802dd740054056064000c08019ab1e7734802c0801b5900aa448042080185500152080220d5324007e6ad3a00014080040f043ce88018086ea5900017880180400b8002a71638c001008000610fe39480020802c6901ec208024085fd650001888022081fb0100033c80c8100006b6f1d24801608000970337f88044080025708003770150d104240802ccb000d38802a0ba80400720801d1b009450805a01a8a4004a,
  0x2f3a8010208fcb230000148048080035b0052fc827c0e71c40042c80bd80028a46718004e1085ac0092081960f0018e881f6c2d3b40108080079d0b9004804ad15fb800400808909000378803008115b1000e88804e08002f90e3c1c801e032c7000180801c8b05f40080c801b5f00012b104f40084080136d0117948042080206903ff4081140801613000d18807c0800c4150df6080660801a690074f4809608000e301f60880680804bf1000b0880b212879c01ca3e31e0000412f16800080865cfb0000988012080059f16db0480a0080201b0429b481b8080c5a10002448076080060d0adc58828a061cb40046080bfb90005888024080c487000660800808335e10000d0800c02ff78004c0bf9a0001208015c100896480240c11f4008008162550026ec8256080683b001c9880020882d9500001c812c080067f02e39481a4080045d00848c805209f300001808016e500c6308038,
  0x8314350005a0803208023ef01cf3480820a4f88000c0701a00188080344503f950802e080035b01101c80180930c9700000c801a19861000120844c33000184806a105a08018e08000c10222ec811e05d900000e0800577024fc481660803ec9000bb880ea086dfbd000054801802748c01e208009851c1dd0812427880801161ddd64000c08032b300111480100b3f34001408a74c005a067838001004b2b8001a052e040174080718700037c801002cc1c001a189cf8003a0800f6b034ca482e208000bf03390080620800761068dd4807e02dac0001c06340800ec08005d1084430807c12ded802d80800e1d00561880820800053a91244800251bd80001608001a3032934800644ac78003e08055c9008e2480340800a1300185480500805a5b022474811808000e3027d2c81ee080f04700024880360800c5b09005c8024080099b0b39448022080003d17f4c08014,
  0x82a859000248800608000df08003fb049755000601f0a0004e0807057008834800608001e70800577007599007e08200dd0000ac814a041278002e0800025080003d2cb35d001e07d91000480800949002c408048175e9002c4080df090001f884d01c703800280800095087a988044058ab0005a28c73c007e0801a89008680803c50838800460806d7b0005ac80200802ea30a0f64806405e43400120801d3f015b10804208021c700faec803008003a903a9ec801a1241c80048088b997000028801c04cd700042080166f1a61cc807408096350081c4801c253a04000208078d300af28802a0801499001d448394021ec4027008000e3010d948062082263f0000c88112080f4750014048096080007f0dfb78818c0a26c0000e04361c00a8080236b00163480a8a551040072082e0ed00026080120cf11c000608003f5006a70803602c5cc0006037d3800049aa130002ab54ae4007e,
  0x8000b308000e503abc901c80802615048b68802408005ad01bdd080585ad2c0008a30cdd4001e51ddd00054080096b003a08801a57013400343f4ac4010e5f2e30038c08052a5015ce880ee08001070c34bc810e0806d99002280800c0803f0d00b568800e02dbbc0082085017d00004880ae0ad43c0002cfb6d8001c0809041007770806e1d3be4000409a21f500000c8012086ebc3000078806224c92c00180800b030592648012080013d218270800a08003df01a694803c08007db866514801408035bf01426c81380803c97005e9480520a555800ba080057789fbd4805c084ae7900022c803c0d96c4004203ae20043008006fb00a140823c5aa62800280800241023da88048031d2800060800b65025f44802c080055100335c801e0219e800ee27456c002008000d30a91ec800a0800ed10d3ae880e4080056500dbf0801e32c64c0032023bd0002a08156f50000c48012,
  0x3acf00030080144d0086f08018136600007008000b50800283044ee100240800d3d3ae0a8800c080187d004a40801a0c01c1d000004805e080af8b001410803c01ff08005c0845d190002e081ae080021d009fe482d8085ecdf00002c803c09ff04006608007e1017fb08010049e3000c2080444500c99480f4080a87d00372c801808007c3003864800c08001330df104805008be2c700004481fe08119e700022080241bd25800160803d1900144c807e09d1100078080017b080051500df81000e02ca5c004c080010f080061f00eb2d002a0ce29800729d43ac00600526d4000c080149f0287048044080623b000a64803c2e88bc009ace6ad80182582e2400940386c4002a08001b70800653008ef901f4080220f0047e0824c08045a300132880786dafa8001e08ffca9000044802ed7a600001ada929c001e7a6a7000fa0801b6b002c4c8030207c9c000c08000530c1b9c807a080008b02989080b4,
  0x81cde70000a080280801df9003930800e08126ad00014c804061ebac0090082e75d0000fc80380e08dc008e08001015691188020080580300143880240800cbb38b600803c08059f30015888018086b2c700003883000ee048032a0801529001aa4807208004eb0090a0808a08024cb002c54814a08121c10006e8801c0807957000b4080841041d80008080d8550019788016138324002a0bca78007208004cf1711ec8014080035b0193f48034cf7ca4006c08099290001bc803608094c30003908042140b140006080d7cb0008a0801a08187ed0004248004080281b000e1c8036319d28004808000d301b468809621771c005a050208002cafd21000540636e800964f688c0004080050302a66c80063b7c18003c0800065080006708817100ce080091d04114481ae0422b800080800137080052f018de900c4943b0004200801183003b408038080008b247b108090c108500040083a0c70000908110,
  0x806ee30045cc801208002b300b280802a080163915a7048014120e9c00400805f6300039c802adb411000309842d0003808086cf00022080540a1c5e3000008800c03ade000ee09725ef00000c806e102da807aa15eadc012c08e8d6300001480120815e210002d8808e02079c000c082bd17000054803008000c108000fb01a9dd003c08002650800647006f55000208012530040a880480812f050003b880303dc4480016081abc00aaa254580004080009d08000f103fff10042080694f00084c8024081f4210000b48020080269f03434c800a01f5f000060d809c00de0804553016c388036b86be4000608001f70e30d0805c080f9cd0028488016095f4c700000c8308526804004654add0034a0ae91c00fa65d40800320455cc00a00800709041394815c080207700b25c803c0800509448dc480e415c4a400180800bb705ad44801a0802f7d000ad880660800119080012505986d00040800095029d84801a,
  0x80dfb5005a3c806e08001750365b080ae0802da100626c800608001f730b1c8805a05f08c0138083476b00013c80e8080028301f5b483d85fa0840002080094d0029e080580ab7b0005a08033c107686c800c0df05c0030039a2c002480fa3c003c080391d03b43c801813eeac001e0801e07052998800ed78144001608009fd06a6b0802c512cd800900801e6d0293c8800c0800e1d4e35c080300801f5100202080a20806e33000c5c80060801837001130800a0803ba50039e4804a084400f00035880d2d1cf3c001c080c595008574801208012291f2138800802f8e8000a080050b032e14807a6e70d00012081ba09001f9c801e08030cb0030d0803608045f704c28c8198080cd1f00097480d008002f504f58485420805a11000c1082265e8144001a081c69d0009108046085139b000294801e0800a8b0039a88026080652f001664808254fc4800200d491800120809c650043b480840a3a0c0004,
  0x1151e801020633b4001e1db548004230a1dc009008069b300510c836607ec1803c6050f34007e0807ebb0001e0801e481e6c004408011390027d4800419af1c005a0cdc200014479b58008a080353b004b8c808a07d89000060801fbb000fec8004c96edc0056080006b0800101332db10006080bdef00187480d20802c930132e080482d2290005808029ab02e0e080a201f35c00f00817e370001bc80141b04e4002a020780016c0595080306082312500057c81a602405000282a900000c808015250339b08088c1386000d4986938001c115f800018080010d328e908006359a6c006208000df078080800408001f31b01f8800604d34c000c08000b506848480200c538e70000048006047488007e0a37a4001002862c004408088eb005af48082080064705d0608002080279d02957c801c0802f090038dc800c,
  0x3641dc000e0803037000d58801093f858004a03a1540084080e695000e9c805825f5fc001e0800dfd008580806e080044f0d373c80b82438c4001a0277000048080003d0afa5080165fc5ec004e21c258002a06e4b40032080038b007930802a080908500190c800a5b4c88001e0802965004d648092051ec8005208022f7002cdc802640643801360800bc30328d4819a080247f002918801c7b1320002a0800d21001fa4805409b519500000c823a08001913c5970830804196001428c360400e408490e70000b48020104a5c00660271b8006c0209f000060862bc700011c80963f5dc8003c09ef000028080006708000a710f89100020d0a5c006c082cd1d0005fc803c080035965c65c802808001c10106a48006080d4a5000300800e10661c000a0804ac5000cf0807a6d8f1c000c7bee84002806858c00382d75a40016,
  0x80138109b160830e0801c8d007d5c8046120918002408006bb0924f08086083d5d9000044806c0804fbb038ec48042081f159000478800603439c00120fe96801740800301012590805a01af5c004e144ca00034ad4318006c0211e0003e080065b00c13c801c0800c310722dc802a0c24d800064ee724005a18c5b8007842a248001808027370022c88060100ba800360203ac00e40800c7300449480d8080188f06b5d4807a082f62d0000a0816007a460007a03ac84003002151400f60800061031460831008003ad038700802a0805ddd000ccc805a033618003c8fda80000808002a1017ad08016080128f05ac84805a0803623000cf08014085ea2f0000588006019d0c00660802513078430802818f0c0000808043eb00109080be0800a5705f604823c0800e570611548286080178d00e730800e080099b12bad480880801525000b4c8018080009d17e7f48048,
  0x8003fd051ee880980800d3f39b9f88030080481d006a588046080189d00192c80424ee3580030239e0800b008066b5003cf880780803e090035d880cc960890011e08274d500018c808406273c00a20803e0f0079f8804e08025070177b4804a080041b149668801845dc58018c48c6700010c796b000080800dbd01394080220368f40006080aac900525080140231e800725c8d1401aa059350020a052634016608001bb00d23082a258255c000c080023b00f3a4800408004ff0c3d44803e1bb930001612dd04002a01a550004201cc140012207f480144080135d0028e0806c08034af007b48800c03861000020805f5d00244c8028736014004a44d95800e208002ef070c44802406651c004a0800167044eb8802ebef35c0014080066503d52c80962ea978004e08001df0139cc8070080015b08001a317b4ad02e49b8d2c00ca,
  0x39040006c080052703f3b8801c080524301497080185df6000020080044fd9a2c080120ff7c4008832d864008c080adcb008e8480b4080dfb700013c80a608002e342084080a408038c90015f880e891147800c0078288005c1375300198067f4000460838669000174802608008dd01f92880c004641801de3d6a1c006208005954feb0880180801051001988805808009fd01dbc88090080045d0165188014088efcd000040800608011c503ec74804ec2757800220829485000144802a01b60001f8085ad0021e2ab8cc00160ae82800960800b470e2104809e2cccc000520802f7509e52c807808070c70172d480080d721c006c08004c700c914804204bbc0015c8e81a800ca2fe68c015e0802c2f0884688018028e68000628c4fc009a2d4ae80014089816d000020800a0812b23000144801402981c001e0801f670045c88028,
  0x803901004a58803c0d0aa0001a1661d400600819e77001f7c8012592118001808009890ffef881201a0ab8026217bb3c026c022f9c00229585d800260bb4fc7000004810208006d9012188803c0a343001bc6a0a48003604931c001001b99c000608002391384e080480d99b00006080008b69f78c806e0806593000ec880a00fd248005408010790108c081225b4da40028080b40b00984c808408062fb00c96c80e008a6d5d00003480100811b6300162c80142a2abc00f4081f0f3000084802c5f4a6402b003cf3c01b80751ac000408741dd00009c805008004930cd574801e01ba8800c4080c0d3005be080d2080c6230001a480266ee27000460800f07043254800208018c115e960810c9461b800680e3e88029a0802bcd02d3bc807008004cd763554800c08007130aee04802a0806efb004fc880243b8170003c3ab678005c,
  0x80e90300022c82880801e250259cc82dc05c7bc00a04ed1ac0038080762d008e3c80162de2e0002c0832a890002c8800a03ec04001e080006708001993ef77900500800c0b0039c88114022c90009608000e90e7a7c803c0614a4004607a940003c0800125091488803c0a05f0000e0cf034001c080f9a9000444808c0801c270aec64801c08004632378dc801e604d7000123b6c040050128d0400d608000a30ef580802a0c8b44011c08004cd016204802212009000420800d13020a3c8006080006d08000d30b57a100248c5b1800486d0ae80056344114005e080835d00936080c61eef4c0084080080f00413480b004591c01d279e738024c080118d00e130808a27dfbc013e08063c1001e6080b008001c908e04080280e8fb0001a0f1414001e269300000c08357ad000148800c0530b000605441b00016081bd990002ac8006,
  0x91ab6300003c80080800ddb058ba480be08010e70058c8805c0803121007850801e0815ef9002594801e12b218002a51295400060800b3f00a14880721a86840016152448004e1e512400600809cfd00e994804a6d4c980064441b10004e0801505001cd48098080245f00347c801006e72400661f34e80242080050b08f55482582ee25c02f45d970401140803a2b00b1bc810e01db78000c0dc840009c6dee9800160802da1001eb4800c0803d0d00114c800601e5e800180310c800660a4bec0032081d5d5000128801c08004a30040e0801208000a70277a48014a6bbd4001c01f224003608003f100c930808008871df0000508016cf480c008a08001d33057f0801e884b2c001e080580f0043f8807a0807e0100bef4802e043b18000c08000a3080026501d1f1003c03478800a208007cf0f9fcc80780800eb10946d4808a0804d8100393081a6,
  0x127ff4001002f09400080802405008224804c1bb61c00380df714002a081aa110000d08006804ba400061abda8000613eaac00280801aa70d00d482c019126400a808016c3171b44844a080109d005f7880182814880012088184001008012b303abfc80743c0fa400120800b990105288028080017b0218e8805a0802c690029c4803c01f854006011af9c005608000537582f08042064d0c0016080df2b000840800608022e100f024801e080092b00733880600801d3f0017b88012080146f06f5648042178f50005008118c700011080240801d35004be8801cce727000200829e33000670805eaf90440066080044996ac0880840832f93000060802a0815ac012003c354024002ce14057c01ecb4005a082f200020080008b08001eb0417a10022080094d3a92cc80141857140016080986b0018d8803208141a30000dc801208019510017808016,
  0x2500e4003c08007e1006f04803c3c1d74000a0802e0d0231188026038a5c02ee080098f008a50823a0800b2900158c8108080094302bfc48066aa44a0001e2be61c008a0801511071bf0805883aea0006c24d0f8001e08015cd078ad480e603044000164ca2d4001ea663c8001406559000040803055002e38806c08011630058b080063e706c00720800be90570608078031f500042024fb4001e1429b0000c07df28004a0801ae30046c48004080232f000f8480682f346400300800eed0f916480be080011500e1f080300831a810001b08024080047f019d28803c0806d2500165080c60847ea300015c81d6080012531f798814273410c02229a407001ec41bb7800120800407131a3c804a08f2600018207fd000280800e7d0070e0807e080010d10347c801208001d3020b80813e477d2c006808001850160fc800a0800509008be08032,
  0x802da1000e20852208008410028248228120de4007c05e94400240800acf43d1fc800820e444001c08001b702b764804e0259c800a4111e60006408324a70008b880066ff09c003608013df250e60801209e64c004411636c00283c8c7c00381b57d40004081007300015c80060800b2905a36080e40b2488002408130c10036f0801408001b71a9e188060a94c4800183b55e800040800bcf1520d080d208016ed012b948044082036b000ba4808208006f1088a4080aa08010f10444bc832808000890323948458085d9590000dc800a0800b8901afb88012080763f000e34804208e607700003080b06c8db0001e0801b370050b480640800c8924eba4800c080e653000b4c8084080732b00e964801e35a810003208000430800133134c2500360806631004ea080160802ce900fce4803e34ccd800600801f750009f8801801f8280024080038f2228c0814e71accc0014089a4e90000348030,
  0x8081bb00ace480160801a7d2145008032bd8b04002a0805a67004c58801e08297310008bc8046851e80003208001e701454c801c0541bc000808003554cb724801e254888003009f05801000800223014d188042034b0c0020080009d0f631c80ba493c0000ba080c0d900838c821c1c5604015aa74ae000261025ec0066080003d8bd0f880180820275001138802e0804e190311dc801802cfac001e08fb0dd00003080080803c3500058080ba0a3e1402340800851014b84806ca76b9c01ce08098f90030d0803a080569b010e3c804ea9d5200018081bfb90001b080562ae09c000c080068500655480040801e2f00a32c801a187db000de08000d308001390244fd000a364fe000ec0fdbe80048081b9bb0004d8804601e8ac00ae0d1cd0001e080be6f00042c8008080446f0006ac803403402c004e0802429018780809806c35000104da03001e8,
  0x802185025d08801008046450081788048233958009608003010fd05c813e05b3e0009008020ff0054c082f408001df0893e8802c120b0000340801e4d001ae880180801e49000e58803208001250b018c80361ebb280024553690003c080006508003010ee659004c0800abd00d4408050cf1960012608050e300031c80d20821149000df0816c151608021e08067ab0230d4801008008592f01fc803608000711732508086082a83900007c8004080011b080025f025aad00b608013870019308082080268f000ccc80060824ec500078080c80806e93000370801608010b1003a44805a08043270127b081461937a40090bc3ccc00b4083392f0007348012080015b080037704bfc9031604bec4003e080007f135910800615463c006a286650002c080284904b298804c03c4200014031288004e5c1b440118069b94003cae9fe4001e077b08022e184b2400fc4bebec029a74b2f00002,
  0x825baf001010801c10e528000c080152b10dca080240803899000ee8802c11df4000280a40d000c602d5dc019a162790021c08001c101f5b88064090ab0003c080042d3d9ed8805c0804333001a8080d00e0a6000f00811d4d001e0082000962000010108a2000140582e80022098cf4003008000b508000c702b23d000808092cb00095c802808003a902979c808c08014d50ee38481127e337800ce08894ad00001c80a0080245f05d32480cc05f61c02181d2204000610bde802a608003c700d72c801c080155f000d5c805404e2340038081112b004664800c74f38c0034080248501de2c8032080103d0b6c48806a080112d0ae27c8012434610005c080629501d588809a8bf23c012802b624010801b7b401c6080df1f0024d88042687e4c002c040cfc001008003cb006c6c80360809299000bd080020801bd90af12c80280806971020b5c8002,
  0x805e13004e90836008028df002f10800c080708d001068800e020e6c0006082925d0009b0803008001df178d90801e08013bb0061ac802e85a7480056080774b00a8d480040587c400a40801ff3004c6c80ac084b6710000b48026abb1c8005a080125f0d4a04800602e52800420802e0300071c801808565d300005c802436f434005e08010af126a8081e8,
]

theorem S0 : RSFrame.seg 52065260000000 52065260997580 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510510504114514555155555154555555415555555555154555545154155155555544555555555555145555555555555555555555145505555554555515555555555555155555155555555515515555545555555555544555555555555555555555555555555555545555555555155155155555555555555555555555555555555555555555555155555545155555555555545555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065259991808 0x0 D0 7566 = true := by decide +kernel

theorem F : RSFrame.finOK 52065260000000 52065261000000 52065260997580 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510510504114514555155555154555555415555555555154555545154155155555544555555555555145555555555555555555555145505555554555515555555555555155555155555555515515555545555555555544555555555555555555555555555555555545555555555155155155555555555555555555555555555555555555555555155555545155555555555545555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065260 * 1000000 ≤ n → n < 52065261 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065260000000 52065259991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065260 <= b) (hhi : b < 52065261) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065260 52065261 RSData.cov b hb hlo hhi
