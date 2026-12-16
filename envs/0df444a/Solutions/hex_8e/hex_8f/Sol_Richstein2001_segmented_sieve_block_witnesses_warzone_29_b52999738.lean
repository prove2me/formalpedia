-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999738
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:41.988654+00:00
-- url     : https://prove2.me/submissions/663389ab-1149-4386-82f3-6768dfed7a3a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999738. Every even n in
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
  0x8004930c96cc80600806ee3000b7c804a86eb2000101ba08000440b2ac8001031f48800060800fb300164480020803ed7058fd8800642fa3c00184b38d401d2080062302fe98800c2fb110000e03bf5c00601edf34000c080394104024480ee0800d0f013b0083741089f803d25e648c00a8080035b013a74803014cd4400282e3eb4001e7940e800240802bf3072450807e1190f400120299d0000612360c002c320e54009c08000f108004cd03c61d011e080008301cae8800e1b55ac005a3a33780010109fc8003e082c0f90002fc805807920c001408002e30d58a4800ad78f20006608046c70005c48042087f88f00003080020828eef00008c800a2116c8005aa27164000c026b2c00660823a7100066080245b8a38002a08004bd1a4bdc803c02985c00780806bdb00e82c801e05dd201634,
  0x3b7bfc004e4671e8001c0800d8539b010802a0807eeb000474802a08006d953daf880140804bf70004408064080d7b3000fd88020080243d001d6880240806ebd015d10800a047694005007da640018080018d01828c8100b36334017c3481f401da019f60022e080025f00c6bc81ea14ba7000f2080384b0027f4801015e49c0008080c2ff004d8c80a6059eb0005a08097b70018cc80d868e58400aa0824425000de880221363a4001a856e20003403fcd800380e5b0800280956c4d0000188066558cb4001408015490082dc80280801a3f04bd5c80180800be95c7744806e08008ad2414f8843608001cd028314801a0816763000158801659df6c002c08024c506e38c80280800df300401480260800c775d285880c422dfa003b6080044f1465248016080040f015798803e08084470001fc805a1afdb80016080009521f0cc80300800985001e2480020802141105968800a,
  0x1f194026a08005e7013c20809008000ad35fb8080200800a1305f44080300801f1b007060803015ec80007803cf500016131b5c0206080091d01ddf8800411439000fe1c007c002e03ce5800d80f7e180032081058300134c805405cc6c0030b53c0c0012c96b98005e08236c3000144801264f8d800662b4d24003c76b4a4002c0800407011e9c80f6061450000612041c001c0800f5b018954803c10a4e400e0080684b00d544806617fab800040800049bceb00800e65e804002a084d44d000070804608001af04035c801a081640f00037080ee08124070001bc80060cad88004406d8e000dc080142f0042d885e208000c702424c81aa080151701aaf0800e01ef4400060800b99002638801cb306100002082b0c1000a948012aba058001608ff277000024804e0801a6b0762c08030080002510cf20800e0838f8d00005c8030,
  0x80018d0ad95c82a4080319f00237c826608007c3a30760802e08008c30262bc800e2b62f80016080fadf0002f480060804a8700ed3080260802c870699448052080001149368080e40b64a800564d41ac0058b0271c000243a5e8002e088f9890000b480181b59ac004409dedc00460800cfb174a3881a00802275001b9881b00802fa5000b1881c202f8dc00580885e47000024801e080122900f648803251f4cc000c7e663400965da700037c2a2e08004e0800bcb0129e4803e08005db00c3b0808e0809ef9000b4c80060801ad5152778801e0da91c00140837340064080028308003590328d500300ba0e4001408007c91f2dc48022080043f00b5b080920cb5c40010c65c1c009075945c00500800fa7026b5480b8080009708ca9c80c8086e44f00011c813c0f543c016457d4bc0196ddb26000360807e29004764800e08136130001488036080227f00430c81fc,
  0x80743f004cb880ac08001af02e05081348a680800041b1500001421cce8000653c30c00c608004696968c08010084916300006084ce56f1fc013e5e834800600c07680084062ac00062777f4c00603d766c0088080243d02178c801401f41400720801a2f00092080180231b0002808001d30a48e081bc31d7a80002082ad4002e7961e8002008a16450000e8805a080229d01918c800608ea9a300005880540a09a0006c022ee8017e155de401e808002230141a4819e0a664000f656cffc008e4d218800a808001390255a880200800d3d3ad7388016080033744196c800808003d70062a48058080138b1bca74803c080059500fec4818e089c0af000058814208f034002c046e1c000a0a7b38002c05dd6000a2093d64001625ad90000c0c883800440ec350005802b7a000b6,
  0xa3e28000c08478cf000040801c0b2698004e0882fc0110080ce9900089c833417df9c04c2081c0910001e0800e7c339c00360832a49000418804c03bf4000140800089076588c00a080036d039d2c804e08042d30009a88044080007f08002f9136461002208ce3e300002480380800c5b5fa26c800a0b704800140f131000040c655800561c1d9400180800607002c148004036e040038081d80f000094804c0803dcf02cb8c802002eaec00a60806c35003c90819406fc88007e081ca69000404806608002b3008c00807c0819007000108811c04ecb002aa05922c008608110c900079080822c424c0080215bdc004c280e0c003808032ad003b6c8018080872b0148e4811a080059312890080fc022dd8000c080003b104e308022bbc5b40020080193300314c801e0800f59039cb08028080023b338a60803042948000480800095188490800c0803eff0480d88008,
  0x802441016944806c085f97100018c800667fb900098185ec0041e080065586f6f480ea08000c5b66c10808c080f7800ac080010d1a16c080320800f4709f04c80660961d79000010802e08025c000c0804c2d000474800e10002d7057e80806a08000df08003ad01f3ed0032019f78000c1da11000160800abd13d25c801a080010f3830b080340a7da800080374d8013e08006a300aedc802a60fec8001e0807bd3001d2480660803ad5003c80805208f8341000054808a01f84800440811f5100014080b808017c913e9f08074083f10f0005c880d208040b702b78c86f6758b480034107fd0004a37ae1c001868aae4001c12f87c001e08005bf1dd738804e08a1a4001a437788000a1808340042025ad0002a06b64c004e081813d0001e08062080103d01352c802e0811fb300054080060800bf500be14807808358a50001a4801201ec60006808000a308002bd01add1003c,
  0x118fe800780807f630080a88016080098f00ba5480e00aab8402980800397573e94817408003a926fb7480080c5fa4004809d774020208001bb0e4f90825e0263f4003c0801433258dd480501a494c0012080052701f4a8809a1989cc001a08047b10016108048080021d133760802a08c1940048080055d19eea48030080080508f6d4801608008716d99b0801a0e4d04001c0838f330000cc8018081533b00303c80e60b9948011832cd1801a003bac802ca080c6b300079c814a08091f1000430807e19129c001009bde40008414d2400fc32fd7c01688c1dcc003a08c31f30000488008080040f04e8688046080123103c21c802c0805b19000f3480040806ac002a08022090013388018081cbdf0000a8800e0804d1b00254c800a1ecbb80020bb02880012276ae40034080607900882c801e082457d000ff0803c0800305004c68805c0800ce5009ca082e6,
  0x80c65500034080580804813003ed0802a54e07c002a0e21b8001a03d07c02ac968c84006008000670771dc801c23c25c000608016f924acc8806c79230000c6084e6b30003fc80147a4644003a08012d10b3e0880660800151039abc8126080162502784081ee080030508927c8138080375d00141480e40802e9d00d334802208280d3000138800c0800a616222f0801408004a3003ba8805e05da2c005a0800cf1005cb8800c0832a110005a0803008015910bbec0802a03170400020237b80048961b88009a92ca54020c1c6f6c01f2080017b017318802807b5e8006c022200005402f0b8000c084becb0002408024034d2801b008001b724e53882d8080016f080026b072f3900763803f40074080213500a96c80f00803635001c64800408002f90a0d4c8006080202d001b60805a8c81ac00067e59a00008080631d008830804808021590a3ac08012080c5a10004cc805a,
  0x22e220021408dfdcb0000188378797ce8006c0803a2b00cd5080e408067cd00f048801a080dde90035b4802858fddc002c08036e902bb04801e0322f0009c080006b0a1ac88022080443f0004a480500fe7dc01da08011a10011c08172080061701c95c807e06be20006608021f50022748002099a100042084805f000034803c080b5690037cc80466596e800560c1db4002405a3d4003c08004eb0541b4805e1e64e0005601c0fc02761c3a68016c0802e39000e70801a0879ae100006480162fe71000244c20a80048080457f0025f8802c08017bf0b31e0803011df80002a1f3594009408016ed0a185c807e080033700edd881d00802f0b00f008805a081012f00020c83c00ce174000a726ea0001208007790097a4801808016a90fe5a480ba046ed8000e08635c50000bc800a33d698006c0e38b0001418d6b8006c0800f170f98308048,
  0x80003b927294801a02bb28005403f560002a080252700c14c8022064cc8001ad7e0b400100804b6d0003848018dbeff4005608001991b3118801c08163c90013e080aa1eb3d40006080015d183e00804208000e90babbc800a049458001808005270835388014098d349000010800616c4fc002a04d650007608007453659ac87340b3f540010080153705c2ec8080080183b01818480462e48b00086b8e9c40010080125f21d1dc807e056f58001e45a55400d8080350905db4c80200654a4006608000ad04de70800408000e30800133012f190018080016101c968800208243cd0000bc80120800f530078b08046080127d006bac808a087923b0000f080440800ce3062828807823af88003c08003b907f5e0c0420808771004b448064080091d005acc806808e84b7000034805a0a31f00072bc435c000c08000bf05e48c802408009d926a2148078bd1ba40094080179b001074804a,
  0x6383a000fec9dd24007e0802149043a088082171c5400c29b02a001660800bb700720c801408016eb00e8648006a239e0001008261f70003008036bd6864011c08004c7016a248070080403f042cb480a808009430121bc85a064fe6c010e082b14d000450803808003730bf620801e93521c0018080227509e3b4802a1cfb20004c081806b0029b880140800e27034ee080220802f5702253c808c11360c00300885140070080069d4d303480ae0809f3b0003788054344340006e081682b0000c4802e043e7800680800b570024e8803c4e6a40002a08007bb002f2480040e9f6400789b1864001e080123100685880746223300024080025722f588801e08024b500b3ec80360800b8d0014608108034750013c0804087001f0880322b71c400040801867051abc8002087d84f000028806c025370001e085257f000344800a054b40041a600d8c02e8,
  0x36221800ba0801885000dac810c080134f00d8fc803c0acc140200cdf3ac0034081bc350019a4803208500950000e8803a08006c51f32548020080424300a22c805a159a600028083d23700015080e6c945ac0016080003d080028d083b39006c08001af03e880809c037b78001a0c13087000004809045d84c0282d54d5000480841a790000e080280801945006990800c0804847019d5880500803c5300db9880e40802c8109c410801c080388f0352c88080ccbab803580845bc90000a880c847334800460800e570025a48008024dcc002a09f53cd000008807c08006df002e5080060800a3104890c806c080079d00d6a48006080dfc70006c0802c080060d250d68815a1801a4000cb4f30c00660800209080052900d4110294a923a8011408000f10a830080200808ba9002e40800c0801e6d0018f88006082249b00007480545ab174002e080006d9fa15880508edbd800660808a1901142c8022069d680024,
  0x1a7f68005e08021f10a2b0482cc2667c400a20803d19005f5080ee093e17f00000c84da08002b3013ce080300817800006081a4c1000714801a574cc0000a08074e7002634802c0801ac901501c80460801eef01d298806204981c000a080002f17e890801e02b8fc002a0800cb3016b60802c0ad828007c08001b1144390800201e90400180808ad7008f14800608069470043f0808808005e70b7fc08014080007f0800277020009002807a418002c0808dcb0003b0805a0a11d4010c08004930049ec8426031788009ca9b1e0000209fbfc00420e83b800060cb31402d423a2f40066085ddb5000168800224d7b4000c0bd154006c0801229036a94804808f415300001c803a0800455069ae0803819b250006408002c503e2088036080049d00ba6c80e40bda74000808028bd01364c80c0080b3e300b64480220800e8f02c0a0804e33081c0020080a2f70013cc8096,
  0x5b1ec0004299f94000e0885019000160801c2844480036080022301c86c806008000a70f648c808603eab000ee08002dd0800641005725000808001f33419bc80280800e3505292c803e082ea03000688801cca74c0001803f150004a040a6c001808017b9007e8c8070080059901a454808c0800419035ce48022080083310ac10800c089c8800548f3cd0000e02218400a60802d4d0810a88060080052902c17880620815daf000efc812c082e1a1000a1c820e72855005d0036a500024080024b01723880600800449124308800608013810774fc802010e04c003007e02c001e0807079000460803c0865bf9000028805284dfa400240800935033c6c800617ca90006013407000020803d2100883480420945b80016082baf5000474803e0805419007400802a307cf40078080e1310008ec80a00800bcb007fd480080ff92c0024a5815c00c00857ac7000064804e,
  0x2ad1880030080b5010003a880c808078bf0003b880e445a7900180080064d031df0831608007cf00de9c818608001f300a9f8802c08000ef080044f015c8100040800745008d48808c08003c70066e0802408001df235eb880280931297000018800c08000ad01a310802c082a28f0002488012080a0b70001fc8012080a6e7000370801608001010800265015e1d00200d556c004c936ffc003e427d3000480b8f0001f20cd76ef00000481004388dc006083333400a808001b108002b306de6d021839921402d013d1440016080068501365080aa01bb0c0090080120d072b5c800a08005d5007458808c05245000120803209001654806a1795c800060800d13006ad4806263cdb8004627420c001e8f4a20005a0806ac1000954803e055bd000040801df900b1d8800c86fd30033e080241901f70c8256080031d004ed8830e5e88b400c008002e30332b48030036f740048080052f18d6f4800c,
  0x2b774001008014331460dc80145e0474000601d4d0002e08001c90ecacc811c3c478c001c02112c00b4618c540048080016f03c6848024080014b42320480140804b850080d480160a6c50005ab65c2c003204d498000c0804b7700c520801e080e3830001dc812c4f015c00b21a6628026a08032ed023eec81200819759000d2c805a080189d0687608366080028103a4ac806e080035f0084b880480808bd90001b8805e0d4004003603720000501bb320003c080006b0234988010024d68009008031390348d8803e08000f10800199180665003a080023b043a28800e3847dc000608009e3009a908052080038b03c8348026056920003608266a5000184808435df94004685cb6000606b30a0002008368ab00026080420800c8365fe6c8078080363700049480ac0800a57004d1c8002bee17001960800397003edc815008027770c2a84801a06c6b00004,
  0x3556003d008010f3016f80845e08f24a100004c801608007cf6196f8800c085505d000180801a01d5b40036080010d03f62080060805c510027bc80900800f7f008dc4802e0800ab500d158803e135754004e1627c00034080b2b700025880180ed438003808bb115000028803c0800757216ec08022b602440012080a3b7000c18802a081de1f000c54803c08034010095dc80300654cc001a187d98000a0802dc7075f8480ae08032c9062f28806c0810237002fd0808aa631c4005c080016108006470137cd0030085a13d00005c80c40f8814002c1de25c00540c019c00d25454c800700802e3700064881be9a7d4c001c080085d0de81c85780a57f40010080c88100282c800889629c004608227800060800b99483dbc80540abd86900000c801e030858003c0800191080025f04b75100381c1b40005e102f3c00420800529006000809c080064700832880300800ce50557b88032,
  0x8da3e9000018801a27e84c0006318548003c08009070022f0801862d50000281456b0003e0802db5026bc482a008123fb00020c805a067f40002e08027c1000edc8042053fa0001e080040f0151a48072c6c54000d4083bf170001b88108019ee8024c080220f0020908016171474035c08008517b450480188dba2c00220801e8900eb08804808a24b5000018804e08001990c06248044058e1c00222dace0004208000970e1b048002062c3800160802d6501445480240800059080008b03447d008a08fc43900003080fe08b2ec001008003a106d284800c0801e4f03d7ac801e08077b3002b2080141f2c28001c08001510789c080b408001af00d0c88042049a0400e40800455010b848078080075700fa44803008041ef00308480f208592c10000388012a4f704003a1b2940003c08000d304c188801e08008bf01a54480542fd3b40030080017b0e694c805008006ad00a6cc8162,
  0x2d7870000608a35ef000044806a0800067080064703a89100085201e0005a080262702a734802a080b4430004888012432304011e08003d71a9928803204390c000a5c83800024080009508000bf8f284900c808018c703239881860bbc4c01f8080052f00bbdc800a5fc358004e01d3ac009ebe744004ba08001cf019a6480186453e4008c02aed400046a2a2c000c1e5eec008a080280d061a70802c080ee63000f88809c080a12f006c40805e08018d90f2b2c8002080f499000380800604d6fc00280845ebd00003c80440800101080040f01cf4d00904882b4004e0ac8a00280080121f001c208026343db400ca080468b044700804e0a122c001a61ff70002808000a302cfa080423e556c003608279ad000510806299568c00e208002bd01fcc8847ab99dfc000e73493800242f56f0002808048070027c0802c128ca8002442fa60001c,
  0x240a2c00204a923400602c918c00044e0234005c08332ef000074802202e45800d2c1803c00f00800d0308f0c4801a08b2207000020801208009f50af57c808a0641180040926a18001a06cfac00120ccc7000280803463005100801a2730c40172b572680158080385f0055e88372387d7c0226b1e478000ea0ca84000608007610033e0800c816868005a04d11400c00b8094000a080009d717480806c01fa58000608005090081cc807262a108004e16c524003c1006bc012008015370027cc803e08075fb002e18801e6daca4005a3efff800520800ed507662c80060803a13000828807401cc60020208001af026ae4829408002dd01be1c8056023318003c07efb000400461700054080fd19000d38817a085f0b30000b4807208001912a663080d208556cf00018c800808000ef0a21648006,
  0x94d9c002e0806b2d013da0800e0cd46c002809e2bd500000c802c59a1ac00760801835000c3080d20338c400f86feedc000c080302900701c800a02ab70005408014b104c87880140d56e0002808003b3049950801a03992c008a080025f00f5f8800a080e4f50001ec80060800a211734d8804e03462c026c08001c12934c482401813c402a00810c030050b4802208019990014d0802c0801b55002c1880060ff16400060800a7546c1c081180802735003cf0803e08c3cc024c08000c5272d4c80129bb858002808077e1003be8800e0803161001b7c800c080106901720c803a08038710308a0801243f5e4000c082ccd700039c8030080060700af14800e0840a1b000068804e10ca54001c29fbbc000e1d6ae800461f3cbc001e0255f0008c080033b04b8d8800408002230ea75080240b96e800b4934ce0012004ef6002760a149c042c,
  0x84e87d0000c080300800ce5003a2081862040cc004e0620b8001a0311bc00181ca5c4001e08089450002d8805408003f1012e50801008991af00003080029cb24c004608085db004740803005ac6000387cedf00012a43cbc003002d3340108080026500da8c82ac080159b00f56c82a02f7344015c418d84002837d5bc003c0803d790013bc8050080002506b8fc80d867a99c001e0800f5b132538800408003a1080044f0080d100660800b993418a4801e08016750034f8803209a6d1f000014803a1e41700108080a55b000240800808000e908001a5190551003a0574bc003602bdd000240802db5006f78800608322790001d4805a080745d0030a880240800043080035b065401000c12b868004e9d9b6c003c27de54006e8b63e8000c9ea4a00010080015b0800269032c41026c08220270002388126080aee50054bc80e208009a302ca4882e411de9000de2bbb14006c,
  0x80184d042c68801818000290e95d881ce01d014000a080130d0028f88038080ce47006bf8801808042c50063b8800a27f1a4007e080329f00052880a40800ffb00a5108108080040f00536080d8344c90002808015411252e080bc3089f8003417e14000b003692000c60800265063604807c9a9284017008d061900008c806649b890003a0800c2f07e144800c3685ec02fa96939001aa08004c757033c803c047d9c002608039af00371880540a3b4270000108100080020901a79081f40801fb5002a8880420525d400f00800ab5a0be0c800a0800a57018c3080500804e2b0019908012065e4c00300804c0d01b74c800a08003130360d8803c081723d0014a0801e081484f0000b480020803b530323608030b408c0004e08008bd00438480a6cdef1800302ce308005667432402c2080058053008002a1010948803a08f37c001808065fb004494802644be2800dc,
  0x31d40002a094c29300002480241033bc005a1a44b0007803d68002460337ec018c0f5ae4016e0800acf013800801408058f90005f880300f58a800280672d800440c63e00028097d10000e0801073045e6c801e080011908004ff01a7b9001806f99800040801b91082440801a0800b2d01851480460813f07003300800e0800f0d03808480120800071080011b01f7c1004e08004933d924c802208001d314d7208050080048b06e2c080240814ca7000838806008017c900144880ea081241300036480460800a6f129d08800e037b1401ce34baa0000a02d93c0008082c77300020c804e080328d002c6080ac080f3af0002288038326e5800de08072c7013dbc84cc08000c108001f3039ccd003811b0b4003014164c0028080f11b00024c80120800b47339f0080cc4b29880030089e19b00001880c68d8a9c005a080a83700769880f2026aec003c0800151016a3c80e808038e300381c804a,
  0xaab58400360a5f60000cceefc800020815d2b00038c80c60809f8f0003e880726b5ce4000435499c00ce5b18700004168a98003c0800eb122f5f0803808143fb0001c0802e087495300003c8026080adff003218801e0810499000cd4802a08006c5032bb88082080009505dbc480325d1f6000220806695005d248090234f6c001405923c03900800a9900175c818a080d99f000ba080189a4df0002a0800e5702d7bc803618000111a4150833c091191d00004880263374e401380807a5700817c800a080259d0013688008020dc80082080004972315c80d41319cc0006073de0001808003cb45f350801e08f6d0d000044801e01ab78001c2d7080000e0800d13001484801ca963a400440800af382855c81204d4a4c0394b19ef40060080002f080004f18b7e5000e0800335009ca0804608023f30f1b9c80261dfd980012084a6c003a9890700018,
  0x8d1e80028058a28001a17596c00788b5e5c006601b0b8000a0804897001704805a0805d410007b08038019f4000280b097000321b64f400b8080467b00077480ce08001a5014b0080f009ffe000481eb59000ee33630c0078023754002c6d030c000a08c8fb30000188032a5d75c027c2737ac00040dc1ac000c0800737022b84806e031300001e041f24003a06de300002080e951000e5c80420801d23074f68800408033a1000e408132096b7c019e942a2000c808007c963523082c289a51c00f21f9da800be2054c4003e0807685002ff0800414e668000c080015d03e85080080800151011900800a093a65100000c802a080009d01ba08800c08003b9412c8080620801da5001acc801c080045d0053048068523dcc002a090620007e080f941005ce480f43ffd4400fe3f0380051a,
  0x263f8004e08012793b2f04800408011f505abac802c2207840006679180006c080020b0302688016080006702730c802c0800679013afc803434065c005c48dfac004e0860499000118800a08069830010a48020245b0c010008304cd000174841a341e20010a0803c8501cdbc80a8d2d63400280800d1f0594e4812249be7800580800b150422e880320e37c4000408012b3019a7c807e02b110003c0f6108003e081b97f000124803008001b1009524801e2059400018714970004605c4e40036080286101018880320c5984002e019f38010a02777c008208002a104344083d80a3d7001aa0800065335ff481e00816d710001a480800804d33033dfc8048098d8c001608000e9018e40805c4325c80004080033519bf00804a080051b007bec800604cf60003601f01c00460bc89800780800fad04b73880087aa2380018,
  0x803d37016494824c080406705c27482169856e000060800989017dcc80121db350004a0472cc004805944c01960806209001fe080e008059b30072208024086df8006606781400643de2c400060802b4f0009788098080134900f9388018a38a88001812a73800d20800a6f01a564813c39267c00b00804739004dbc810608005158078a080746482d80016031e0c004a02e7d800fa08141d3000ad480ba04b870003e0808d29000f74806c092cbd7000014805275940800320bdd9ff000004808402a6440088080075106183c80c00c6a74016807e6fc001408072d7005be4808208001af00b0a0805008e700002a0bc5351000004806403f1a400ec0800a13069cbc80169c98a0021c08059f30059e88012080070904df1c808c080953500481c804e067a50003c4de68801780863d4f0001f8808008000b3080023b03b88900660803d1900a3e4808a,
  0x800acf0b07488032069104000c01a71400c0081153900018480060813c0d003f208120080260b0011e0801608001f303a2b4800e08602870000b8802808015c1000a98806c0829e33000150801408004c1039a88800ca43ef000181eafc0000c0809d0100075880464a685c002c0810d230001dc80181337140022080037789f190804e25c614000e0834de900009881965df78c003e12701001f2080092b0abb4483841000007dcdaac8034080044f49476c8084085985b000114801e0800305007068806c080002508002f9310e010030912c60004a0f91ac003a08013871339c8803e02ed2c002809273c00360809e8f0007e080900b73c0000808008ad007fd080be0812dd5001fa48020084a663000254801608065e3001a288062166fcc004629e548000c9944a000129dafac000c080120d00195c805a08e7193000030806c080013310a98880620359e4006c08022f700121c816c,
  0x8004e1076e6080b608007f722135480280801da500741c805a080094d003bd0808001dcf0001e69e53c00120800593026e30801e08004c100a58c805208010f11c0bf08012cb9c4c0018161d0c002c04a0bc0054081067500031c804e080002b08001fd0e7401006608013ff005eb48024b7b55400522e1e6802e4080025100c080841e1db68c0126080010d08001b7035b9900243b6f70013a08034ff00210480360800fbb083110803a0800e2100146480c008002ab1e8d8480260808f3f010e50801813cc6000040801159001398805a080a7d100015c800c0810523000ec4803e09ded05000010802a0800871003b5c808a4d6428004808290830009288006080391d002774800c0801e3d000ae4802e022548005a080110b002d6c802008017c903e8dc802a1da410006608001070800115039ebd0030081666d0001ac800c0370fc014e025a1003e402107803b4047340000208000c50420ec80366d3c900034,
  0xb6724003c085a4d50000b48014032ec400483ab244006011ffec008e08004bd04e570800c02a4f8002408028d900a290800c027b280054080468d001f50801a0a2a7f7000014801c0815a21000d2c8032080025700c20080480804969000550810c0800de5022d28813865899803a20e7fcc033208033fd0005c080d208005ab0184c4805e08010fd00eca0800209aaf0100001c801208001f30800239016479001e081a7f50000d4800661361000480811ba9001ea080580800a9900903080180800b51353d00812c080085959c5988024868020000c0efad80008bf01b8000c080016f02eae0801e080393d00ba2c805a12f43000400810d890009f0807406bc3800547bbc20001258330c000a1ffae8000624ff6c0098081ca71000fdc83703ff8f402a237c1a8003093c5a800b40800a61afe2c0805a08013bb009af480be040890006c08001bb008d18800c,
  0x89b5f70000488038087f3510000288064080539500a9b08032082919b00008c818a080552b000d68838c0be420000a0801ee3004f5c800287e51800b40801d5d0027e080a809635000420800095080010f03e78d005e2ce290015c080034700a7588036093edc0162037ae8011c09843f700001080580802309011580807203750c003208023e30019a88076128b5c001e08000670331b0803808030fd002e60800608079b700c49c806a08003a103624080262ce48c00040800595002cf48098192574005a0801a21004a18800608160a900017c805435dba4004c080006d080042507a365006c0611c40020080013708001cd09fe0d011a57509001e608003df019aec800c08024fb0053d483f60800d872dbda082ca0800827885f1c801e0800cc732b870802e115794004a07f960004c0800fd9002658806c080018d0181b08060068190004201beac001819488c003634a4f0006c34cb78001e,
  0x80063d54b03c805e475128001a09ccac00040801f1b13fe6c801a0804031022fd8800c0803c35008170815603859c006c8598ac004620f700002a7d165400088baee400120931480004080033b0057f0803c342648006008006b9bd364880660801a3503e9348008c6221c00040809737000aec802601aac800ee080038f047e1480180801223021ef480060476d0000e758864005411151400100ca3bc00567a81e000540258f800282adb780006cc02f40072083522b0000488060d0423802700803b2d0420a880c60800577004944823608e59c3000020811808011d70f9db080f6904134006255d600002a14d1cc003c32989c004e640b28001c2693a001bc08015d70318188044da22e0003008000df062c008028421ad00116d23c440004588684000208034bb0191788028,
  0x800edb0052d4800c688e540020055e14000c0ef13400246296fc001608000952c77f8805014244800e40803e77064c3080d008182e10027f0801a74a7f401a8084155b0000fc870a08005c900507880640c36900012080326b0022a4800eb0747000600800d13068b3080040927a800446bdc80004608a4e8700003c8002b0bc90000a4b543c002a08003df005748805a15254400140800e27002c448024062944005e080069d08006cd003499002408001670448e080b6080016f0171148034b50524002408004e11c6f748036080005908000b306d879000603ddc4015208007d348f398802e05b5b40072308f880002080048b0052948048080043f080084100536d004e097a88d0000288054080f319004db080880805383017700803c0800f07019c0880fe023f84060a0f19c800a408000c7c4a410808808004cf005820802a080032b1947fc800808004b106ac84807c080486d0056dc8038,
  0xddae8008245d614000e0800067045728801c0801c190f3de080e408077e900031880480804283006108809e08d2cc04a808007730023dc8018081db09000c24801a5094980048080004308006a304dab9008a08002ef018254801c08af24004a08024f700794881200296f8017a1740740144064ed400ac081a8f700015c801a08017a500bc208030370480000a080adf30001748002080cc41001388800a05d354000c081f46f0000cc8024334fbc0090080048105865c803208033eb000a3080840dff880004128ca000a439d1c8017e7ce8c401ca08035b70072e8812a02f45400e4080002f2527bc81500800f6b09468c841408001390105e4800208003710b5d60802201ee1c0038a05a3c000c0c50fe9000004801c2c1e4c002617ced0000c08003b3143a988012b0fb54002408001cd0327dc8064120a74001a0801e8f0045108030a4a310000a,
  0x3e50c001008001071c8fe48006081ec43000c6080e6023af40072080036d004d9080247f72d801720801813002994817c268e1c05220a1678013c0808eeb0043b080080801567009140802ea5c654005a08000df08002dd0c6a5100140337a80048080ab19003d1880b408087590009b0800a08008530954848090080017b00d86c801208055630003a8800c353be000380802a7300fd7080160801241132264805a02c430001408014a109501880240800119092b60800a908a54000e04279000580801139222900805c08004190202a882400801979002b88801001c6080018216ca80020080872b0062988442080280703186c80120805a11001290803e08003f5015694810e08115190014c8810270352c01ba08006ad0034808002080103d00695c803a4696c8008001b038004c080ebdf0001b0804e08009d903639c801414da64002408001910233ec80460806415007f388006080127d454d94804a,
  0x20af0027c080003d2284c8804a082e74b0002d4803a080004707daf0810808004930266a080aa08007c305a494827c0801da7024b6c80660c7bb800c0031e88008808033ad01cdb880188da4580026c07004001608008dd05df90803c051768002c175600004c0630480038080003d05778880220801d710c4764801e257118003c0800337705c00804408012af28b03880283e0a78001e08009efd3f074803c0801ea1004cec808008004ff005cbc812c4b9a9c012608040a9037f3081480800ed5001bc080b604343c00280800acf030abc807801d51400060800265005d488018038a780132beb84c01a408000a30239c481e0080011b01188c806e0804e850045b0800c4cfc88003c080002f0ce480801e029444001008015bb1348bc8024080050300ab0c80740804c1500076c8018bf3af4003003f9340010019fd40108292a7c000608017092ab748800e,
  0x80cb05003e70802c1e62d8020e080009708000ad6869350060080ee0f00053480061194f00242247cf4046e080a075000cb081020802c9f009c2c80124d94b80016db108c000c0931a7900000c800c0853d4003608005170049e080485556900014957bf800286d8558000c2a6b40009829dbb000640801505001b18803202090c012608004a306aad8802208000c708001850e7085001e0808be1000e58806c08003970bff40802c080036d0079e8806c08ead8700001080c4080e6e30006d881ec0800c83082050802c0800679029288823404c33003ae080065b8490f4800a037500000808000658a3430808e08000890203dc807808004c115398480c808000e90af4ec800c080ce7b0002fc801005e11c001818c3fc004e08025430a2b7080024777c4007623e5600012bfa45c00424d6ec80036080018d01f86c802c080052960a12c802407ac5c0060082d6b50000ac81de,
  0x1996e0001e080016f02b26c805441459400de0800ae70a62c0800c080022300c228808043b63800842000e002885a4b5001c6080101f00e9dc808a0804ffd0070b0801a67abcc0024065b54006c0805d3d01055c800a08070ff00085880f2023b340004455454001e080928d00a9e0807e271ee4005a2ceb3001047eb8b80286025044004a08180550002188022080ba53001a6480240800a490bb26c802c080552b0002cc800c08004550439cc8022080008b080020904ca29005608eea400700800bcf041b5c81020800097080012504d329002a8341ec03080def64005e08022e1012648813208002ef0b789480480800dfd001a7c80202b5884002e0fe41800720449dc000822d38c003c08009f5d0ef1c801208009e30163188042080266902df1c8006042ba80028080015b00f3488030080045505632880140786b0000a080051502331c813a1c0cd8004c,
  0xb3e2900084080011b0d8a68802a2cb65c00080808fad0001f4804004557c002c247d9c00544939ac00d80800e270b26f4801808017ff1a179480480ffcac007e0802c59017bd88036424814002402329400345f9fac023a29890800120800125080014b01692d009e1423880006026324003c0807b19000574801c082b1a50004bc82600959c1100001480be0f22b000620813c1b00073c802408002f907f27c80360806e4500ced880061bbbf4012c020f7400f40800ae50625a4802a080085f13ef48801e087558700003c801401e244000a0806485002ee0801808067df01119080260803dc90061fc835e6358c800ea09db37900000c80c8080718700037480400800061080074f03ebbd002608024df0d35688082aecf54000e082349d0002688030080102b002bd88024269b90034e3d70ec00240805897025274800a083b4ef0006188026083f09500005c802208112cf0004088084,
  0x2a2bd8020808001e700c5b8801a01f8a40006031078009c0a99c0007c10de68001a252484000a03ed000018032b5000360800dbd00129c805c0800125016954800c0807e710005fc802a08106c7001840800410a268005008005810148a88034063c900036024f24001a9fc1d000a210000bf054ecc803c0c4f34007e08010851190d880c0ac8848009608e093f000014800c08006fd080090500280d006a0912c0000e6d34bc0028028a7c0012080007f060630802c448c88008a080167508bdec809604d7b8000608087c70013ac809abab868004e107214001e08003c7724200804e080033d7e249c80840aaab4042c080078d01b654834208000350800107077281006c08003d1040b78802a40cbcc002a080010114400080264a92940042100055d004390802a097e1400160c5eb0001444e298001098bc08003c,
  0x81732100126c81e814b10c01000221ac00145738bc002872d55400020800ce50437b08018342f40006a08056170007bc802a080c31100625880d267443c0062081f1000960849ba90001cc8022080668b0009c080140805633000788806a08003b9004ac4803c4efa5c00020801741003718806c285730001c08002ef02827880600806d7b0004c880b01295a8006cd8f9400700080015bcddac0806608221bd00084c80ec98014400a2086c9dd000028803a0872bb30000548038080017b0325c480122becd000289f5580000c04ff0800125926ec000208001853658c0801c044418006c080060705a870803208054410010048040518b4400060800e57266c4080c8ba3830001c080db1d000b28801a080e07b0013fc801208003df08008150041610010080023b294900806808011a5049c9080641e3df8019a03c7c400a6080008903196882220801b050aae44836e,
  0x80107b004630801808005bf010760813605f88c02a208006f7013250808a078b54004806f30400880801345001fd48218143a140184032acc01b00804c010010d480b00b1e2c000a0429f0001e071bec002a08011ab3538e080569ca17400060a636ed000008803608015f700467c800401a3ac0002080044f003dd0801c0803835005268805c08038d5003940804202281c00540ba4040040080008338c45480980816a09001054818010ae7c01aa0800c5f1f7b10816c0802a2f002a18804e080026502ff64810a01f16800b402ba6001bc080044900443880609dcaa800a01215480042080226704f0d4803cb5e2f40038091ef3700001480040eda140032080095f005630800408096d100ce28800c14109000c603ae3c001abda9d000d008017f5004050843a08417dd00025480222f10d8004208308ab0005f480cedbb938005e,
  0x81d01100158880120a21e03000014800a088645b0000f080f05570d00048047160012e0808cdd00a8f48006092b17f000028805210000f10ea62480200bf95400940801ca503f1bc8006036c6000a22c379c001e145aa000360e9634003208000f1080049303a85103480805da900878081900804c61014d60801e039a14001808092ad0018b480028db350000a0803bf501064480aa080091d209888801210b05c004608001f300b898801e1637040014080263f032134803c08098bf00ac0c803480997c005a0ffd200140080016103926081720582b404aa0805fd50014888008085230d000088804c02e08000a2080f40d0003fc800204c91800062d1c6c000cbc7adc009a080184902e3e0807208e8540074080637100079c804e2eb1d8006a1d09c40018080019908001f308bcd500260800e270011a880160297540042030078005a0339fc001a,
  0x80509f000444803608005c900768080200801d3519c940804e026984007008008ad094d7c8050a4d27400d604e1c8011c080020b028940812c08008cb03da088132081a62f00034c81c80800aa92609e4801c082475d0000cc8006080004f08000ad03af5100300804c9302253080bab3019c004a2526080084080131902c6c0821008004ff01e7a080460822ecd00081c800c098ea1d00000c801408006d9039d94801c4f5a4400480a7d8400fe7c0250009a735b94016a2932580036080ea71001fac80340801c3d008034801208007610d92f0801406ea88005e081f5d9000f54803208113bd0001d8802e08008db001e0c80480236f4002c28ad7c00643ed8dc003c08616c00da08008ad004bb08288080011b080017503b60100b80333900008080078b00ab80805208002dd005bd4802410b7ec00360800edb231c78806006f4c80048080246b03a008806c055500005008075d9002c6081ec,
  0x92e84019c196d4c00860ffd580064080136d15e07081dc0816c6300129882d008001df0594e881d401c7b000160800af101d7548096083672b0007f8802c86062000220801e4001e08d34db00006080e6080022308004ff01433d000a080061f00bd00800c080d14100025880082af90800280800ed13e7618803202ba6c018a32ed10023c0807a23002ba880d628d0c400245075dc001e1407d80056081a69f00008c80120801039006848801e17656c0394080015b061c448198560c040006121698000e080ac57000f1c803416fb24003809f9ac001276b260000c0b00180072028754004008013df29f67c803e0810ad70032c880540a66c0004208001bb14bc34803c08012c1001cac801c8aa7ac0174085d30b0001a48180492624001a90bc3000ea5406740018080616f006fdc803c2888bc002e08780070001088096,
  0x80064d002a8880fc080013d08b88081800848bef00008080300732e000420aecd4000a0920af3000018803c0800097b5a9d080547aaa380012044b7400aa2f7470001c0802b5501987880a2080bcd10025bc801208059750003308038027be00018080024b2507508064082a8450005b881b00800a9f277068807a03a654000a01b4800084080132d188cb8815808001f301c4d88004080014b0800373012541009c080153d001ff880362e194c005c08001750800377036d05004c03546c00120818af90000a8830c08041ab002c7081a4080aa57008c8880740801d39016ea0800a033384000e08086d7006f50803408048b90012488026308a44004208001b708006ad00a3b900ba080a5cb00599c80540836b9500005c80280805afd014fac80140800607021794802e08039fb0019c880f208029d70747a480b40c5156d000004801c080033700684c803c01bd1400200803f6500355480521c3278005a080cbd10002dc801e0b6718000e,
  0x802b3300111480ee08010bb281e6880ce05f5040054094a25700001c803407ec3c017c0805beb002884807e67ad6800580800469010ae88038047d0800b255335c004439763c00ac08003d104647c81f402b39c0250080031db0a33c819a01b3e800360e042c001008005db0de384804e08003cb0231f0802410b8e80090080074f02d1f880080a28c8003ab00c04003208028c1002060801e080452b00115c808e080199300994880480895c3f0000d8806c080011b2fa8a0831a0f5a5c0060081156f00277480dc0800f2961ce848008080c75700032c800a080006d04947080320801307000dc480060802ab9000e2080d8399a900018081459d0009408186187fb4014a285e2001660805fe300096c807451040c006408c4679000024801842de9c001208024bb028050803008f1f000840800eb70810d88072084e2ef00035480cc09ebd400b6080004311300082c4,
  0xab54c00da177fa00018080028d012a10801008005db1671f080300e3430000e1336c4000c035014005e7aa18000980fbd1000fc418798006a081f2e5000234827808006df939e3c801627b0b800064d77bc00360922bc300003080320800ffb01ab4c806403f8340012080015108003d101f0e1002a0800e9545b13c805c13a42c00a60f4308000e0b0974001036de5400907a1024002c087b4c300004481260530d8012008000e9a75af8812003b43800281979e8002c080016101322080a8080975b00055085520be01c0016080233500c90080300800287019260806608002233105cc80a8d2f084006008003970049bc80069d7508001a089594002808000ad01da24800c04f67400a8080c5ef00201c805c080089b01706c8024080307100d2c4802208ec94d000018808a031fec006e52c2b800180802ed3002308805a,
  0x800fb501823481bc0848d1500033c819a082e19f00096883be7b0174003e08ffcc700004081f0080101f1f85a0802a080098904824c800e083a0a900011080540804f8700252880060801183019dcc802e080001352cce08026a56f4c0016a745b8001402c74000168bdacc001e0804a5d0007988012080522701e8ac80da0340000048080153d000cd080d60806727011f04803c2bf31405a8080002b2b5d64c0463a2390002012e0b0002e38151c002a0800053033d80802608667db0001cc803a08001cd00a5c0800608044090004a48030082fccf0001bc821008001d324b27480debd23e80008080396b008db88036080047f15c0a4803070681400f00cd1fc00284e9e640002080010702351880100800b470028c8804e080295d0036cc80020864e800669b1e24002a08063f5000e18807808de9cb0000388252080042ddabd7481c80800bb900277c802e5b0c98004e0800151080017f00c12d00cc,
  0x80018d05d570800e080ec5d00082c8036056728000a75200400380833540042080b58d0020808058082db5300009080840800cb5003a98802c08003f102c1d0803605a7dc006a2db2b000080693e000781e8c90001e0fb024002e8e4f28005008167cf000268804608000b3080028315530500067b072000080377b000066a4a94003c0b4ff4002e0464d001fa02d71c042413ef84010201eb700104dc8b4800063ff874003008048470395ec8012080050b0075088004080007f080009d052fb10014080071f191f3880780639880030d509e8012008efea9000028800c0801c4f001b40801218185c009a138b2800540802287003540803e080102b0a328c8066677998001c029f4000540800a490057788012080094f10f6ec800c2d564c000608175eb002a30800e0801625002e1c801c0811bd50008c4802a04bfa80162,
  0x8011c321913880aa0800ab500245c805a07b74000a208001a3080028d0154c5005e0800b7b002640801812b73000320c8fd4002808227f50006fc806016bb1c0128080683900039480640a00d6b00000c828a3776f0006a089149500003c805c6364e40012080008908aac080ca0615b401d6099380001e0c4334004e083455b000118808404e1a0001608c69bf000054803817a2140034020a3c00500801e17043ebc80c40800df3019524813a0ba500001c067cc800c618152400680800a7b0d8c448016341c4000740801ec50380188072082e0a30003c480240801583000dac803c0802a010015f4805a08000c505f500805e1e87fc001a08041e70005f080340800949002028804808000c7080031d0b8c990036080018d14d6fc80380811731003154803a0800679008118804e615f6c012c8676e400f2936e500012080c7bb00526c85a4080260500117c807e080edf7004308803c,
  0x8005292c6484800610f6980072328d4c000c080004f44cfc480260e21c0003c0800cb9002a68803007a968001808004eb3015c880220814ea5001d64802a036060008c080eaad000488807cd01f70016208000c507db7480de080075103f1b0827608377930000b4800c0807087000684802436d80c00020802c81009740803c0823a650000c8803c080986f000410804608000fb08b7f4803e1ed178006408000716e1600801a080358f0011cc80060f994000307a1c20011e08000612ee68483620284e000120800f7f0dbebc80160834871000090803608a1da7000024803c0800cf1003d5c82300ad92400883d1b440008085f4a300002c839a080244300e4d88008300268001e081fdad0000f4800c38f4c4001c1b79ec000608001eb00c0908002a50f8c003408318a900005480020802629000ca0806c080f06700056880640800bcf01a940801e08000b508003cb033f9d0008080b9510006f48016,
  0x800f0701488080420801a2f003fcc80da0d89f8008e0c3354005a2f4bb8005a3e33dc00ce08004c7003818823a150be4039608018fd14cc48803c08004cd07c2b080280807771008f40801a080dd870041fc80060801efd013880805e04c0ec00540805e75020eec80e603acd001aa080a4c5001424800a0859b43000048807e0800dc702a7ec800e08002cf014650802801cf800030080042505aae0807a076dfc000412cf0c0006080042d1c8198801808009e30022f880143c0d400016b96d9c00300b415c0042045270000e01ef940006098338002e0804c1b0358a4801e0860100008023260002e0620dc007429fcd4003a080010f1b8aa8804a0803a4b00072482b8830d7c02dc080399b00062c824615fce0002e0824d3f00009c80320800305040760803c08202210009b8808819dfb800546a5a5000662862840048,
  0x24c00003605565c01041fb0f4005e0800bc3001830803206de64012a0801393200e68810804d5c801dc080a4ff0020308274088818021e0683bc00be080025154abf0802c0bb8e8007e06bd8c001c0801949001bb4803c236154002a08003b91e4d58800879580800220804ce70029348012080541300e6a0802c5d602800120cffa40082083460d000060802408153550000a880ae080286100188480260c3d7000540807d1b0002788018080c72d00068880f408c6a9900009080d424a118004e0803ec500476c82ec594da400660652680020080dd9b00600882f208001af009264806e0802c87001138802208005cf0082a4804408005a77271bc80824032d8000c0800175078360810a0800a8b09af3c808e0800737002c108098049880002408007270a8148801610000290ba05480364d44e0001a08001190e9f5c80220fdc080024080090704aa608030,
  0x800be1150594802a0220b0000c0803215002a788056095fcc0006026f8000360808eab0018f48010080121f2a05ac80c808001a3051aac804e0801dd70ef88880c608038d5000a3c80a8080187d000db480ca10ef780072080007f08000a7b0f0ad0054080005908002d71cf74d001a08005d1045068807208008e9007de480d81bdc84002208050ef0372c0806808032c9004390817808000470a7700808c25754802f808002dd0fd608804208304c003c0801e7107edbc80ec17645c001610000118f2008802a0802f0b0139bc801202cb80004408021c7009c6880486f5ac80034080163905d90080ec081ed630009888246080062b6ea7b4811e3568200024081f97b001488801a08036cd000e24807caed344008008036bb003adc8010080405d013044800225799800160800fa70015fc8038080756b0053e4802206d81800440802fb3096820806c34d5880034080473900d3e0802a080715100090c800828396c005e,
  0x800557002dcc80080801e010309bc80160803899000e70801e03111c000208001cd148330805e0817e5b00024c8020080051b08007bb00328d000c3ee00c00100db75c006e0808bfd003040803c055b98005a0800823032d44819c0801d5d02b05c828e0803e11009840803835d31000b40800eb915e4388036511d5c013c17b1dc0084497b74001218d3c800140805e730003708028b30a60000230db6400120a7828001699abfc00260800a7f03dcc080ca29766c000608016f7000ba080ae05702400800800a61c20d4480362081480094080925700bcd0832608983b100009480f607367803ac080139d0148e0808014fce000d00801fff00b4008012080028100bc4c8032080006b11e0e8801e0807807000254805e7edf8000200801c4b0019c08028163710002622a7640064080d12d001d7c8060cdb0fc00200800bc33d057c800a0816f370001688012,
  0x27e80800140801e710c3c408054080016701c2e8812a0800a3d09584483382805c4000a2bbe40004a08017b9008dec800a3fcd680096081f8cd0002ac802a20a468022a080b69b00464c8006080009d7ddea880040db1b00006b7a23c003208000ad080010d247841001e080060d08014c802a08004a900355080460800b8d001f8c80260803c71001bf881a408005150813d081ba080059500bb14800c0802fdd02910c8042080044f07ff80801e080038f006504804a60b750001831838000240800ffd0d1d38829a0800b99015a04819e08082b500041880040801ec70537c0800c0b92f80018b1c6a800c6205a0400e408009850601bc8012aa5e000024080013300f22880d2185ea4001808030a9000894801406ba2c0052039a08001e19b9b4001e080012500d0208032080007105684c80360800dd50023b0808208006cd0102e480e008031c3000efc815a202b1800684d5f88005e,
  0x806f65008d3480100818f9500249c8018080041b1b173480244a44140068c17204002a0804d2f00093880940829b39000390801813bde000324f239400782830c400841b4604000a01c0500380263590026208003050291e480c6080263f0b59208050d39e4000460800277080028704776d01582407c401680800b7b17b85c8010080025f04092c80a2080f421000870806253cf0c006407afc40048080017f1407e4802a0803805001da08002080eb6100244480060801237001270803a081d13b000144808608014cb000fd0805808002e3368b208008089dc270000d080780806a2b000260801e0808cad0004b48084085790b00006480a00801dc507d7e480621fbf68019e081c489000c7c802e080919d00eac0801e02ea94005408045490299ac804808030fd00101480300801d9513b54c814a08013d9000c78803808002570800337010fe900ac4348b0003e0fbf0c0078080258100e20c80520ca38000cc,
  0x347cb8008008002ef080036d01dbe900e808426dd000168801e39240c01ce088b2df000030800c086c58f0000d8807e08001df080045d01020d00500a0384005a0801da5039508803009e788900000880540820575000c20800c0805f2700f268803c08006cd00c5908586c2fd0c0020080a9390003348034080d0a3000144801423c59c00280f5dcc0048131e440036af1028002c080015b017db0802808002ef0d650080140a3ca8004801c5c80072080af57002aac808208011152744a08020080004308000e9050aa100300916c00004080ed2f001f988014066d1000342542c8001a082a025000c1c8030032264000c01ab1c000a0808a41009b288068062a6800ea081258d00133c8316080268300bb388374660070024c0ac8c8003608044bd04c8d48022080009d07e0d880188d7a58003c0803121014940801e09455e900000c806e0801087001ee8800a080074b071eec804453d7fc006c,
  0x803469001630801e0814cc900017c815c208864030408004cf02d12c8284080d09f0023748042165a58000a080017500f0b480444f14a4004812d61c0078080219500481c801608002a1060f60800608000ef012fb4802408003c70058ec8042045b2800020817591001d54807008004bd006d2c804e01e828007808004450f5ce880960837c4500036c80063ddee0001e080176300b1fc80de080678501afb8800808227a700006880cc08229130002c0800638e90c00f009b0cc007e0805deb00ab98801c0326a000ba0806283000954800c18b49c013e025278003e080521300aa3c801208538390000b880ae0801ea100507481c20802da9000ea8800c580000297f6d2c022080586d0053c4807203223800620800bb98cfa8c814a0800821012980844a080033b020aa480340806ffd00030c804e08001cf08005a700da29002408000530800133064f21000e0d8d3400220800a990782408006081951700147c809c080011904908c8042,
  0x8016130540848056080083304a420803403b1a8015208000bf08000ef7e1775007c307ca400500dc8740298030ccc003214f248001608006f106c17480480801f9900144c80442d2ecc003008321c000a0805003026df0805cd2d3180004080253d04e4b0800e1841cc00540808867003a1c8028080747b0003548008080305b00196480040802a5f02802c8036080062b0381488086db85ac004e03a6100210282970002a081a3bd000154817e02664006143cf3580010080550700154880060455c400780804bdf0007448032096e3c5000028802a26521c001c0800ddb004ca4800c08006472e7ed4802408003590b910c801a041f180004080024b08006d90082b1000e445414000a0240c0000c0802be709dc98801453ff000018080064915e090801008022750afc50800608001254b387c80a446a98400280a335c006208245b100041881c2349ffc008a,
  0x824c403900800cb3329dfc800c08031ff00aeb4800e0d1ff000220800dd301c53c80d4080aa4d003f7c80240800259b7ea1c8022080112d0147d8801a08001af2f2ccc805a080040900f910801e059eac00400804c930018cc80420800ffb0397b0800e42fac4001028f10400d40dbf640012080070900a25880120802d8908746c800414c51400b00814d31001b8c8072080058f01ba88824c0803cf1059f608534080033b308b28803c0808425006340807e08131390006948060500e040046080024b0371288008ac3a68004c270db0000650b674007e08000a305e4e8801201f31400840803cf7000a148018080035f014fc48018080083f0091d4800e16fae0001608de1c0086239338002e01d46c001402e2c40024082588b0001548028cc9ffc00085901a40016080080f0a07d08030089323500003081440800409051fa8808408013c30061e0821212c88c0118,
  0x80a373002094832c0802a9d002bb4802404c33c001808156f50000ac80420bcf7801ce0805125011134824c0804d6500fb9c803c197f0c0028080040700ec94800c80bd94004e081178b0002e8801a08002f5006f4c8036107fc8000a08028c1000e648014080acf100155c80280db7bc003c08582df0001d480a40ccaa3700000481360959757000030802602ff44002a08035330004d0804c080158f00268880fc080017b4309e0810408001df077b2880720808e2500d774805e080079f215f88822208000c108000f10a2115023030b44c006408000e5287a84808a0800dff0030d880440800745019eb0804e09ed44001e01e268002808016751b62e880ec84b1d00040029af000b6058ffc00041b95940012080571f005bc8808408000ef0147f0800818a0000042083c7610000c48018080008908003f109cecd006a29eea801bc2c8b0000140339b800120800d0111015c8012080006b14e2b081f6,
  0x2edaf000b420536800de0800d3f0c411c80804726ac00361373e000480803daf00f4f081180e4d2004ce0800df3043dac80ae02761800b6086418f000104800a080247f000ca8803208001c100fbcc801207b320003408013870c4248811c0801459001100802208003cb00c00c80360811489000150801a08058ab00128c80241cb08c0060c6f7b400400d74b4003608037d5000a0880020804f7b027ac4802a063ad000d81b51a000be0802ddf035904804a1ba63000b4080283d03fce8840203c374007c04839c02d879dc2c00520813c1b0026b88020080008911a86880ee2bee4c001e0800a8500c900803c08172030009788038098b180034080068303e85080080b8ca0004c0746880030100001f279a3880060dd46c0068080018d0205dc801c3623c401760a31af3000008805a2eb6c400760800595041dd88042104e14000c,
  0x83286700045c8012082102b0001b0803c080d98b0003d88042200d9c007208011d105ab10802608000a70703648012083aeef000040806a084d1f50001148006081c3910001e080180802405000bd0803608316a300006c806608057b502974880181a3c8800061caafc001e080040f008700801208002bd11471480900800b6f6fcabc80ec08b534014408046790008a4803a0803d3f00d81880c808049e7000b68801c08000ad12efa08036080abfb003114804e04756800d4080045d012ad08124085c7c50001988074080015d00bcc080be0839b2d0003fc81040a094c00a202b88800ee0e4d2c01ac0540dc00240214c400581a114400060801733195fc0804842699000780201c000120801337001d7c802a0800c2f0452b880d21656fc0170080142f002dd480220800b1107ae808008080004f08004c7077a11003408006fb002e38804e4726ec008008137f5000344801808123cb0000d4801208009ef001ce88094,
  0xd1cac0018080031d013944806c08006fb0097a480360800b89002a6080240800c070a7aa880500801337012cc881862da49c002208079010149288054083990d0001808006657eac005a163d40006e0800e215657ec8028080b435005cac8116065f78004813cf78017208005517b29f4816402caec00fc2ec66c002e080035508004a30047890072080df2b0023ac806c0801223195fb4801208051f5017b08801a43d284026a103c100010080312d0048f0800c5c9bf8000c080c3070012608014080034700e60880280801ef70016c8802603f67400640eb794003208002d706ea5080160227340048021f9c009608086b7003888810a0832c3b00026c809608000a306a3d882c40801475017500828e01b7040034080702700237c807e284880000e9ee9ac001c4f098c0012084c421000168802a080219503750c804e080005342376880320800bdd009d9480283dc14c0018,
  0x4996ec00140801763000bfc80463837a800560800191012a64815a0800d213832f8812219e3ec00060800757001ec88034080366b00171080321e6e9c01720800773006168804e080894d00e7cc85ee080006d2a8070800e0803e090003c4801c080009d039fe4800c080746b0020c48012080001108005e711fee10014081d85700039880520800b570188dc80260800251bb5e68803a0801a2d00b73c8002080e761001f908018455aa00036087a52500004c801008697c002c080892300064c800c0801d410d645c803c080040f07158480a2c03d880070072348019a61679c0060080377f0373348124080149903d6ec80bc08df84d000014800c03670c003a1060f80036172eb4006e080074f01a080807c95df78003e080115f3d3dbc829208000e3012978810a02b8c401680800d4f001c5480100f1c5c01340801a1713f15c8078082a70f000094803c08001c9044a74802e04add8001808001b100b9b8805a,
  0x642b70000c08042cb013a2880267c3fe4008208000c501498880aa0a114400160800049034c9880b408256b500024081f2bd1f8c009008011f500b5ec818c01f4640336080076100298882d0080064704d17880480803611028038805045e7b8000a0854329000234800805656c0042a4f540005a0bed9c0022534528000c18b670003808086a50139c08012080018d00aabc8072028778001208126f700062c8016ace8b8001e7853dc00a80644c400080801d9901a32c800608003fb00484081142aca8802dc08037a9000860809c83b718001808040f7001148846208004bd02a07c802407222c00042437d400d8080299b031ca48020080119b003104803408006bb002f4c8038051a0400280800e2f00891c8036d150e0004205b3ec0062080c145002a688040080e819000108802a080632f019eb48074080ecbf000d84800a080267b0077888066,
  0x7452e0000c02c5e80012b8204c003c6bd224001608006c5010bc081080450f000c80810b250013a08054080004747ad1883a808003b9013048811408009ef002480823e080263b00c41481461858d8000608002a5032a6480280801db705f064803257c808001c0803a6d01728080660800a7b0b01e4800e080f86f000e68800a080103925421480d80800191080021d02001d009605f5c80036080045500c744802408000490724d4802a06fd20003c1db09800380800d79028a088006080dff300011c80ea08001b1c9a98880100800c910405a8808008b15630000b8815c215c0005ee08004ff005e0c817407d794001c080440b00ae3c80060200e8008a0816b3b001d648026035408001c820ce0002c08001370c11f8801e13b584007608008e900d7a0806208008dd3e08c480702571b4001208003fb03ea18800c08012d100f000802c080163d0704988006080023300eca4801608003b300ae908030,
  0x80b40d001850800c96f028000a08017e90f4254801406d4d400160c033000842936b8004a2d7984008408009f7001d9c827a03e598002608004556ed54480160803d3700d32083445dfd18015c08bd7b5000020803638f56c000c3be484002e08184490012c08008085316100011080accc373800502e457800fc7be740012003200000281563f0005a080574700146480180eac24000e0883d00004080086922ccf880661d9ea4001807d904001e08040b70014d0800c080012505845880480961a790000188006080035b0d0dac800e0800029080006d3daaa100480896f0003c20aa7800be0800c5f0432e481080802e9300066c846a9c0a8800401262e801c80801d7b0cf94880902f0bf8002a08012b303bae48068b0f044008e080094f00a1b8802a0809ab70005ac8014ceaf14004e1ee4700028201a200020,
  0x177df0007008036ad0278d080780c1d400014080028d020198801e039f44001e7991e00034c89d18009e088a2c0018056924002e08003fd745ef0805010a590000a158cf4002c0800223011c448012becac0003a08070ab00279c801249cd5800fe097951b00002c81d24865580032738d64004673edc8000679e774007208000c10127388098081799f0012e88028082a280044080366d00a060802208005e700404480141956dc00127845100028466a40003603e9340038080044300fd84803a0ea4b000c8080d387005360841a02990c01cc080538f00101480b608043570005788046585b4c00142a2b64008208000530800061213091014a3db15c01162a45b0000a08172bb0001148072080017b29cec8803c0a6140009c08018eb014b38800e080041b01bdcc80120805ae5002fa88030711478003c,
  0x306b780004082033b000120801e08000bf080011b0380ad001207de80005c080023b012b68801808008ad006628807c40fda0000c01c8a8001e080085f07aa3c800e0800a81002810800408003fb027af8801a080045d0156ac80340f0e4c01ee080d04b0049f08006134534001c50f9ac005c0800a93002044801c42191400561439f00018041da0003c080307d016348800408f3913000060805008007f700688080120800089161a5c834275a38800f0080134300245880604b3e08003c01edc0009493eef800fe2bcbec005a08012310fd9d88052091d305000024801808e6ba3000054805a02352000503ba8c000100800e710254a08006d8543c00301a301c00543c72e4001a08007eb1be128801e080ba61001a3c806603bfb000166ef8bc01500800e6b080c4c81140807f8700735c80e40800257080075500617504ee2cb8580012081c98d00113c8042,
  0x81b9eb0014708002096f05500002c8024048134002208015250053a080620e1b6c004c38ef44015e080011b02bad8802eda5914000e0896ef5000070804806d240007c08123d90001f880960801709022dc480500800119013834804e0801da50160a0803a742d0400200802d6500155c800608000b308002331a0321006a032ae400321cc7480060071bd8004e23a19402d6080224f0174a0830c787a3800761a81040096093d339000030801a0980d5500001c8088080007f08002950305f5001808001f307578c801821d6a4003808034690026ec80a208021e512734880a00840969000168802624e684004614d6c0005c0804e37001dd88054080096b064e20802808069df0010508072624144002a089987d000078805a080efdb0005dc803c0800161034b0c801e0800727004290802c0801e2b00869880ba080202701690486940801ce10092ac80aa0512f8001c0800c0b00add0803c048d980008,
  0x80f2db003f30807e083de3d00009c803808035a101a29c8006298f88008208010b100434480301ba1dc000e0800fad4f3b08810e51229c005a080049d004048806a097b5df00000c809c080013723b56c802c080099b00bf84802a080a511001c708012bb87ac008e1df01000322124c400c608025cd018860802e32e9bc011c0816417002dec850e0efa90005c08455e30000e8800a082de530000cc800e412e58000a0815a510001d4809608ea77f0000188006080be7f0049bc80180801e8f035574803e01e73000940801ae3000888801a164b9c009a138840005c08085a90031d8801209911c004808001610b73a4800c01e88c00160800acf0d97d0800608001f30112ec800802b684007e08024d9000e188196638184033c70482c025802b92c00eab9601000420a095c001408020ef05c17480180e9914002a0801e13001ee080541cb3c80004,
  0x80366d008b5c801a533060000601e934000a437580001850e2f000200800d79006e50811829f22001267d0c64011c150ac402be0d6060004808020b900157080586523e00002756f2c024c2826ac014a08002f540a47080a80801237289a2080060845e9f00038c803604b3380064080413f002820801a10b7cc0060062c14000c0800989003f8c803a5d24600080210860000a103fa400660800fe904038080a8080049301629080180800011080001738d90100060801cf3014fc4803c09f8dc00488247cc0008081016b00109480280800b511aa9e48042080061701f9f8803c041e500186175e9c006008001b1514b54800c0b17a40066085a641000060866e080064770abac80300321bc005201a400000e0948f5500001c804c08022a301773c800c0810a2d000414805c09471fd00002c801e02bdc000540bfc680004,
  0x8000530da5c0801e080dcd3005dac8018d11a3400424675d000220800cf11ce2dc804204495800085b54d8002890eda8002c054250002a08090c5003a64810e08008c372712080880813df90000f080c2080152b003db4824a08000b5080018d0d4b99017c021ac001ae31716c000e080008308000e3423fe9001c08000e501ccb080500800a8b28c4f0807e01af8c000a080003d0d392080b008006651dff008022269d240020080075700597481b605e5d00070080420700627080260804aed00c7dc80a008019450210e48024080036d00717c809c08001cd02126480080800233007744804608021fb050088803608006cd08f0f480b00823cf90002fc80365b0df0004c0800f25003d988182033e9c014a15e66001c66c435c005c2ca25400220804d5100d3c8805aceb164003803221c00280805471027e3480960807057000528810e080017f572a248054080032905d0b4801406e6b4001c,
  0x810dff000c1480241188f40190080008308001b7023bed00ea08001371edf68815607c68c002ad99968029c08061e1009ce0802208024dd003024802cc2568400220800bb90b1f0080301edb60000813e370007e0803bb7007d548054089655d0000bc800609d960004002fca00446023a2c00580800745007f4480080f50bc00366fe13800ac08000b3035e5080542ea32800028aa1ec0054080029501e3bc801808017f30269248016100002b05bc2080541af89800240220b0005a0800f6b1d741480b40800fa70950c480da029920002808002e300edf081b22e1a34001c082cac500056480320800061080016f044891018a0a1ce6900000c8204080c839000bf4818008038c504887c80388e349c001e2fcb28005a1a485c005426ce7c00b89ba5f4000e19d5a000664e8bdc00243793e4006401b1d4004e0801f4b00073880d4,
  0x462b00024cfe0c800302dfd280006080042d0652cc801e0802c17005e008016080013713b21c800c08111970009cc807e69f9c0004a080013d080018d015d3d0006143920000c023bb8000a080079d04815c8018050b8c000603d158003c026340004a08024b502ab5480c408005bf0033cc8008080c551000e3c8016039be8000e0bab9bf00000480c644ca400114080755f011ea8804c0801c450bb6808086080471700064c81c208011c5006d30802a3d00cc00820800d4f0f6978804808004fd06c97881400829fe9000958854408000d308001a322fb010036063144001808069d300078c803608008c3004bd880241bc2d0001433693800103740280026080625f00083c804c1bd65c001801dd24000257d3900028352e00003c100006d0476e880561e466400a2080024b0255e8812c0a6c40004e0912bc001e2dad4800046bd1200086,
  0x807f4b0079d480c602c1300030328c50005a20a774006e01c7000004080044f037c38801427329000766d542c00241cbbac003201f8e8011e07176c000819514c004e080187f09097080700802c690021f0809808001398ae84081f203fac402b87c1d1c027c0f4e2c00a614c7d80072a4f91c001208062d5014160806c0812eb3000d9880320804b0d00215c8018088a1a300002c800608002ef08003cb023cf90004080050905d72080300800b6f0834c0801e080887b00039c80200801613003064805e5b51980014a2452000240bf48800280801b4f0c92b880ae0800a9f0059348050032f2c00662e6d00007208a3fd500004480ee06204000600b1180000c080122b009ee88012080008b0f3ec480063657a8002c2a9ca000180803857033fd0806a0800bcb001f14809602a690065a5dbcdc006008017b321bde48026,
  0xb5c18005e080254b03a6bc802a0800347196f08803c08000b303c2a080542b34e800320d7d8c001808054410148e4800c08018710024ec8004080052f223c14802401bc6c00080801f9103022c803408ae59f00005480500818d090014cc829a0801f39005870843205623c01480812f9b000dec8006020010000c07717800b60804db300bc54808803656400360b46f00038080188f1c7e40803408148a3000348803e08001b108002a101024d000a44c778006039d30800b41c5060000c109398001e199614002a08009fd72dcc8804e08008dd010914800c08011830189b4803808116590027d4800605ef2800300a4e9d700000882e20e4c8c03a20802b270033e0808a97d05c008e2c32b00008080184d0087e0803602cf44001c08001c100c15c80300933b7100000c80240800a21001f8c804208001510388b08018080049d010020806c029e68000c023fd0005a,
  0x80295d0064e4806a0800bcb16bd2081ca1a61dc003c0808fb700664c800c0305cc006c15e9bc008a08006a1afe1f0801608009070022bc8006068a78000c08001d30800287008701005a080010108001fd01d7cd00360800a9f01d0a080c6081c0fd00045c800c02ce440030080514900050480300804997000924805a098aa803980803e1d002878812a080991f00d5248104148bac000408013d90093248038086e44900007c8234080033b4dedb4808a1be158005a080eec900076c805e0801d9f001038801209cc92d00000c802002dc7c000408040db00309c802a080279d0125e8808408c1f00014092b18005841ce680012080103f00815480660800265186ac8804801def8003c0deb40001401fb38010008003c7009528801a4390e4009a0847a17000150801e0263340158089a3a50000bc83cc031a5c020e040fb0003e08016e10bfee4802e08005f345106880c00354a80008,
  0x80240500637880060800fa30945e4807e08016af063120803234ace400284394ac0120028dc4000228fa68000401f7a000022bf0fc007c0810efb00015c80081a7acc001c0801613023eec80626da138000a0801feb00aa1c80060bb098001429b6d00006a2e02c0082080015d04d1c080143a8bf800ae01d38c018a080539901702882ea0805d3d0021ec80b43e7cc403420816a5f000478815a08002ef0b3e2c8032255a7000100e97f00002082a331000cac807608430090003c0801408004b100dc78805207f4ac000c02111400540800607003dec8078100003b30015c8036082458002602e964000c080227f00068c800602b65800160bdd440036241c50003c0800083032e68801a08003010d59bc803608005ab7274f8842c08001df442a20805a08c4c2d000074806608000c50800655018761006ca4fa0801200b27c8008a,
  0x58f48002c80552f0010404e6680124531360000608111400860bbd18001e213b74002208002395c9538801a080c57500093480723fd2d0000608853d30000ec805e08000ef080016f02692900140800745010700801e0806df700112c805208000df459a2081d0243e80005e9818c4000e450ab8002a2582a400a002bb6c00502413240004087585300009c803608001b10800407026101003c9fccd800300800f5b0027d884ee8185540058080009706363c81ec085e7b100008480320818ebf0015208070081d965000180803267a5cc0018080364f042494801e0805c2902651080100816baf002af08032090cd8900001c8030080cea500022480ac08003df0372848032459e50004e08000e9080019909ae95013c1a41bc003e1f0180000408004fd003d38801e08153e5000aa4801a08005b3010658801c0800a8b0c1dd0809808004eb46df208018044d70006c08016bd00186886b8,
  0x800065080029302ae1d003608013490029a0801a6fe73400423344d800cc0800abd65bdb0802e0800647058b9c816808000df02e7348014080163d0071d480166d6a1000260806c2b00a1a48030026dd400dc1637f400d8080b3a50002c4801a05af28003c080357d08633080221fd3f4001408000c508001b7117ebd007839aebc00a865a8440006080827b000ef8801874f5d8001e086516100013c80121d4d18006c08792a10000d08082106c1403b0080088301003c81c836212c00960800f290010d0803608020650081d4800c080003b5daae480040821ab500129c801808004fd01b5c480240830bb10009b4805007c78c0004083e0770001bc803c08010e72ea91c80780800949027564803e2bf580000404cfc8004a08101330020248042080a6910009a08028045f3000480800c0b32a78080ae080b1bf000dec806838b4ec000c080d8670009c4807008122f900243c81fa081351d0001288174,
  0x9d409700001481cc0800dc700245480a401a35401840800301008844803cc27e340030086497300021c801e8ba1f0002608048cd01f12c805e1ed39800bc7360900016c12ef400422018a0002002f26000300802905003e0081786cb5500272061abc007808024050033f480908011f400460e5ad00096080ac0900024c80140bad317000004806a28ed08002c0800101036a3080780b1560018408001912bdc58807e06decc000e41a400004c03c58800145a07c000460345fc000608007bb019ab880140813d050029808136080ee7b00015c81b20232f002e8cee3a000660801f97001dfc8022048ff0000c1150f8006ec6a4e4004008000bf0dbe94808a08f25bd00001880140212e000dc080047f0894d880120801a1100486c831e36da28001808001bb00e5f88024080067933465080b601c55c016c,
  0x19ecb001800f55d0023228e99c00060806f61012660800c080d5970012d8806203a4bc00b4080c1bd000dac80220800cb500628880600803263016e18827e08001df00a52c80a20d7e88003c6630a0001c08089ff0003a88020dd60a80018080089f00a49880103d6b48003c215ca000120805e57005d9c8038028e8c01ae081264100033080a801dca000c00800e95005a60805a026d9c007e081c26d0000f0804e08012df00879c801a4e8ce0003c51bf98004208173b10006f480220829f99000a20811408007790986e8811608a92c5000044815607f4e0000c08003cb154da8803a080074b043134809008012c10795b4803c46fbfc002408aa5c002a08001c989b26081a0080029303e660803c051f08031c16a5b00044080013303d5f8801c083048d000690800c080023b006df880020825c2d00013480b2081fa5d0001b0810a50ce0c00040655440044,
  0x802753004ecc8324080066503261c80840bd03c00d808018d916ce848032129710001c08000e301aaa880480800815363378800802117800240800a634408708012080ded1000494801c0bae640030080033b3d8ef4802408001eb08005270097d500080800f29000ed480240808b5700052c8042af55b000820be38c000608000354691a080e00800209046420804e0804e9b000544804e042c9800fa0590c40194591a6c03ca5ace5800e0b57198002819702800026bf33c00660e81a8004e080103902bf8483229f5dd8001e08151db0001bc806e0800aa9378fe0803439abd8001a1e268400160671e8001a0803b5f016b2c80042ac774003e0813ecb0011e0801e0802e1f000bec80280800c830015e480360807a11013788803c082738900015080200800599012110803021037000dc0844ec90001088014153850006a4072ec0018081097f000c9c824e,
  0x8064f7005e2c803c095cd7300000c800608174c5000828802a3ec5740134100994002e080f0cb002370800e0809401000284800408002c50800751006295003e0801c990008b0802408633e500002880fc08003550492708030080029529aa90803c0807cf7000e3880460857a4b0001a4801e080010d022a10805c036c980012080114700166c80f4d8fa8c000e08000ef07b73080ac085d655000168800e65e61c01480816fa5000144824c10712400441a0854000c7acdbc00aeadda7801f07538e800c005c0e800068b3854005408003370c584480d4080b07d0001dc824a0a5708007208003050a6bfc80065034a800260802263004f0c800c0800581080095f002a1d005214c070007408001cf013508807204d7040064080295d033c54801417e1cc0012086001f000050801e0813c9100123480644eda04004463c2a400640813969001b54806e0800c83093e60804804ea7003be,
  0x59304001a080079d00cd7080400e2e9000300801d53001ef0800e080098500313c809c20dc94003c4bfcbc000a08083ff000690800cd0ee28003c08021590015c082d8080061f198110801e3b2a2c000a080017507b0c08044083d67f000238807e08a3bc0004081359b00158480420804f6300123080860814bd300145482fa041d7000724a44fc0004080010d06fb7c803e482e48003a0804e350002dc801ec7abf8010a08068c5002ac480b8083763700011481c408006a10032b48018181e64007c0c6744001895021400120801079003b108018040f2000241ed458002a08005bf01f97480140804115001c9c802e0841e8100054080f20801337002ecc800c1669f4000a0d1c70015c7150980008058f8800be2a17940006080170f0199208018a69710000e4ca9ec00f00802b9701dfb4802e08006070beff8843a027a2400ac,
  0x2274e800a60805243002244807e02427001100827f0002e0811a4d001fec80ce3c1e6800d29bddfc019ea2e7380588080b6e10076d880060821fb300058c8034083c1cf0002f480120800119092c70800c1d13a8000c0815c1900054080360819d170006248090080c9df000c9c804808004c100a68c802c51ef740036a806a0002a05b3f40010080028704c3ec80082dec9c00640f7ca4000e084392d0000e88028080033505a318808a08100b500164480aa080099b00fdc0801c471bb8000e03656c000a08002830080888030ca672800fc027480022e08024bb0060cc812205582000180800737003e5080400800fe9000e70805a05b8b400604fac1c050086f6bc001201c8f8004c0cd200003208007edb2daac8010a8ea0c003209cd305000008800410599000560575540024080094900f4c4801e10df60008e,
  0x800151036a0c804008036d1000ad4806e0810c4b00323080240839bd7000388879e0247b40004080007f086784800c080058f07d85c80120800515030618800c28000038987d080484c24e0000c08003c7080041900ece900360cc33c0006080132d05b29080301ba1d00026081754005e312be8006c080008b05ba7080140803bb700533880a60800b3f061f2c809802e61c002808002cf0052448030080e4af001cec8014081d8eb0007dc80340800e57006234804402eb64000c01a4dc00a27edb88003c08042dd02a770822601eedc000c23bd6400260802239008c20801601ddb4018e0373b802e60312b401e81c534c000a08e932f000048801acd0594007e08028df003128805a01ccfc00100800649160f4480620800647107560806608001eb00959c801627fa98004e0801df90b0004804809619ef00002480260800dbd225290800c194198001c080230b0041a08044,
  0x70ab4000940800167080035f04258902b437bb900046046a7c006008007090315248050080009d0210ac844a08010bb0025f0800c1a894800340b895000120fd944001e01ae50005c0805c39005f3880a2081073f0002fc800a32d6c0003008006f10a9e608030080006d080009d066a81001208005270392348018094cbc000608043cf007920800e07d2dc000a0e2a700020c438b0005a0939f5100002c821601ebf003040801541063df880120825519000d2c8024080374902474480060820fbd0000f0807201cfec00080800fb30b99a480286a92fc002016e59c00120bf3c8003408ae400054080048b50ac78800c080024101068083d2080c8f90002ac803208005db002c0880040818c7d000750803c08002c542adb880380207f80100080485b002ad8801a082f55b00049c803416f0a40044080187126f2b4809a0801d39043a70804a2ac8ec009c495c94003c,
  0x80055d0641e4806c04c984000c09d962700001c84c21ec290012a080018500c2c4801e080010d034da0804a080e97b002a2c801c06002400060800bc3017f2880380caad8004e080011b03319c807008002f53b099480b0083f5ff0001cc801c02ee540002080decd000640801c077b68001a562c84004008004452108948048347e5c006808023ad001754808a119e6000600893583000020801014b5000018045cf0003c06dc3800c00802bfd005f288278034318010e2242940154082b00100036c802a0817500086b1bf3c04780801bf704a184803803acf400660801367005348801c08005d1004b60803e062084002a0801f9d00d5508048080010d08001c112a0010010023460002a302b44002003fc44001e3efe700024082cec7000578805e080015b1cebdc8006080087101c2008036cb724c001a652de00016526644007a,
  0x80008323a410802a0800a810242b480065d0fd00040080035900c8d080660305c40014077d7c0396080023b00bff08088080036d2695e0805a05eb0c00241f3eb4002c08020630010948096080bcf300022080842515e8001c06b160002a08004cf064bcc800803b5dc006408328c100024c800208514c1000050802808010210268e0808408f856900004880325a343c00060630c8009a080045d22dfc48140602b6400d0029f7c00260801fe71246588004986580001a67cf9c041e01adf0039e19824400ca080000b15c0c080120801669140e5c801a02ec5800424f0844001808018f500c604800401eda4002408058c100282c8032081db150000808024045218001c0804e91002400800c2406a8003e086294b00004c80882c52fc005c08003ad797b248034080064988bf848024bd3804004810fa7c008c32c6fc0054,
  0x22d2802e217102400d2080011900f5a0801408008f5009b78801c080010d1306808002a0558c0064080003b32795480080800f9500c764801e08001151afff88004080026500bb2080200895b210000208024081770100246880181581b8002802ab58001a0efd44003013f29400962ed82800166939e4002a08012730283088066080263502436c8078086fa3d000024806208000b508000fb077e590024080770009c08001191bd01882400803635000b18813e08018b90035bc804c08002ab015354807e080059f110e6880620802d1f005da4811e083f23f00013880f00809bc5004ab88146402af4004608002ef01b030807a1b3fbc00a008001374c7eec80084647f400280800209036b64805c0804453007b2c80485fffd4000a5a08a000b49b45b800360800e2700129c803605df6000380800503003550806401b498008408008bd119d60800208062fb000b3c837c080d9a50051e4801a,
  0x31f0c004635eab8004e37fc4400440803f9102e18c802e0f5f88002c09ba0d9000010803408dd3800bc080025102f2f08318d449a003f606014c013e128878004c0801c8117e4a0806021ea60002cd83338004c0873f0001e1f7484001e08110b1000198800e27e6b4002a36a2b8000a98e20c006609a9f8002a08085870001d4804e8ed3b8000801b1e80030081ad8900102880040d2fc0000ca9e528003208a213d00002c806a08000131eaf50c03008008db004c5080960804603006204800e84cce800460816bdf000114800c02d81c00060800cbb00f708804ec3cb6400480806fa30031ec801e701610000e080035b3da7f4804c02bb24001e1cfd4000a8080f0770008d080367e13bc00024dbb8000c4cd5ac800a870774802280b6f580110d10e7802f8,
  0x579cf0002c0808ac7005188807008284870004c8800808006b91ee33880ac0207300012292d6400260824a330000a0801c0ed978003883250800be080003b08005ab04b8dd005a08f17800fe048fd4007001ed5c000e080031300499080060802975079f0480c0032edc00780253c4006c08314030005b480184d9fb4001c4e6e9400262e9e88003c088b46300005081f80809a8b0009e080220860e93000174808408008151471d4808008007d306036480a2080003b122870800a08a97ff00003c804a5179280090340438005e40689c001209ae48006e6eeaec0184080268f095604838608015250097b881241d2530000c0800a750133c880180800e5d1764d8805a08004cf0568a480367095d80050080445900312880704d743800380802333001e288012080023301157c801e0800b65019388800c08217d9000460801c08999970000a8800e08019b5008e4c803c,
  0x116ff4005a08005d10033f080202923f0002e080952700021c8030083aae1000084803c080095f008acc801a0800f675e89c880300826527000da8800603c9bc002e3b766000ec0800449005de88090093388002e08a714007a08002ef070f48800c08010f11a87c0806c0800427687b48803408008a500d380803808004693b6ff0835e0813f070000fc818e0800dff037898806608101f50002248034080899b0009cc808c408d6c00fa0491e8007e080c9790005dc81c20801f9d001e7880440802ea5014ed0801e03185c00065962d80004100003b8c3fa080780800409009cf0800208130ff0041b4801c1abeb4002008002810071d4802a08015112ba960803a08004a300f6cc80020803e23002d5880160804705000a2c800e080b16500c860800c0bf4c8000c0830c7f00067080241bc868007281e28400600821b450000ec85c80c2064016208002a12cb0b08032081490f000a4c802808068e1001adc8006,
  0x322184006c30d19c00f40b739c013e100001372c2e880e4080008302082082dc02884800082f09f80036097abc005a084a72f000148806008018770026f8802a54194c000cc9d3fc001008149c500023480240801bef070e3c8014080022d080033b034d9d002e08000354fae20804412e7b80040082ce870001088008080009508000c74fddc9002a0844ab900007c80607ac8c40096244ee800c40801a6b011b80807e093594026c080999500213480c008006d9003af480960851aab00010081d8092ba8f00003080440807e7d0023f88010095118005004b698001e14f39c002802b2fc003803332c001e0800c2510a2f0800abc696400428e465800d2080019108001b102790d0096174af800840801a7d00b76085422bbdb400060a3308300001080a604770c0002085d22f000080802a03020c004c02100c009e08023e3086cc8807008006c51070e8811a,
  0x3ad8800440809043000230803a88308c002c0800af10642f4800a0802e2500c39080122da17c005008355b700008c80042ea73c0018080847700b76c804a08004a30037c0820e0826b6d00006c82aec01588009c08179fb000230801e08047dd006be4801c080097168e79480e0080c509000e3c800a08001f3080033d00a1290032c658dc0094081306d0004ec801e08003b300ac8080c602289c00020800bcf0086b0801608005abcb4ce480020800f6b0013c0806a086b1c10000b480cc08036610011ac80061ac2c8006808001cf02d3c882e20803509007304808408034c900099480880801ecb0a323c80b47d72c4001e08006fd097f68802008272990000888010080d56700040880360801ce100e1e48024080772d00ee2c801e086928003c080008908004eb01af11000e2d9b44000a080120d003f00813204d70c00ba080c0d30020b88012080363b001f44806208002ef0260c082200800a9901d400807808015cd000ed0801a0800cc700922c803c,
  0x800a13006cc081da0804d83000ccc806e022f7000900240d002940806647002368813013b0a800b47c8a20032a059d3c000850c594000a1115e8004a080522700091c805e08013870050b88020d18d78004049c27800065b58c4000208035dd0316488006b2cdbc006a08005d1006fa8800e1ebf4400420850a0700029880100801511070878800e02390c001e08003050a139080120800e3b008f3c803a030f4800440803463001970806608002593fd1e4807c06f3fc01020801e25002a4882280807271000378815e039b240012097a98001e02beec004e08003770164e080c008001850dbda08222131c2c023a67821800400803e1d0030a8800603f6b4003227e79800220800d3d33369c808a080222104aa60801e080bf710010a4805001c354006650bbc80034b4fab0004a01f724038e08001df08002f905c5210054,
  0xb37180006c54f5280006081059d00081c801e08024df001f20800608043270013ec80900c7af40054120c54005404e51c001a25ff1000d808003014e400081127bbf34003c078354007208000ad08000f1089b81000c544158000e38d53c00645b0fec000e083dc2b0003288060080139f002d0882aa8e5ef4039c08001fd00aaac808c6019840006055d98000c08072e300be608012080073733cebc801c0800db700180c803c0803c85018b7c80cc59a69c0042080f937000930800c080007f08004a90306d9004a73ab84004e085df31000098800608002830060c4806608017f50638308016d2a3bc01560644b801760802a6b0060d480288c541c000e074de0003408116590001088008021bf8001c59d3f00018100002906bf40804a83378c000c8cce540048700ce4001e02a808002a0805125000fd480b2080008b07be7080a8,
  0x89b521000084800608002514a1348822a156784051c08024d70029fc80283e9de4006208000a71396d881021c4ac40070080033500981c800808011a10745e4807008004d5074ff480120868e15000030801e080f64000e6c420800dc080ec69000240803c03445800121b21b40084080041b0207cc800c08011d70334a480425ed58000320821acd001234800a1d9868003e0290fc00060fa180004c08247a3000378808685fc4c001008016550eb0a4800e081a5af0000e080b808084650009f0802608005b35a6694803a08016451abf508006080159100d6a480f608005f35c52d8808c08007ed0e70e0816c03196800fe076a54023a08013370044f88108080085d1bf298820ad9b61c001c679fec00f21b3c98001c08000e90463e0807a0801b4101c8dc809a05f718003c99d500000e08133630013ac800a040b90005a512d6c003e0800e8f000fe08010,
  0x80790100311882223c196c005e080017b00ea188006637d04005608011a73b49808022081b42b00042c804e022860000808021731065d0800a0801e1300524480120800709025c6880fc08000950800665033ae1000c0d6488005608018370b92348004081d8570000848014caf0840010080268300f15c80ba080358106919882182e5428000a080591b003534800208003fd2dceb080760818a310000b480900f2574018e09023801200800935001928814208008510674c4802a0808a4f00db3080300800223007fb0802409b68800d408007c3177a0080160801307003114806cc2b80c00c226696800c40800779ca6a7080e635e4cc00720800c3100854080580801039003990805608143c900025c80f60808f8d000518818a08013c3003234800208080030003208016080013703272480146242cc01d8080f827000174801209f2aeb000018802004cd68001c0800115080011b04aac1000c0805a2f011a78802c2b85f0002e,
  0x709a4001208000950753c0803c080014b05b7588014121be0002a080040f0704a480040800f9500438c806e04386801481fbfd800ba48f9fc000608012bf003438800e080d2a30054348042231cf8002e045aec00320800c5b014668801e417a1c0036080113901c010805436f1480042076a240012080fd0d00100080760800841056f7c80480800133d971fc840e0c67c8012001a9e8000e0dc624005aa96fe80070685f68008c42fe20006a080004980a78c80620800eb1022b68801ea4fd8c002a01f2e800040cdb30007808000ad080018d0acec14080080010d03ddc082f808730330001b0800802044000480803925010b1080280310e0005008003710da9c08016035d84001808007db020c04803e0800be9002828804e080568900659c80425aa88800101003380014080c8290039808040840900001ad7d73c044a,
  0x813b1d00012c80f2962c1800d2045884003427b3c400300801eef009fb48030055e9c016a40e3c8000c08050ef000ee0803aae08ac000c0800259127e8480180800d7902627480ae08342130005888098049a68002ec539c40050080195101d164812608002cf03c2f083520814953001c1480560800cf11336c080360801e2f006cec804e0408980064080015b0a791080740808e8d000b78810e09b852100001c8144aa686c00640809e530061ec801408006fd07e59c81720800dab03771080200801e2501ccd080220804b0b00426c800c0800a3d0c8eec80261edcd8002e08028030011dc80180800dff004cbc80380fc76c009a08003ad024c1880204db138003408014d5039a50800808001f70e63c080044fb5b80036c4ea5c00ba08001cf080055701d9b900a80801d3901243880d208000b303141c82727a5a0003b80800167114f908054080ff7f0016c8801e93aac40014080085f1087b48010,
  0x804783003668803604e43c0004082ede100006c80e60803ab7008b1880480803a5b003a28804602eaac004e1bb0a000741b5ab8001046c998003808000c108000c5bec3790016080061f0098f4806608018c70143108042080166d001a04804a080548f00cef880b80202c8000608004cd00321c80bc08007cd189344803c0800a930cff4c801c080dd5f0004ec801208009f5001dd080f60280a403d80800acf0213848002ce08100046080013903b39480020800b1b001de080660800611003914807e20ab9800ee080413b0007ec83d814b2e4000208004bd01d4b880240a3c00000a20d92400360801867011e80800e080065302a82c80640814f39000414800e081ff1b00008080240867141000038804801e2f8001e266c540016c7be40000208027d101a2cc8030080ca3900095c805a0502d80150514d0800702e8fd802ba08211190000f4821c08036bb0024ec81560804e670154f0800a,
  0x2f3dc003c0815263000b7c801e22e5e8002a07d97c005c08265cd000094819e092fb001240801003035688806e080033b0355ac800c08009550c5654804c115074000e080aae900016080280c77d0013210029c013a01b0c80016080285108fb2c80620a793800ac2668b0009c0d0bd8038c0800a9f066320802497e058001e080f0d3000bec803c12fc4400220800bf5037ce080064744a4001a08019990173e08018080730300053080d2096796500002c80460849141000480804208cd23100003c80120801c4f01177880ba080ce2f00246c8060080dfc3000744815e8c60680052081b2ed001434805c6aedcc0076080003508000590434a1001408002a11dc008801c08007573708c080fe71557c01ae19fdb804740800185787b008054b1b32800981010a8000c6896f0001c0800025080004718ce29003228db4c0012030eb0007e08c50cf00001c801e,
  0x1e37400044343ac000c0801d2300672c8038823bec0070057b04001408016e50179b4805208003f101aad88078159d380032080f293000b3c8018123574004808012410021d4801e0884c800480807d3f0001e883de0801549002a14808a08020a10126388534080082902d59080480801f7504bac0805e03bbd4000228e88000280801d63005550801208046c9002214800617dc000018080151f0a7f10801889a72000201ee4e0009a077694001869489c00b4336a14003c095f4a300000c800624de9000321215dc001e08018b300211080340bdc1800aa615f94000a08002ef229b6081520ca16c00040800a7b0037d4802003149c002208008bf609d508048090f600078080061f0935d08044080163308e438805e037efc013408c947b00001482b60803841019b78812208000e508001b7142fcd004e082ad01000088800c2e1960006a,
  0x3f7fac001e143e1001903fe5b0007e0fb67c00602e37c4003803d4b4001e51420800120805c4d0201448048080663b015f2c804008000ad01896c8042d64430003e080836f0043cc806653c8b8002408001994fd800802826ceb004924374fc01d4036cb4000e08017b3012ab8803a144f24005a0800d2b003a20800c0825c810000d88002080f40300045480420800bb701450080480807f1900fe90800c081257d00012880040801e8f000ed0805a1b456c0032146668000c3017e000400811a730010208074db2ab8000c08002b3024b20810e0802051000bfc80d80bf8197000004804605b7b8021e0801afb01fdec823e080f01d000210827c08000b508f2c8803008042430052c8801408000b3016e70809c083cef90000688022085d25d000114802408002c508004a900c00d000e2aa270002e08002ef007f5c801201fcb000600804193000ab08098080032b05a8c0804e,
  0xb1b40005c43886800540800acf004c608016027f9c001e080141b025b48801408042970005f0803606f37c00220806f8f01b3608018080139d03ae90801e3eb824007e08093010001f880424b717c00900800a1f001fd48066085e7d700007880782b6f3802300804c0d02ee28800c0817803000ce080346407e8001408090fd003910803c0f1da8007824fc08002e080074f0791948014080052700c6d4800a0809cd9000870804808001df04d7c0806c0fe178003008003fd06c588801422aaa0000c027ad800ca0fcce40362080335f0004d08028080077900a7a08054080a6bb00178882d8080202700cc38801607f3ec003c08000951d9c4c804e0352c8001424bc60004e15a76c01cc0800a3d01afdc802a3046980020080eb07002188807ea9df8c0054083a7db00005c804c04bd74001e081a8570002a0800e080c293000214801c0801c3d12d2848020,
  0x1220f4001e080107905569880320800cfb0013dc80060800aed00221880220810cd30002ac80320e098000641ef73800b00800a614526c8803008058a302c228807008002691a0b98810a080003508003290db8e500c008057e500d7e48262080259d002c40801208023f90032dc803608001c1009f908006093379500003c8116080245f037b58804808019db0036388030084951d0000688054093a839000020802e08004090e2584809812ed1401da9645e002701aef4000100a41600008080a75700a4f08010083034d000210803c080044f00577880a201f11c000e080068303e1588010278148008a02efbc007408014cb01300c80e20805c7700ac08803c0800209137f408066080808f001ddc800603c13800060806439017c1c80740802e2d00062c801c0802507049ecc804a1d4c3803840800f0d0032e0807808059b3000fb0810601cb0c04dc08000fb18c3bc800608003d73ec7a080300801ca3035f0080840abbf4d000008801c,
  0x8000612339f880042e3d40003808005e71515d080340800dfd141078800208051e300e14480460830fdf000948801808014cb1f381880907c1058044408273d30004808018210ab00032311e0c003c0800c771193bc810008002bd39eeec827c09fd44024c592014000c08038c900369c80149d5f940004083437900059480262ed8100006bced54002408300a300004c805a100008b1788e880540800a6f00cb60802a0805d47026c8c802a309248002e0b3d9c000e080006102ac8080240800251010648803604ba1c0010080014b204f0c8020d2b7ac001e271690005471d5d8002208008410052ec8146255358004208346d500010481802c119c000a08006cd005160800e08af14d0000c4800c08008cb524c0c804008005b301ce9c8182ced358011836346800ea0f876c0206080107b0070b8803c08032b700142080ac080015d01e9188092087ae5d0000648148,
  0x800fa3001f3c8024099a37700001c808208003470337c88006080588d023fac8006b81730004807b12000062f44a4001e09a2d71000018814008013070082b883c611a604000408034690064bc80066e5f680014080061100ea50804e0800757034804800622121800220235a4004207c86000e608000a724e1dc80a6081095b0003188008080b179000998804e35b2a4001c02238c003e080076d0c51e880660264f4013e04736000fa080020b0173f480260c8f600250080033d3564c0801e093ee0900003c800c08058f9005c4c8006088ce00018080095903dd7080080804ded0105e080d212659c003c0805fc500044c80c61000065234a188358048b880042080016701811480e40e5764009608029bf001bf08032080624100079c8006d823200078080269b061db080108722b0009802ca20000a135cfc003c03fc9c001a08000f108a5e0800c,
  0xb9647800481ac5f8004e080405d000ec480a4080876b0001ac81c00c40ec004808007c3059d0c803c0800f7f0065c480381be7ac00180807ebb008fb4804c08019a306d1dc81261d815802ba0b3fe4003408442ab00006c804402d374011e54be0800500800f4f0010288016499b84001808047ed003bf4807e08004490069f0800e080259d02db74806a975ae000500811ae50017c080780812c8f000af0802a095613f00001c838e0f4f20007a0607940090834bec005208116770048a8803009544ff000018800c0800c5b1b0990802a080183b00480c816e08002a106e100802a08002570061bc8030080074511dfe480021ac0480028081ba0f000708806608002c5146f4c80020800e5d001a988258080172302aa48800a251b440056089eb610000c880280804cfd0415c8801e45f72c0110081f3eb00166480600802c9300d07c81d801ded4030e01c8800010080ab4d0010208086,
  0x644400036293b7400380800a1301d9b480101b5ab4000e082943b00024880f608018c10bd2d4808816254c0012087828003e080496900116c805408b0f40024080055d00b7d480f408028f7002e5c81bc9e6ff4017448e87403240800cb309f21c805608000535edda0806c0425f80054d4c720001203163c005437286c000408d89fb0000248096034fe00074080050305c548809609bfd4005a47b4c800121931a4003a080acbd000f00804e0801b73043e2480f2069c80004603fc3c00840804cf3003ccc80aa37a878026e03119400721253e800323778cc004662a588002a3bd4a4006c080020b06671481b20dc768000c080214f0c0d40800a2e6dc400bc116014020a08168530001a080220800233b0ffac817c09d7ecf00001c802e08001bb0098b880b00809f430004888048beeb180058,
  0x800bfb31228080b20811d3500038480147d60cc003a080139f004680800c12aea8005a08000491222bc802a3b3a60012808064670015108016081918900092480cc11891400e003ee240066083bf87000140807667737c012608006a3003168818c080acf7000150833851d300001c08000ad02d258801408006530303e0800c08025f700104880128440040106042498000c08004274b33c0801a08022e103dacc80042d25ec004a01fdf000ac29317800b608002a13237ec80420e3f78002a092761500001480965c4c980012080147106e42c8022068f40005a080311900108c81d418fbdc000e1a49f8004e080061f01973c80602b05dc000c0b3aec00281e6054004a0802795000650800a347e2c00620828dd5000098805206a14c05120835b9f0000d0800c01d7c800541c7710000c118438001608000f101e9548006,
  0x86a9f7000050803c0800b1102cdf8804808001cfa08ff8811e0ae51c00d801e87c009e08455cf0000408148080016711175080629f560c011e372750003808005d1017d408034080041904975880b40ce0d00024080075500904880e60450dc028208017d500156881600800c898b1e68801408019a90083508006080032901a3a480b80804505000edc803c0800a13009bf480208280740024080026917960c80220800abd002730802405d4f80020066538002809c8b800f604d22c0014080dfab00023c806add091000900800b472a0690800c080b04b00070881d608013870018c481f21d2be8024013fca802100808c270001d88046080078b18477c802008144e900169c805e08002e30800685006301002c08094a5001f48802e0800a6302d0fc802a031f3800300b56c8002a0825b010003fc804e21361800840481200008080730d000d10804225c0b40004080cbd5001e5480c2,
  0x516bc005407463c02880800e21009aac82a608008330220d8800a02f1fc004a0912e6700001080400800ce300ebb08018c52200002a080d24700015c80f60805a11001a40801e08007db011cc48078080b855000dd4802a2e97400026021dcc000a0801d39004560809008044bf001140800608061b5002f1c808a0801fe70011a0804870fcb0000c097f3800080454480054080cb650088c081445567a8002e08057a10036fc802608123d9000290806a08002950188c4801e080a17d0006008032080023902d4f4800a0800b1b07ef78803e0800511002e0480220802a8901ca58824c0a923000f03abf300084080e27900235880fe08043cf001a5c81860809929002fc0803c0b6df800acb2be70007a07431401a208007c90a7238812c08000ad0cdaa0804a0800fa70c646480040cb6ac0002080015101aa4080160800bb9006bc4806c0800607002a6c80b4c0f6fc002c0526540006,
  0x804d95002934825802511c02fc08023d50055e480283dc83c001a080ace1004280802e080074b0052448018045e9400360c0f18001a113bac00240802b7b00053c805a0800d2b4276d8802a3cc9ec00580804fbb0004ec8030482604006e04bb9800ea08000470800623074c3d00d808010a532c4748156080c1010004d8808408007790020e0806c080109d04f3a8801c0801ce10b631080207f8730001e4b247c000a042540006c40f2480180023fb8013408048130005008382080051b31e6cc8018080075707bb7c801208083b90091c88032081dae900008c800403623400aa08000494b1418804c080025101a8b0801e08007eb0332ac80200804b650046cc801e6fa178004c12cc00003c080921501237880660816abd000474803c0803fad0322bc80020809e81000340802a35dbcc00726f1e080034080006508000e350136100321ddf94000a08020c3004b788098107b58004e,
  0x8000d3015d748066080031d01a958804e0f882c004a809d68006c0800a3100c3d08048162d000004080a129000918804808006470d59a8803c080075101c2f0804e02cacc013263fed0004e286854007e02deb80038a4d608009a08004d50214d48188080d873000eec803c41c15c000a08000ef8e6458804a111efc007208025010099a0800a475434001e08001670ff5d080d4b2aae802b2080090705891c82d40807121006f0c80c220f5d8000608005db004124800a08005cf427308804201b4a4002a08005c901b1e080600275a0003c084c480014080038bcd844080365e31a40034080026948eab480f80658340094031e0c014002e3c40094bd5eec003c093e1c002a0800e8f1b53a080020800cf718b9d4802a02a45800100722b800980806b0501c6e88010083f0530002288072081c54f000cb48020048a840064,
  0xcf432c004a080f863002f4880420800829008294804e08027af001fd880304670f801a4080059500550084320b4d94022e08002d7013640801c08001f313819880080d2548004068d1c8001a0800eb13121c4802a08a30270000508082037adc0090080831b00e7e480180866340054d34e5c00ec080139d0038d4806038c0bc0018038e0c002235ac180030080510d000528801e080b64700021c80780800059526584802a08004cd00b718800c088ef2d0000308012086974b0001ec801e08009eb088350800608035d500090c802a080f8dd000870814a08000712b54bc806e02c9c001ce7d3dd40010080008930d71c8060080229d00348c8042080026b4eb4c0803008009070425a08018080004306efd08030080329906c390805408008cb0036a8807e0802e0d02216480307c00d4003608001af9c5160817008018eb11b48082dc2a3c68000a080451300a1c480200800233014e34801e038648006a,
  0x80074b67840080840480880096d1456c005208005db026718805a260634007e19d2c8002c0c37a0003001b640003414d2880086062b7c00466833400096bd34ec0264a9ce3c001408003b91bdfdc804e6cf9c80006cea2a400240800b2d0065a4802808004c700e8448050d46ffc00d608001190f58c880f60848dc008c0800e875f5a8c8054080be930001fc801c1d23a4001a0800b5d001700835e080009515b634803208001fd0080208126080401b000574801209f410000a0802335004d04808003c53c0022080095f1e23e8806e113e94001808011d7001a248048023fb4000c24adbc0076080037300d3688008020248003608011690015ec801c0626c4001214a720008c080277f00141880040844800038080a82900155080fc030fe8000a158934001ec2edb8002a3bb77c000c,
  0x6d368c003c0805455012c6c80a80a4c4c002a080020908002f9007f39003008001df25d9e880060812811000a7480180802ab9083c4c804e080058f142080809e0803c0100781c802a08004ff00b770801606c54c001a185db00040ad0670023017279004d808001cd033f00800c08876cb0000d8800802324800e433ca700028080435700b0408036092d53d00000c80907c40c400960299880050175d08004009985800020c40eaf000004801008000b508002391232ad001e2181a800180801237079ff88072132894006006f894002c0801073032abc809a08008bd0099a8808ca7c1b0001c0432d8000e080045500c04c80180800c610394ac80d2087c6cf0000388348201808002a080019900ba7c803a068e5000d2080136d01e6e48020084a1fd000244800a0805b670048a8805c0554e0016002a7200222080a80b000474800e02dac0005a085fe40006,
  0x80064d90f7c4800a08101810001508056094edc9000014803a1e8af0004208002e3080041901b4bd00126e8fc8005c979070006a0f87b40126080098f2ce9b080120800d8d25617c80920800d13001508814a0810159003cbc800a195420000603930c000608026690370c8812e0803e1d00543483d608001af080043f01ce010018257190000e0b468c000a08009235dd6e0804e0c4c5c00c6419c58003891743800a60801a510049d48018086c28300015c800606d380012eb27c5c006472237c0008b31e24004608002a1113dc08032035f84005adc0118020208000d31d86148062cd46200088444750000239cbb4004881d45c00240f0d0400240d21b404781b159c00740bb93c0042265750000c0801f39002038815042d1f8004801e4880028080254309b7a8801408001c108004c1008b11003406aae8002a,
  0xb606cc008408badff000014810208dfc80160631a2800fe08006f7002c84800a080091d017118801e080025f00a8cc804a0803b9f0061788016093a99b00003c8068080118d0650fc800a01dc2800620800a1300aa4480300832b030000dc802a080a2f7007cc080dc2804b8001a080094f00188c80520ca7100002080035b028484803c0385dc020a0474e000d0276c00008a5f634c006c08012232b39d4802a0bacc000e60800b15003b7480400806d73005004809c080025700d05c820c08da4a700004c80ee08002830188e880da0801a1116d9ec800a08000c1080057704128100200800dc7006ac08012078d0c005208046c9003eb8804e0869b4100003c8018080065300320480320801c13006a88805408003b3004fa0c0c001fea0021008527ad000200815608225eb0001f4808e080a8c70005e880120288fc004e080042500a968809c0800151859140805a088a5bf00002480da08059ff01d61881ec0807225005600801e,
  0x7aad3c002a1ebee8002a082ec0300011c8126080010115b61880dc08004c101d430809808008e1053480804804b970005808124000a8080019108002a10665710020080207d0115d080900ac7f000420804453002e7c800c0be68400705e272c004e0813cdf000b5880122c60dc0008080092b103ab480220802e19075000800602528401500800b1b038dfc8254081f2e50010cc8490034374000c0d2ec4001e0802e1f0046c880c8418ef80016080052f13416c800608007270076b0802a15264c000c0804a4500033c801a02bf90001e19228c005a01cc60000a0ab5640078082818900078c80020e2d3800be0804f7b01307480080398e4002a0e9548008e31c29c0032044a58004c50f8e000a401b248002484953000463233c40090080114740818c809208000c5029a8081240805b190025f88210086ba7f0000a88212,
  0x852524004c0cb42400140ad89c00302623b4003a08007c3007260801e0800b9b0a80fc800e1de568005808077d50003a88024083b5d50000908020080183b004e708036080539900ee548012034c4000700835dc5000120800e080036d08ed5480340800907d8bf948012768558002c037760002e01d6c4005c08071d10005b4842409f3e400960d81f801c40800aed021710804c0fc8580024080092b0be110c050197230000a05b05c001408015050013f4803603c5f8003449764000c80800301107c50802aac6dbc00105ed8a400c85b4fa400b41d992c0046080010d0462d8802027de68004014335800740800eb70122508064bbfb480018085312b0000a8801a58933c00120a714000e86cd590027016953000e605ed2c011e080018d05476880fe05306c004008008db06f96c8098,
  0x8000b508006a101b54100240390d8000297999c0018543a5400580eef2c00425399d00006bfc0f400420802ec3003480802c08001d37911c8802eb2a30400660803341051f00800808001c903dbd0801813cdc0003008010391c0fa081140802bf30009f88060080260f010958809c08004eb0ce54087c008058d303054080245d43c800180808db50069488032111374001208004c10812c0801e01b394000a080ede5000450805a080004908002410422f500080810d53000104801e07a170003c074158000a08065ff0208148018080012515746480387014bc005821e34c0084abdd94000808009d99f51d4804c13d7840042080016f00c8a080e0080468100a160806a0800089080015b01a7fd021c0800a6f6cf87c800215593005ee09453400226aaa300030080f3fb001dd0801218485400180800dc9001f7480080800d6907f804802a080986b007a68801e0404bc0054,
  0x11fa88001287e6240034080388f0072e480420800d2d0fddb880360827121000324803014c2d400200c5ce4005e080135d19e4e080aa0b65dc00520800d870045d880d40784c001e6080082902e1148376080052703691880540804c2d0044a080b0080b9d1000200805808046f90023d08026084a26f00044c8066080051100b25881c01b4ab8002c0800b03138e6080960800be900476c809caaefc4002847142c002a1cb6a800b4048330008c08089ff0040588006080224f027244800611e240002e0387fc00120861ebf0000c0803e06adec0004080068308769c800601a13000d27aabac00da08051a70326f880dc08187610013e080e608016ed000cdc86240801b83006784805208028bd02869880b408098870079808048080035f2fbfb0801e02b38c001401d30c001e080023306d210801c810d98007e08005ad0047dc800e08006c53eba00808e7a54dc0012,
  0x338b00066af172c0088aa77a4000c8f0a8400541705bc0044031c3c002a080092f63081880100801c4b001ab8804e080177b0081fc801a0804d2f02232881ae080015b07644c80180f78fc00181c7acc003e075d700630080125f257590803408005f34e7398803208591c00701afd3c00062a3af800200802717001b5880040802b1302aff080620800c773ee51c807e08066b50021d0805408002930330c881980801d71000cf880460808ddf009d448020043d6c003a0801bd11411f8803003eda80018080006d0db8e880e408383a5000780806207bf74007836a9f4007c08004c17c1a84803c2b8d5c004808007bb16dc04801806585c003623a9f0009611f2d40012080011b0122a080140eb7a8000a08004a301a694803e132458015a0361ec00f208000ad043030807809056000400802c5700792081c8080243d0368d0802c,
  0x8016cf073e90820a046e24008c5cca4c00520806e81001aa0800202aa34004208000c70b62d880360800be1001604811808008cbc88a4c82400800a99001554806808b1f8b000034806c1446a4005207f3b0002608236410000ac801c0801d1b002bd4800e080254f002270803037e5f0008e0800fd111eb9c8024080f50300021c8020ca2a1c001e45d4f00006059d64002a0800c2f344270803408006ad002448828a0805437000d548240080778100086c80100800713084eac807e6d846800620803b7b008504800462cf94002a08000c7080010d02110900240800067034e908002080d29d0088dc81200807a05000d34830c0800443080050900850d000c0802239003a64800a07bd38001408008f900e780801c0207d80066511e3c007e08000e3027a80801808022ed0516f080ce06a304000a08013eb0373e08066038bbc008653db18001c08002872171d0803008068ed00447080780c4a4000c8,
  0x3a910016808000df01c3c08048080338301435080060802089000d34805e04ef180024080010d016da081c460aee80100765708001814dfd80060025ea8000c08000890395d0801808003df007f20804e0fb7cc000208119ad0004c080e20800029080003b09089500140e44e400307417cc0004080041901cd6480ce0ba410020a08005ad0045c4810e080a3ff009ce080229b7924000e080017f02f540807008000c10781e0815c0641e801b8080a90700798881080802aeb000a1880fc080042595bbb081da0a4474000a0342a80024036de0001208001d308002f505bd9500020800fe9002218801c1bcfc0001e080004708000a313ad0d000c0803ee70007148012054228004827ecb800422c7b94003e0830b3f000148801608066cd00381c8012026cb800380801cb5004238804c0e5620000e0806db70007ac8010100006d3332ac80e418cc6c00d208077e10002288204,
  0x64c4400140802737005cbc8016080044f0076508006068c4c002c080049d0095b4801608055e700462080140800167026ba880cc094fef3000020804c080b9b7000288804e02ae34005c03e16400bed5436802e4080a6cd00a3f0802455de58000408f35ad000060801e087fbfd000024804a72a73000640800cf7022ab881d0080b855009658801c082410000c0ab2b8001a080016700f28c809008646eb000034805a0800cfb001330834008005f309bdf081580811bc9000c2080520800959048bac801e0800355797e80801408003df074f18801682838400020e38a8001c081fb650009308092ace704008260c288002a0801c1911574c80e00820f27000ee480f60800b89084a58801808003130385788450195d58001008007d36432d8801217643c001e0804645002778802418000132b9050803603999c000c05591400260883c4100002080ca1a774400060801aab000b408098,
  0x8000ef011fb880920800527038e64801202c530000a08001990447cc8074080d8fb0001dc829208002a5012c90855a0855e670002fc8006082dc190000d080220801a3f003864807a0809bbd00ef48800a0803f3b007e848024080d3c900012c8018099294009608000bf33e40080080801ad7020e10806a61d07c00020802a730073288004025590004e08007e117c934800601b22800504323e8003408020a10014a0800e08b79c0064aaf7b400c60800d79009cf080ec3e2e58002a08341c9000064802a08026270739908010c3d230001a1c8e6c0028080033b15e07c804e086900b000210806633f92400380804409003b9c801808004bd01954480640a375e300000c805408009e314835c81ce2e46b8036601a25c00e6060fe00034081cdc5000d688056080035900ce5c80cc08023a70c761c8370458e8c002008009710177ec800608c965900002880300822d77000838802e1a6c340024,
  0x80243d015f2880a6036b94001e83df90000608018c10011c480063f07c8002a093d5af00002480022e5380001c0827d7f0009a880b604ed8400040800fa724bd24802c08002bd00ff448016080109100531080060803ff1000a8c80140800d3d3fba4c800c08025e1004174802e08009eb008838800621e57400721318680048080aea7000ca8800e08006df0c0fec8004080d1710082a48060852dbc004208001f3d5cb408020da93800006474b0c026461e0a400821f5888019e72d524054e08106d9002d70800c0809ebf003308801208000e507dd2c8058080017f02871c809602c5380032080024101421c807605d0a800240800017080026b7392610014125c18000608006fd227edc803a01f3680006080031d1787f480421e412800a452bda0002e080215f000fb4801808005d10065c480bc1961fc00480296cc00780338cc003c12308c0046,
  0x8001e75e061080d008005c93cc0308168080003dbb63e0809807b370000608012af01f1ec803413f9d4008c080064d00652c80040807fed000bac803008720350000e4809c3687cc006608002238ee4c8800201a9fc000604d138002e08000e30800557015f6d008c08002f900ced48046082f4050000a880923c760c05ca0808365000c108016093eac00080c4e1ab000004800ab48d600024187f38003e85fb4c0018080010f014dbc80ae08059bd006910830408005e7305d18805408000ad016f208026081f8cd0000f4803a0808ac1009ba0800c09f5e80032082474b000094802e26c718003c275f70008408001df121b78806c0800529003810808604c9fc00601bee7c002e08082df000228803c08006b901ed508014080026501bcf880280809ef5000408807817c5f800320801c27001f3c804602eae80014495f100270235490020a01ea3c052803dc84002a,
  0x85e0030001ec800c080008355d82c80bc080021d00734c802a68830002c4080119b0568e8807e080023b0f7f24801c0875815000054800cae9d8c00060800e592ea9a0804ec593940006086259f00010880720802573000d448036099888001e08001513dadfc8006048ba00038080285b001af0802e080e2c900012c826c568c04012a24cf7801d61114ac001e591400001608000650800133036a7500a40837d1d0000a480760800af30faf208026080245f040dbc806408000fb080016106af2d01869c9780019e08276df000084800e08650530001e8804608fb57b000024805c080003508002e70712b5000a0801b590444308014080015b0593f880360812d0d001a5c81845f49e400960800773137f88800c3a6770009209279f7000014803a080b4f700913882000800d130831f880de0856deb0001c4800c6ddf840024b904c4013002b3bc018208001156f9e38802aca534c001c13bb7c002a08027370008888014,
  0x463ec0048080881f004cbc802c01bf74000a0843dc9000198800e086efcb00002c802e080035f0181e08014080085f264b68803c080095f1b52408010080024100a3e08054080008908000c101abc9008c080b713000920806a0393fc007e08000611d9250802a08200b3000534801208007376b1138801e080a931002a6c801208005ab002748803201c0e4000a0b19c0003e08054fd000a3c8028cdebdc00260806443009ec8803c0804ffd00d4f080220815940078026754002a220188006212d18c017402c29c01c808033b90012d4802801c23c001808084e300b58c8024080015d019884802a08030fd00165080380818e870000e080460544ec006605557800cc20b7d0000608029a7002e2c805408008f5017604806008002d733cbc4803c604adc00442fd3f40010b76c6c004402cedc0070093b9f500000c80780800449052a34801e080009d08002a104fdb90018855cd8005a,
  0x80028303b53880080a992f700000880480805441016f588016080108501a994801e08018850bb4a080426d7e5c006808079a30044ec804214a688005e6148bc007e080b0690016b080480800025149880c0120d06d4000e0214400052039474003c08020c500735c801a0800469013b50800c080fb7d0001888084172390005a02a9d400120ab0b17000008808808000c7022188803e03a034043c02112c04fe08000b3080013701a35900bc0800029080008b08c781004008040f7003f0080120814aef00114c800808006f75be62c801e080e2bb000230801808004cd05722080040800061055d88802c080148d00bc00801c0800133a9e13880027f949c000c0a2b5400120801381001178805808003a9756f48801208086cf0027b480061a1bb8003c080007117e770801e01caf400247bd20c00441b654401e624d92800f008002833b2408827608015c10150ac831e16d470008e08f42650000248030,
  0x1afcc002808006fd00317480200867d9300004c801c080098f21f354800e08000e308001850103a10046080110b006c5480d80801da503a05c800208002814338a0805a05c03c00160800125488940801a2a8f14003608811210000208006080403f03a264805e0c95280024080be8d000870805a08022210123cc804408017771c67d482be01e0c805ee08030b90022848022080021d0d5618802602a9040058dd89ec00840800829052314800e7e7f58002808008dd01699880060808f530003fc805008001f77793cc80160804c8d002310801e094284004e0812be9003a9880a408011a50271d0801828a7a000040872abb0000d8800c080051b028080800e080286701b2fc8070080004f0fe31c80140800295076d2c806c0801c330f1dfc80360802b97001ca8803a08000ad04860c800ed780a8006a173874005408001c900e334809608000e91a69a080da0bbdbc03ca080228500eef882e21cdf0400841699bc0012,
  0x1fe8400661d41b000c0083aa8100021080b608194f500014c804e08002f9217c28806038a808003c080051b0047b08004080bf5f006588805c78ec30001808038330665c0807e0805b1f00571480460a14a8006207dd64000608052c70005d88004080c3130008a0800607956c001e080bb97000c78804a853b7c0078b1ef24004e07e60800ee08804b50000848728032834000c0cbcd85000004801c05c724006602e530003044a7500044028538024447b140000c47d7680002085dacd00002c804821f8fc002466a4540016112b600038097f3fb00001080400801af321b070800c08080cb0007c8801a079874001602e3f8002612f58400360854ca300008080300b88a00096080161300a9dc807008034c9000c2485cc23091401a808000c51189a4803002295c0080080155f00c49480040535140080,
  0x80b6830002ec8024080051100e54c8004464b5c013a080315d006f80805208000e9687054832a633918014408007c3005100801e1ae9d400860824cb30003b8802e08001d308001e703addd00080800923010ffc8010080019907923c80a41e5fec003a08009a300771082e4580778004e6b6b0400422149d8007c080469d00ff3080020ab11c00040f88d4005008033cb051ea4802804d034000801b14c003c0804a8900031c8006270400001e0801c4514865480060805e2701a618805e080038f005bec801a02513803c40869a9d0000c080720964f1500002480561c46b0043c28bfd800120800bb75fe9d4804467acd4008896978c00420800a1f002058804408032150016908022080014bbf013c806caca0940012081068b000330800208002772035dc80fc0801b2500603480760800233080023903955900022f9cbc005a08007c99403308006083ab6b0005e4800c08399070000648058,
  0x2b761806760844d0b0000548006080055d4820108032081b6770002bc80280801d0900e04c8030084820900017480560803ca700be90801c085f16b00004880600801a4d00da5880240949ff3000030800e0800fa300126480600893d45000034801858174c00cc080836900628c8046083608f0007e080380f32b0001e71a39400b8081a2c100026480480800ae70076448050033e24009a2164e00054080fa990041e88038729e38005e092d74500002480141c3a44004829cbb400540814f5300049480341be784006e08004c70800827004da9011a0802ae3005d1c81ba080555b004a4081f208028030cdca484b208064270008d88058842bf8009e080149f000c44802a0803cf700ed2880160665c4000e080280d03e5908010d1ef5000b42d5688003608000c5038ba4801835c0f4003875d1d4002a0802303001f18800c0800bb701d9308010080244d014e5080d4080279d00ca58801c4cdbb00056,
  0x2ba95c00060ad9900036234c8c001e067d78001247947400662cb7d8000a17333400660800e5909aab8801a0800a6f006c5c801236bae0001e08320f300079c800c16d62c003c081174f00175c800c2cc1d4001e086f18d000100802a08071ad000cec8030bfa3f40078ce2b5c00f604b7f00004a93c0800020bf90d9000004804c0d51ec023cb554540046080187f012f788494080099b0071e080303278c00084080018502b71880a00e8938003c34f38000380800bcb8100b0806438bff800081409680070080bd9b000258804e0801f510198cc80cc08011390135fc80d23ded8000089c60d00046084237f00030c80440800bc314f9d480160c70b0003e0329bc001c11c664001e03d2c00012080015d124164803e08005510074e0802a50cb7c00b2301e48003008279e50002b88200,
  0xbafa900012080013d06ad8c8034530dcc0062d396a0007c0803f0b04552880500879f67000068856408001c11412008028235dd0003e080ac8b0048ec8150ac090400169bbb780024080037152ce6080600801ebb003120804208018851934948054196b0c01f4082946d00063480400800af301bb6480328d17a800460d2f0c0014080370100073c8042b123500006ac628c000a0638d000262c5abc007eb0063800100800419008d1880724a2944001a0800223791710803c0813e8b00368880520802ea505bf5c80ba454500000e080dc9f00115c801608005c9003288809c33c480035a500d5404ce5eac70003e080038b14d3f4808e080eab9004fc8807e0800565ccdcbc804a0815c19001588801c0fe01000860810a1100056c80240a643c00160802485001d7080207576100024080025f011378801609d735900000c80382285fc0018,
  0x3c7914000cbbd58c000c0caf740014080ceed0009dc80be08005ab058050802008130d9000c108094220fc80012080040f08007f7004615003608001f7167d488050080cd490005688018201cf8000663b63c00400353ac0060080124100917480304f5aa4002608079c9004e7080400800b930669f0800e08000b30f15ec80c008018ad009a4c8046086448002008008c3005f988058651468003e082cfd1000a9480060800d03002930803c08007eb038be880160809241002f948026080037701d78080ac2fdf78002608184c30001b480a20800067080010f24b28902321731b4021808d104042408005a705177480ba080033b02bc68802c0801499008b70801e08032ad0009f48004451e3c000889083c00220826f53000ee8807804411800ae080b131000b34801a2c0618000408004eb0f2310803208008e100bb24804c080536300813c8030d32dd4000808044fb0007948018087c2c0042,
  0x8013570238a480200a3e3400241bac2400640800241080038b00af8d0036080102b003000800e080558500478c8066081295b0001b88048a52cf8003a4d789400083b41fc00042f5104007a0808a49003758801e080026b05108c801c08002d70800373004f2d000819198c00820800133124080800203038c067808024b504bb6c8018080728f00f6ec808a0801b4f0b7688816870f5f800180800b23079a98803001bc08005208000ef01b6cc800619f0c8000208b6bb7000044802411ece4000408002c5024384809c08000bf052af48036029dc000ba080748d00053480060800745494340801e085b56b0000fc803008db34006c08befc001e0800053080009d0843f100ae0802c5907719c80304f0404004e08003ad169d88803c0801a2d1cd04080c6848574003803db7c0042080be07001f408004157938007e0920ed700003c80900800db70097d4803812a994010e080079d01595087f6,
  0x2ca880022cb498400420801c09000a50800852aba0000a42c594001409c95c0064121e9c005c0e9fd400940e3d84018c01b3fc00c808001c1080033d00923d015408040670470dc812202be6801cc08d9d6b00003081aa0803c2901d0c48018080a7ed009dd48050080ea19005f7480729b9db8000604e80c003601d230001e0805a1f00c50c80162887c8000c080035f00aa70801e093f86500000c8080206444002a08000a708004cd01c541001c081102d002aa8803c080457d000e108014080096b00cf5880f008042530041c8808438e180008808005111c65f082520aa0bdd00000c81aa0af3c802dc0800035080078b070bc10020102880000c0f153800460409bc0008083f06d00055480240f3c9400180532ac00ba0801337000c2080360800b8d501ecc8024080c827002884800c160c24001880aaf400300803e2f0042bc804808010b1091f7c801c,
  0x8004e160a95c801e0804327007770800c086286f0001c8801a1db38400760fb4a8025e200000b255c0c8050da02c40042080295d05a75880d008000ad062d4880020655f4000c03701c0006024230003602099c003c0825cd90000d483481ce34c01980f86ec0094083ed4003c044a6c00360802bbd004140800c0802b4f048258802c0d48d0002a0804d2f00ed44800424fc3c0012080108700a470802a0881e8300002480680800829025924806002156c002e080751f014550803e0a68ac0042091205d00001080781602200010080011bb09100806e9d951c002e080062f005b68817c0813b7900221081ba1b1f74003008000490340bc8018042ccc0012a07598008c080428300373086e22232840042074478003c050eb0004403854800100dfe48001a0800c5b00878c8004080048b050484800808018df0d6edc8012,
  0x80033d00a8c8802a69666402c4082b72f0005bc802e080ed8b000bd0800c0800151011418801e0801e01027e34802a080018d5ff56881f408102fd00146084d8038670002421547800720c7f8c0098081f93d000074801208050a10049d0800a08018ad001884800c02f694001e01ae0800140801273272da08022162ffc0014081ddbb000f74801e400af8008e0805bfd000a1480da080017f057c288082080081564d4b4816a080677900f910806601f12400f6080ea43000b988070081be1500034880c0083673d000198801e02c454003c080521300399c800c08004a311958c80060fdf2000320219940058082c1a700006c80840814801000fb4806c08eadc025203772802cc083c58f000310802202c25c00981d006c001008002396637bc805a0c1ae80002080238f003f8c802e08008ef01309880b008000ad0e4ab880060801931056414807608075d10029d0802c080326305e0288046,
  0x80018500cb9c82d0afb974000a081f0b5000828800c0800e2f002ee0800206bffc003c0732d4000c2a01dc008a0800a9949808880700809031002fb880800802b7b0006588012080078d002bac800a080004308001010b2021000c08000951a716880c6080010f55ebdc801e02ea4000020801ef7000bd4804c08001f30ed81c8038080bb6d00ac548046037368004a0c1f4c001e026eb800520c0abc001e1a7b88000e08152b7000eb480a60a1310004808002dd0975008074080b915008888800c989e00000c,
]

theorem S0 : RSFrame.seg 52999738000000 52999738998746 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400411451455510545555550554550554515551555555155554514514514454554554154514515515514514515555555505555554554554554514555555555555555555554555555554555555555515555555555555555554515555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999737991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52999738000000 52999739000000 52999738998746 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400411451455510545555550554550554515551555555155554514514514454554554154514515515514514515555555505555554554554554514555555555555555555554555555554555555555515555555555555555554515555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999738 * 1000000 ≤ n → n < 52999739 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999738000000 52999737991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999738 <= b) (hhi : b < 52999739) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999738 52999739 RSData.cov b hb hlo hhi
