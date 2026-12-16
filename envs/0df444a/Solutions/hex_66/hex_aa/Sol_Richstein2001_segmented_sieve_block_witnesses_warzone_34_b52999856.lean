-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999856
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:03.663515+00:00
-- url     : https://prove2.me/submissions/bb19d4d7-a168-45a4-af54-e756aabb3321

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999856. Every even n in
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
  0x81f858001217079c003608006f1042bb8801a08031610470d4841e080279b04fbd88078123f48001451d5d0002408009d9018f58800a080d70b00017480060800f1700a7e8816e04f77c00e42235b4001ed21a280074752e400024bec468000c0806521022de080241fbbf8004808577800be02b674000e08002f9039610850808000c708001f302b0e1003e76c36c001e0b2fa80004080470f000a2080143377a800700800833049f9880480800755ca3b48802007c1f802f204d16c0048bb6b24002001e01c0024210d24003c01a99c002409ec0c0058087657d0000248024080009d0fc264803c0819c2d000984800634f890003c7c8888000e080c22f004aa4801e43b640014408056b1012088801c080002508000ad630d81006c0800565148c38803e080afd500c6ac803c142a6c000c0805c890021448034080181d017664961e,
  0x970d19000028800a03be5c000e0804739003c8880cc080016701e610800a080b90300054c81a012ccf4004e0854b3b0001c0801c0c5148000208003056e6f3c80160801541003eb880120868d400140801fa5009a84801c35ebfc001841406c018608334f9000498806808062dd00038880040820c3f0008408020080b23f004280800a02406c009cbbf8b400e028be2c031608151bd00028880263a11440006080094f002930807c11404800620a0d9f50000148228080097100e74c805806e064002ab7b820000c3b2b7800369c0b640014bdae94002a08000f1016c608004a2c64800300428e800560800e3b00406c80fc755bac009a080101f05d060800e05e5440034080039700f03c80683544dc00e2080016102a46880180808b0d009e28805612424c032832d03c001a168ae800040557a000060803f650081848006,
  0x8017bf15444880480805585014668801208b8ba9000074808e0800137565158802c0327a0015a08000c5028bcc802c02ea140040044874004a08157a900010085ee090d6db000014800a0a569000480809271011b80807e0832bc30000fc803e08001f323787880342f862000124d0c4c0050160c240016161910004201c2e4002a0452b80050081008d0002a8823408180af0007f080760d332c00208e5494001020871c00083ca3cc00840802195006e14801c3c746400181ee61c000608001df0661c8800e08004c1004bec806c01fa2c0208085d86500003c819808199f300009c80922213e0006008076630051e080480909b35000010801017d5d0004208007eb1b1b54807408006cd00759482640aaaf40238b79774001e8054d000cc0800c410033d8803008020470280f8807e0fad0400380803173008e54803c08017f300142c807e,
  0x849eef0000d080ac08009ef0034f8804a08331250000c4800a0803c43063b70807452e608000a0803afd00111c807a085f189000040815a0d0e5404a60463400010096ea0006206da5c001e025460003001dec000764284e400aa0800b8d1b6f80805a0802ba9001cf4809c0c607c001208008710046d0800a080082901c47c811608017c902f35080400800185080062f00c81100420800d130017348002080048b757888803008004a9993608803c040ab0003c06e9d8001c08001372e7460804208005d1074a0c801e0a70a0004244972400320816c87000de88444082dd150006508046080d177000204823c0802e9700359c80be08007c308cfd080c80840e0002e3286ec0050080359900141481300416c4005a0804087007b908006082071d0000b480e46d93140014080be070004dc80240928e400e20893185000078804e1f2dec001417495c00040804ce102b95c801a,
  0x68ccf0002e09855d500000c80740805b87000f34801c080a87d001164802663daa80058080514903181880382659b8003008014b7142bb88060048668008804f09800c6080059f3b3de481e0a1ac5400de4e4a1001b809e2c000c602b2bc020e08001151026a8801a0b1a2400427563e0001c0800133177fd8800248f47c003408064750003248110080362300041c803a22f8780102080035901926c8054080120d019ddc807408030910011e4807808004c70127b4806c080023900a91c802a814fe8002808000110800551257179001e08030a90121ec804408003f1129f7480fcc761a400486dc10c037067a6ac00920e49c8008e08008ef01d4fc8014085149700006480520805e7500e430803208029e90013b480241dc06c0022085131900030080660445a4004a404060005a080214900082c808e080051b0dcf50817408052c300208881740801faf0222008068,
  0x94465900000c80a8021bdc001a1c1300000a0903fe5000024808c0e5714007c083ddf300017480060de9300002080009510705c80a20290d800de080b8eb0004f4837e33d3f002b8080be210001a080ba080d58b00571c806408002d70fa6a4807a0802c770012d080ac19d7480018024618002a080011b0800283011bd50030080b8210004bc802a2990a0006601cd9400300800cfb0026ac806c5685fc005a08000a308002330e3f890068080022d00c9f88010080279500490880b408bbb2b0000308042080279d00ab0c80080822c75000d3c803006a7fc006c649d9c0336080063d808b088366ab47e4008e08047c30008d0803c080b087002e088014025250002a08041bf0004fc801008000b508000e5088e3d00980d205c003a0800bcb002aa8803013f758009803aa980048038b18003c080015b03e560804c080da5900091880180f04080012377cc4007a080015102e1c08078,
  0x80346d00102080240814a17000108805010c79801380800151611f488054961660004e08019b100146c81420801b910009c080f0080013901872080421ca994009e080007108003a9036161002801d2b0000208000f1080018d126525001e028ff0000c03d588003a1b536401521df2a0000c11dde8002a9618d400a608108c7003918802a08000e3212d8480300cdb9c01320802f090357908018084c87f0002a0803e08038b700169481c6080045d0351a8808c0903f1b00004080100807e67000d20804a69b294007e0800fa7000eb080ae0853e610000d4814a156220016e04fde4009408fbd400023e3578008e0802b13006d2c80e6044810016808005fb0035e080166557dc001a0808b5d0005008028080069d0bc9d08084ab79980012080de7d00030c800808013ed396e84801008002a51ab194809c080a28300be14800c0808eb100c1a48096081d0770002288012081eac7000b048018,
  0xbce218001208016d9008364801a86e5a00006080990d0080cc80060808f450049e8801c3235b00038080e7f10002e0801e0815fcb0008a480120800043080024b1c3001005a0803b2d00153480120369e8003c02b390000ccb7248002e0a78d4000e243b60007801c310005a09679c0030080010f0d1f2480640800bcf22340481760a4108046808f48800d808008530099f88286be7de400080800eed0065ec807608246a70001e08066081b70d0004a4802a0805c8900aa4080423b2734002a839da800140801b6b0527c0804613433400060801de10021a880481fb828004a0800c910bea84800a08011c3001c50800e082a1e5000544801e080069d0032f880180d75d80006080ebed002d5c800406d91400126ef730005408008510031f880e008008f930d2388016080020901ea148086021e50029808062ff01cda080fc551fb8003e7c4bcc0046,
  0x814c39000dc0802808007b5050370800c37885800608d69d8001e085ea8f0000fc802c069acc001224cf2000160803f7d023a9c80bc57982401081225fc00720803b9f00a8f8813c0800d3f33d41083142ede2802740801b3b0056408012025fd4001a13eb78009408018431662c08156080738d00d2cc801aaf2ee000481662b0003a0800859005ba48036d712d0003808000e301e28080160801fe70383948120143a840030081db6f000084802401d49c004a080d99f0005d8801e3471f4000c08009a34a57a4801e080035b01083880e4083224f000980803608df6c300001c803008021b30cd15480120801af31bc49081f0dc33b00198080016f00be8080240804f81034188801409c647b0000108034080118300868882640800137066f60826401b7f801f2963e7c004202d450003208010210028e4801e0800047049850802404a16800060237940022,
  0x7f4a000061a9b2c00140808baf0043e4817a01b2f80054080254b0008f0801008025ab0575708074c9ac2800420804937022894803a08006d314bfb0805a0dcc14002a087bf13000078800c2cf430000608019ed00c9e4802c68624c00e2080072718a098809c0a7bb0005008005cb00ef308022080051100b2ec80a20b0ce8008a0800f4f0235bc80180a31f2f00000c808a08001d39db570806808001af68ad0080220810f51003dd4801a065f3800a80864d27000038803a0ef40c031a080ab0d000f10803a080058fd93464800c0861933000084803008058a3001a64801a08000ad080043f03ac910034ab2598005c2f6590002808009070b2e00802408031f7002718803234342c00040efc640020082973d00016c804c085fad10000b4806e080205f0010b880163574bc000c041d24000e110b8802f4080454900121080b2ddba64000602fe2000d21e6084003e,
  0x80015b0106bc802008970400dc0a96c9f00000c801a243a300042140bfc0028c64c5c009e0344c0002e52061400960818ebd001188803206904c000a080048163b1c0800c08001eb0762788002118a24006606dd980046082c5d5000204805a08228b900076882a238d32c006a080a80500180083f6098968500002482f408002e301c6a48026042020001ec1be54001e08001af080028302e11900463ce18400060806557000330805008004c1024c10802e0800b5d060b3480743fe24c001e08032d1000550801605e0d400121825e000120800b29005a24805c103c54000c31176400160fe64000082a55f0003030e170041a41c29c0018080115f00794c80883a27bc0054b43b340038420af40160080016f5d8c64804408001c918914c829801c434005408782c30000248002097ea00018021fd00028,
  0x8001cf0800241067621001e087267100006c8036080014b080032b049fc900143cb410000a08006170074648006081173700171080240dac28002a037764001408041e701db8480100820f4d000984800608182c5000300804405ca98007e4ca2e4001608038650031b08002080e4f5000a9c801c40c284000c0414b40006080efad0002708060035fd0002c0801a350014a880640dd37000500800a7b0062f0801002613000060800aab098094803c0804b77001be4802c08044230007cc809a037bc0001ac206cc001c0a53b4001e25e4f8001aca423c002813704c005a0775200060795c6000121229ac006c1b8ab4003256464000340ad328006c078f0000ea08001eb0989ac84fe08002950080d080240b323802004325d800a8080618b01350880060fbccc0054029e04000610b81800240c8e10000a,
  0x809caf0015a0800c1e8bd8000c024b900006826c0400060800a61003268801c0a5ba000063eda5c006008015f7000abc801e04b2b800380801b2300c0588018d33828004608010910038c4809e19277000060444ac0040021edc0008080157f000b5481a409f03a9000014807208343802ec080010d080021d023671035008000c104fb50803402185800a26bdb9400440f457c00ee0800281385c2080803f376000160d974c001e080040f007ff88050102d18000a081dc6f00021c804abba770003c08001a508001cd018369003008008230fe378800a1ae59c0026023ca8003c07e400001c31ec18000c0f40b0003008002870c1530838016ec5004b008001252f6a5080b81e5580000c9647b8005408007eb0cd740801240c4ac004408280970000dc80280800f1706c5348036624a98003808211b70001188004,
  0x7b0ed8002e3d1c4c00320800f5303374880360802cb3098ac4803c08006b90c4754802208001990d1ee0816a32b004044e080008911d630807a31e44c001e5abc0000d6080033b6314f480421929f00062080cf65005e348084532a8400d80831f2b00049c8090094835b00001c801c0802cef000ad4803e0805e2700f680800acee8cc000e081421f0039b0803c4832c8000a080177b109efc804208205090000c0802412cbb800a40827299000610806c03a328011a168d94009a01ba50001802cdc0013e0800ab5ab16d4804e664668001a029bac0054314a8c0262075d3800ae08035ef00042c802408004cf03b4e48092080a98b001b40804008277c10000c0802008000ef027100801e0803b2300583480c60800f6b063458809a0dff74024e0898a7f000088804e08001c134e374805e0320d000d208084af001e0c80ae083b9350001b080d40800137080016f01470900e4,
  0x8018fd000ff0804411877800a6305b2c001e0236a0002408006a3008c2880680805d47001da88036057154008408b28c5000014805e4f92d800320801231002ee480be6d4d48008c080009508001372240e1003a2c247c0008080051b0182a4800c02cad400460800647393fa8803e1c7ddc000a3c8bf80038080019106b87880340f399000064b27fc0018080cc23000234805601d5a8012c04edd000f605491406fc07e634004c0e7624000c08000c5015d74800cd90cd40056c3b878000c08af3730000a0801e08002bd3383e4805e1745b800065829240054081be1b000414804e080169309f018801e0811c17000e34800cc8289c007203cf600014080161b0491c8808e40b4ec003208005290300e8807656ae4c000c084da310000b4803608001510618a88008080042d09f548800a080016700a2b48032080353b00188080fc,
  0x8045bb00216c80505658ac000408008e115fbc4805002270c00a613b3a8016808004a90087d88392080051150c5dc80a608010735538d8815e07be8400402a6a14006208001af04daf880d6bbde44008a4f996800120802795001a048086080264b04cef88030027ed8004619b17400020bceb8004c7d0fa0004a02bcc4001008077f3000294809808001cd017f2480060939c9300001080060b0bc400600fca940112080016100e58081140d85b8000c8745c0058e2c7da4003202cbc00018083d62d000250801808ee200006026b3c0024080c5090053cc8036080016f08001c901fbe1000c024568000a080454900038480bc1b0f74000621a5d0003a08006d300d16480920802345019298800c348140000a3f348c000814f48c0042028ec8000a08005ab003edc802c18121400b4080250700c43c80ca,
  0x8008ef5c8858804c080085d531960800e37b3bc000a199ef0001e0800971009354804461fc24002a080276d0007d8820a1e9154004008eaab1000024811407effc001a208a78003a13d19c00b6080018d01f0b8801c080871d002cd08036080ca73000204800608030a900a3f880ae0983e4100000c80320801139011e78800603d7e400100827ccd000c5480260803a4b028160802e089f635000084809c46263c0026080e1bf000440801c0804de1004128806e071944003c08090fd004844809a6f4200030814a550030408000e901120881be08a44af00004480ac0800c8930780c800e4fdbb8002e049a34000e0800185062780801008001253089a080a812b730001a08089630030448010080499700030c806c01f254002a080036d05d570804e5089a4004a080176306dde0801e259a8c00580804e2b001734802626b5b800520801fd3028b54802606b4280046,
  0x80c1450033848080080293f057b5c800a0800373d11438802c0411b001720800c910320ac80420806bef0155b88026080006b4cd42c807808276010000f4803407227c00de08005e706c28880842c034000300328e0005c080149f01a1e880781be7b800185c3d58002e080008b01c86c813e083a9d9000450812e4ed36c003a058da001160a3178700001482520a1ce95000010812a08003f500e604804429f39c005a080131903a480801e08017d500231480341e1254002a0bebd8002408000d308003fb031ec100680395f0016e0804a1d00463c800a08013eb151f80800e4ce3740022056520000c080017f0800191017a49001408000fb098260801c1a59f800244cf6e00026384c7401541eb46c00aa399128013e08000c1031bdc814207cb18000c36cc00000e1fee5c0034080079f00adac8170080568d003af48412080051b0224e8800e029e7c0012,
  0x802e030010c880240cb9100002cb249c020a080080500c0c8800a94ce0c002a65cfd00030086d96300009080020832d9700092c80040806f8f0029dc80242b701c001e080006d54e040803603ad34006001c2cc004e67ff08006c08001d32d1fe0822a0802f4d00644c81f80948fe500001c802e08005110117008006089847100003c806202eb70002e0800305635bec8036081395d0001c8802a0800463003f0c80725b0230003007179000fc0839f130001c8803c5b9ce000a40800cf7025318802a0509ec0018080204d075284801e0f46e8012c08267c7000100819e080082301af2480ae080089f007018802e1a78c4003608005bf021ea08080087e600004080055d3afb18805a080023300e1e4803c108fb4000601cf200012080013905acfc80380807aed002dc4804e0342d00118a5f60001640801d3506eae8802a238c6400f008005032899848304,
  0x8013f322962080182671b00042095867700000c8174080959f0053ac802a044d30003e25189400400806c55005304801e085b0cf000048803610a94c006208000fb08003a906c9f9000a08005a700e484801e0803577001f68806e0794b4003a0804115002cb88126ccd76400063b25300036635bbc00a20551a000620801ab9042d648016603b10002c026d880088087dab30001388018082a8f90007c8800c01af40003c0800dd3008688800202f97400600968cef00001c804208011fb010a8080040800119080081500da89008408012af006450809ea1125c004208007b503dd5080282a7fe0007208001c1164f9480060801d9515d050800808d219900002080a60898d4005acb3fa000500804e53004f4080600807825010600814405e77802d002180800728c311c00301684c4017405b0fc024c08000c108000ef3e4825000c11ad9400461e9570003c,
  0x80031d08003e50076ad003c05a4240372080017f01d6988078571f58001c080002b08005e7058e310066080128f006c54814008d729f00001c82280802e9301d1f480040801e07014f1c8056056120009a08002a1045144802c0800851007ccc803a08013d901de2080260832b9900022c806a0800b51039f00805a1547ac001405ad1c00101be2d40030081164100017480140407e4004034ef24003c0832a070002c48060ac5aa4007a080046303f6b0813e0806d31008984818602c00802ee081254700034c804c08c970d000024801821dc14003e080b04b00345880040bfe2000320802a13001d148010082298d00099c800e02c780002e080022300b07c8030337404000208031ed06694080520801e2f00a1ac8044080711500215c837e08047bf001118804c08001f7481200800e08007273bda2480060d6f88004007f188007808028f7000858801a03fa0c001c601df4001808008bf003ccc80f6,
  0x80020b00708c801a253ab00082068f7c007a088ff170000288214180f3000f0080010108001b70124b101b008009850c9ff083e40801d891b91f8800e0800cf700197c801808024fb0020d48018080050901183480120802f51001388801c0800443020970803808003f515808080180800ae720e250805a224abc000483bdc4004858e1ec002c0801a7b1159dc802808001a3012c24803e0807a000ee0c4c2c011c080703300febc805808007bb00b87481b00b25e402e22710c8003c0205800032bcfad4002a24275800480804faf001aa880542e5530003c080d655000568801e08cdaa700002c8040a10574001e88eba00056065164004208013df01fd908358049d4001bc01d4a8002630530c00dc1253ac0008080b5df0001548016be1538002408001c908004e100bdc100205000002aba180c028080024b050cd0801408004fd01722880ac08004cd02cbb0809e,
  0x804603001d74804e073d50004c0fb3b801220efa5c0312080044f00d61082e608001d3730d9481820841191000160801e09fea4006a08000fb03cd5080060a24a4000e25c05800040e3be0000c6c7fc8008c029f9000960803e2300a5dc80040805f3b01ed2c803801bdb400c60816d29000400802a11a88c01380acc54003404b24c0096080091d12f61880065bfd4c000801cbd4004ca2f834004e333fa8007e0800ac103695484e6089d7450000908156082d97700006c80ba085fad30000f0800e0f3e140042a638d0003c08000bfc8f578807c1ba7a0002c084b0a700029880280800481006ee8800c0800d3f3ed5a0805a080034712c29480b64d8b8000060801181001de48090080afb70077fc800c065104003609432d9000010802e04f2e40014092ee400309ede6c000601e4a0002408000e5037d68803a,
  0x80074541ed588078082450b00043881860868f1d00003c83e608015370026808220080028d2c2440c03008005650286e0808c08028490010b88040021678009208009e30187cc803608016f901c46880a60800925032f6480f82e29740004080775d00135c802a04176000680802d71040750802206ed54000808083dd00fd0c800c081e63d000254800c02da94001c080082934143c8050a7525c0024080025704f50480048f8ca4009c0801c27038184803678d800003204cf3400d208007d33bc1e881420819b910016d4808a08032ed04fda084562011d402581d8dac003e08172e5000598801e0899b40006080010d090c40805a0ab25c004881892400280802573003b7c80e602bae0000c2e13a8000408129e30000c08006080486d00fd44803c3b8fa400140800377006afc806c080ce0b0001248042085b2fd000158803c08001914d084080400528c000ba089b1730000548020,
  0x80025151e18080ea0802b6900334480d60802abb003f0083a8080021d166e9080740805ebb0089388010079c980054080076d8fa600803011532000e408016d919c00880f846134800540800c1100ecc0801c8da608008418fc0000081000011dcded0804e0800329006e2c8036080155f01b0b8801069526800020800407063ac48142197c4000bc0416680028080061f005e38809012c1c800060801a230033cc803e08465cb000130803c2ec6a80048080030501fb8880b2393a74045208002e7229c40823e220d4c001208554bd0001e0801406e578001208009590087bc802e0801391067d588008477cf8004e01d18c00ca1a8518000c08000670297608008080042d0159d080464017fc01160807439001108807c2e36e000540805e3101a358804ad46ce40024080330701d804801e080aa170006208004092b980044101530001804cbe0004c,
  0x8039ef02ed08803a0ef04c0066c72fa800c603735c00300805e2d0088148072080016f0e9bf88020080630d00384881c80a5f2800163f2784009e0801229001130800408005297dab5880360800137537aec800608046cf0012308078080069d2cc10080080815c65000110801c080065b002e6880840800bc300e0d0808c9c6818004c066c00003808007bb83c210809a080e7dd0037d480983ff73c000a14a348001e080154301c67480b6080075102ad90805a115e74042c0800b110b002c80820800c9d057c60804808052970004508032081f2350005ec8010080048b05d5948066a5708000d401ac0801f208020e3161c3c8048082e0cd00016c801c0211ec00200cdcdd7000004806a09c3403000018808408000a708000b5045ab1000c08013811f8a08808a0801ee3012264800c021a4400200800e2f010abc807c080033d007c5c80840804e1900803480181d39ac00421e42180014080158f0f99708018,
  0x8001cd01c734801a08025970029d8807c080139305a9f080200812ec5002ff0804608034570035dc800e0801d9f0017a880600822091000088803a34ec240092080edc5001210803601cf24001c08001f7023ba4801809a64400ba03e14803240803dc9003b4083d810000c17650f081bc0809d3d0015788002080128f0028f481120804b59024510800e080016f0119bc804877b114000608006df0301d8801809f50d70000088036075374003c08999250000bc804c08001391fa394802c48d7b40022302d30000c0800f0d009438800e24113c000a091063f00001880380b504bf000008804e0805bd500173c801225af08000408008f900f81080360809f7d000c3c80540801511001e54800c0803e33003954806808000e9223504800a9f8e20003e084edb70001f480cc262e2c003c08340b500011c8024253a1400460800665005280813a089e77900004481b60804613000fe0812c1498d8004e32b66c02fa,
  0xcf3a3c00040800b3f0048b4801408003010800469008aed004009cf73900000c8054082752300015c80bc080890b006004814e04197000f8075680010202015c001c0a6b3c009c080dd7d0048848006080004f38130080303d4b200014080078b0034d880cc0472a0046245079c00a60325500048450cc0000205ba14006a050b6800f2080a2af006e5c80e2080074502fdc080320813895000184800a08318eb00004880ae08002c53aca9480e44840a4007a0801d710031d08028080173301c8608026772874003008003b90129c4800401ed8c00120802d3b000bb880364d85cc00fe0800209080030101f0a1000408013ed00e688803e5e8acc009408000bf0c0b1c801408002f900911c81f2080489b011dc883ca0805b2b00a26c802a08000e90594008042080299b001df480320802159001cb880d8083a5a900047880cc0288100084a5683800a2082580b0002cc805a0a14b0000a,
  0x8a5f0c0034d8885c008a2f16d80086082c7730004cc83760567c0006c0f9108002c08002a100b830802e08047fb00060c800205ba9000040800419a87e18801896e4780032080025108004ff01181d002e15f948002c165fe000289eec50006808007e10023c081aa7881f402b8034bbc017208083e7007cf880180803ad5049608800263c734004013a6ac0006080035f00ccd8808a092b1400e60803d0d01c41882c801d35800620898a5500004c80362976c8002e0313740020080144d012fd4800a08033d30017e8800e15a81400b2089d519000018800c080136700165080e4197c280062c8c74c0018022db40378ce91ec01ce08003fd01c8588006080025f029d74801e028be000222e9aac0018080038b021bdc80360816a5f001f80800c43d95800a80801db700175880320941b4002e080007108001070520c9403e,
  0x8028030007a080880800059043350803e275e6404a2080295d0bc9708122085d9c500005c80162fec2000da08575b9000254807e273970017803bc400020080009d360800802e083aa0300068480cc082595b000204807404befc0004adae7c000608002bd38fd3080246a9998009608285c50005c48036a0c6b0002c01b028002a08017411e929c800a0eddb000320430ac001c05c84400200c75a4000a08006d31f4e8080da0fdc5400c649714000d6080300d000f9c80ce17b58805c205b9a400a469a46c00160800119a30200801e080017b494e2c811628bfe80096080058f02a80c800401bedc000823b00400760453780020080abd7002f08801e08005f3002594801c03bf04000e0801541004c48801e025e94008a0800cf1015fb88016c72aec00200800d551cb034809a5f6268003605ba940044,
  0x98eaef000020804c080cd1f0014e8800e6ecb1c00ae0803f59012af082c4075f58035208f69f700003c800c12a77c001a08004a3012ba880480815dbd000a28802201bf840012080cedd002220808c0806fe9000658801cb022f00012094655700000c806020829c0050081f1410003bc804e26c3f0000a11a63c004e0800ce551d74080d4070388008202769c001a08017270010a080820850740038081db6100172c803a08e926300001882b82183e8009808030a3074d3880720806fcb004d84820208004cf0061b081dc0281c8027a0802b4b003144800c0cf06c003eaaf9f0004e421364001c040be4000626dff000a42e83b8000c149e70000a08043af000a8c803c0800b23004d1c800cc06f540020083733300004c80c4080110544811c80200800557016cdc80580808281001a7c804a080080500310080a810ee50002a081f4ad0005cc801e,
  0x5b6fc009008082b100028481b4082163100027c815209c5f0003a648804005a080050300c46880300801a7b00b058801e01ff5c000e1c1ed00012068b3c009a0850fb10000d880c80b2288000425e300001408d8f800040803b2d019ad0807e0837b7f00063c802a08000591cea8080b628c394005a53db60004e08000bf050f8c80700458040462080243d004fe080365bb65400680959d6700002c80a80800191080074f01104500d02ef83c017c0800acf5b093480ae08014590065208010080007f10b180803c0809cc1000fd88024083c51b0000c08014080085d002d688028080056500a63880260895a530000d4801e08001e701864080300814227003b60803615baf40042083b717000230801e0800fd100e09c80960800dc70f79b8805208006d317facc8048722a24001a080122b044660803c0800f7f00c5f8805a08006a105f03c80120803bb7000c108004080090700dfc88030080550d035c288044,
  0x8014a100533c80060800f430037a080120801ea101384c80660801337012bb0803a082c18900042c803c080016708001cd01a54505be08ea0590000188032dad82c00060b4148003c08772250000208022086fe5d000114807a063da80022096afbd00000c801808001852d7adc803808003b30ff50c800a0801c4f02a450800ec8933c000408004d50800517003ead0044106954007208005a70286a080280801f99001f50800815e840005a0c395c000c080a59d000f7c803c0800df318add4803c17bb2c004c94fdf400504a5934002a158c48003c08108eb00010080700800209027720802c81f6880072b57b1c0030478dbc0016585078002609deabf0000148012082364d000658802e10fa34005a1a9808003808000b305ccd8805808004e107693882040806b87000510809c100006b326fb884400806971001958800a04182c00240805b97006804801a023a2800220801a2f000c3c8014,
  0x80fa9d00631880603bbf68004a7e7a3c02141451f402be080118300f4808008080142f26bc90805a08000830bcf0c8030080092305ec64802a08009ad002b488054056aa00030080521f000d00802e1b290400320800c7700674080ae08004ff014734829ac3ee10004c2821080018080055d002ad880540800dc7014340804e08014b7117c54804e0802285001098805614ebec00061fa630001601c0140078086fe890000fc81c2081ab130001b0845603d0bc003e080058f0510e8802219fdf4001a08012fd20ef308036080e4010009bc807c080678101baec8008080c941000b54805a0905143000028802211f8ec022e2b49280080d7b4c8001c576bd000560801b370759c4801239284000300b64e00018080429d0053f0804601b7bc007e080061104b528804e080020902b08c801a0801a21000e488006722c0c002a082b3d5000128802a08f391300004c803c,
  0x8010b100ca30807c0800859b2e2e8801a0800c830011e4803a18a23002042b2378008a08092bf01043480c009037d7000024801401aabc00602ac2cc005808018710011f480240801e0704db74810a081cba700122080a2080618b0008b4802e085da8b0000c0803e135b14001c079a340176035e60005a06166400dc024c54003e080007108000f101fa99004e08003a100e4ec8058080a28b00099c803e081949900101080640800f2900cf7880f608006b96b71d48020024cd400960843aff000050813008005038bdf1081167f4adc02b0080099b017a84813808009c7005ea4803e3d0ef8006003dd38004e03b66c005a0806c5b001198804608013af0013d480060cdcb0000e0804bdd00199c801e08008050021888024aec730003a080083300b22c803e16fac0000602119c00b4080329f001a2c80302abd440052259158000e08004a90077548060105dc4003a,
  0x805b7900c334801e08008bd3025d0804e08095cf00bffc801c0800115080039701cb9d000ed347a00042438b54000c080026901811c80064874f801ba080001d080006b2c1295004a0a6d01f00001083ac11161800e059afb8005e0ace26500000c800c08015370010bc801a08000ef08001cf0cad5100043a81c80036bca9b4000c2851a40002080e5a50001c0805807233000860801a11001fe4800608010f3090f8881d4055a300004b67f18006e378d6c002e617370000e081799f0005448064d623e4027208001c107e96880b808006fd206298807a025bec0078744a9400360e9c08001e08013df01153480f6038620001208079cf000ca481a2080fdb70018d880020816ec10008448258080156b0033ec81c808a464002e0814fef0020288018081c41d0000d88048080032902a198804e207bf4003c06918c000208000ad0a348080400800e9b00180080322313940006,
  0xb7831800840dfaf0002e9d70c4004e080285b000f188014080260b024250800a3ef85c00360807a93018090801a05d7cc0016080067fbeaaf08050080a105000eb08082b3f484020a3809580174080011500d95080440801acf002ab8808a0805c0f00664480541fe64400360800c61005f8080720806d390007fc82c806564c008c081c135000e5c8120829c1c00d204315000124e4d140076080204d021000806601fdc400320800f2501c0708046131dfc00120811b63000ba0801801dc700006098c1c001a034b500036b8edb4000a7420500020080034701e050801c8c3da800560801d6900202480a0c96fb401bc57f4bc00320ee3f0004c0813a4100067880783f7ea800548f5ec000e008000b30a25008154078858028202be9c001808ab04003c2098440032028d18007e,
  0x805a5b0008c4823c76c16c000a0800f43002eb08062078e8c0046193800000608006fb005acc83203356a400902637c4000a8ae88000b604454c0024042464000a080319f0007f8801e0b859c001e0802519001a40801e0800c61004d948018da71d40090080049d0b2b848002428650002808023ad0848a080081c5670012c1676d8003c9e8e80019c08000bf080026504675900360803d1b0608948182d783b801bc080008b03b020801094e6c0000c0801b830083e8809c08001750cdbf0803c08005f30beb4880200f84f8001e080300d008174816208003df0cd228803a080076d0381b480067787e800660801e1710cf5c801808025ab10df6480722bf51802540827e690000d0806c01ead801ccda6dc0006e08034630018bc8024087ff4300007c803408011150054248048093384008051eadc00044e61a4001222b1080050,
  0x8327dd00015c8042080387d076098802c0802443002e6080460503f40062080772d00715080d0080018500d6b080020801c1900104c801e07013000e4080003508000590765e9002208002d716ceb4801a0800841005c30801608051c10127d4801e04bd0800920813d830001ac80364cd5780012082380900008c803a08035710016e0800e080da3f000cdc80c0080403100187c80040c98ac008c251cec00f6221f180078080092b08f9d88834be62a000240a9d0800d07e1038003218e7bc001e5abbe8000a2af204003608003fb00b5c8800c080003533ff008006080098fd3ebf4802c08170bd0001c4800a7711c80024084d8130003c0803c0d64e8002a03a62c00e656def8007672f18c000208e1be10000388058071598000c1900b00008040a60003a0396cc000208001c9a36448804808047870075b8817a0803581020ddc80f0081725b002c248214,
  0x1d844028a080064d00df70800a0806ef90142bc80260802db300971080823984e402fa0b83080044439690005402c34800940800c8314d2a080c60804a41031f44819a080042704e76080060804091015f1c809a045d20004a081e6a100082c8066080016f0718c0802262f1fc0024080a56d004d4c802417352c0048101a0c0008082e5b900008c80360802ccb021560811e035ebc0104304bd4034608003d1003d5082180702a000600801bd7181820801608000df0aff44801a21fa40001608009e3005514800e03f3f8001c0801d7502ab40801e08017b31a7b64803e020f18006c080013d13b430802a03b0a4000a0800151119fe88006080326b00585c807a08001eb02cb18802a6344140004103cbc000c06c8f400360d3ae8002608007ed45dbc4802a1fa99801120800d79298c5c81400746a406f4080c0d300138c804208002414fe6a8801e,
  0x801d9f002a50800607288c000a08004c1099b708078145f80009203b9e40006d6d7100022051c6c002664bc400024023818004208316a90004648018107e64004202fec0002408001df33a5688048d23a78001e0800d8500365c80280807d4d009b1c800c080062f4bf5f480a808000ef00ff8480e64c910804980802923005b288010080003d080004f0bc1a9047c0808957006160800a070d04009c0801051000da4804a0870b8b000080802808000430480f0801e082ea8f00014480065a7ea8003c08001f70addf0802a080002f16b354800c0805a17000a2c8002199d00000a2c8af4003204cf48007e08047fb01688c805a08001c120cc6880166fc744008a0802c9f000708803008017e9001a588018080005908001df0a29d900de026454000e56a410000c080074f003fe880040805fbd022d708060db17d0000c080116901dd4880422787fc011008003471a32f48118,
  0x1558bc00145f17cc00521ce12001d604b71c058e5e5c88003a02817c001e080013901b0a8800203922c001608002330197e8805408005812d801080020800acf1c9c4c805403d5dc00222939a000323b005c002805196c00604e63fc0072045b5802180803be300086880121937cc00124b18b000120a894c000a12e5c8010e08000e508f49c80360805da300f270804e0858c0900012c800808073210029748046c3ef28004808002bd015d38807208005f3063bf4803207c34000120997ac008808000b501806c805a429d38033608017230c8dfc81ce0802a890009308060080031d00fb70804a09cea4004850048c001e01a8700022080f50b002de4819e08005db00c510825e1cdd8400740801f51005a74801e3d4ef000360812dd5000a9c803c082c6fb00025480220816375002d18808447a2a00008,
  0x49a82c005008003f5c7c234841e08004d504d6b881f40800fd300158080048825b8003e08428b30002448012080089fb7b88880907307380012b132bc000a01e7800002084ab070000ac811e080023308002bd00d441002406775800241738b0000e16285c003616c89800720bed1400248471440018c3964c00ac08042c50587348036080121d132a98811c037150006c096bf9b00002880220807a69005e1484ec08080470048b48102081f00d0005b8808c071240001c0d888800c6080015b01dd84805608002f50d9e70801848eaa0001608026ad001e3c805a06324000a809ab30003e08039b3004e5c801608025430013f880d8d45608004a46012400060805e8501a5e880100802ba900d7e8806808002a5054b18800c0800ae700bdb08054090e68000691e22c0066082341700085080c649b1b4013801fab4007002982c0054,
  0x8b18d1000028814402d770002e0876cc00621ac950001610ac340078627bf400840800e4b004224803232f008004c09b3d0006808001912c7da08034080018568c9e8801a080275500134c800a1b41d0001804aa00000e08008cb002b54800c224f5c00040240b400d80801a110038f4801808000670c5c64803601a17800d8080055d03ffd880f0080093500da588146025c2402920d096802644d3550000219399c003a2af7380012318fb400de0800d8b0025f880ea0341c4009c6decb4005c0fd79c0012095fb0000c01a1c8003c1f41a0007e08002a1013b7c801e0801475001fe8801e1c07ec00063090a0003c080608501b208813008056830028f880846be2c0013e0832dfb00005480740391cc002408046e502d2bc800408069e3000354800e192830000ab9a624000c,
  0x8003c700c7b080120800d690016a4800e02e910000c08005d5013688802e0ece8c004e08005cb03144080e60c1280d0000048004084018f00015c800c08000d308003770151ed0024388f74001408754ab0000dc815c50b31c043e05c450000a08166e100075c802408002bd060b1c800c080474d005124801a7dbfd8008e0800047080006b0b672540840991be700000c80aa066bf0015411c028002408036e90013208024080015b014688801e0836e81000054803c080118d1b00fc802608abed50000388276194df401920800f07006f388004080012503f5408006080510b004c14801a08175e100028080a83d4590001e090c9400be1db5480038080016700a3d8803a03c9cc000cb9c424001802625c002a080028d0122288026080a423007c3c815012275c041a0897acb0000b8800608087f7000334809410668c000c0800b3f00a104800ca8e064008a08000670268e080b40781680140,
  0x2455800542d2cd0007e45849c002a074b80016a746dac000a4517b800d40800b6502249082c20af5b402940819b2f00128481560800e8f3094c88030080139d10cae880080808b0d000f08801008028d9006318806e08007e132fd14804e080ff2b0056b0805a08335f50006448012d5c3e8007c083da75000540802c08082fd0016288028080631d0008888056dceaf400b408cfc4900001c8030080033b013da48028034254000c080008932a27c80ec0800f4d00a154808e080a94300046880446160c00028080162501563080320800d1309f0ec801c080232f018f84800c44271c0018080064d4cf05c80e00884ae700001c8450081a81b00128c82bc01b99c00480548dc002607a7f8006608ba42700001c8030080733d00924481500801d95034fb480460800a3d048780802408266770000a8802c080010d091a60800c08005650707388046080003d080004f126985006e082757d0000a0801656afe40012,
  0x22e86400080803d1b00fa7c802808073f3001ca481b607b5e8021e0801181003b3c803a26e878000e02c3d400182bd1d4004c084f9c00ec022c7c03882aba24000e080004708004ff058961002a3743e40004082ca4002638c4e80058706ae8002608435730001b48016b8af1000084e5a80000a1787dc003c508914003e080004f08000ef1fdb79005255f77c006e081d203000158804e030aac00120203980010913d88000e073a6c000c0800301011abc813e0a7c68048a0801df5042e64817030f9c400540800337b015b480d060fcfc0030082735b00072c800c0800a930069b480360cfa98004224fdec0030080684d00327c804a0be4f0005208019970852cc8006080008b08007550324610050aef880001c081fce7000a688038038828006c082900001eb2f1fc00700801d530018e48036,
  0x5fa600068080164f002c9080c0147ad0001c094c98005c01c660004827d7500016a1a30c00060848c6d000078805c08012d10030a0802806663001e20ff79c00064add00003404651800120800bcb00d41c800c084a11d00024c80846a2e4c00360828c87000a08808c187390007c3f02e8002a08011e7002b44804e03280800140804e9b00094080e808001fd007b30803c080083301a20880bc244400019c080c8390002b881be080df3d00105480181deb7c0234080263b005e3480160800655028938803208006414edf0480a003fc3c00020800449cb486080162e479c002608004cd003d48815601b5740154379464002408008ef3318b4801e028410000e94b1f40040baadf400c8058d8c000a624a50001808002e31b186081340800551169fb880ac58e36000f02df4800006080bb0900090c80d8,
  0x9b970c002002d3d4000c08936e900001c80100800fd101a934802c0800f4f052afc804e08045af0003e8804e085486f00002c80040a564c500000c8012080000d6c903080180811563005100801808013c3000b7080b613fed4000408000b5080011b03201d00061000043a55af0802a1b9114005c08977c0012080687102212080420802f4b0007f4822c080019909e79c803c0211a4001807a064003e08005cb28d0208064080f46300034882be0804f49014f3480380800c5f0417dc80ba0a90e9f000008804e0800d0100e1a48148080003d0a3ee4804a0b52280042080094f2b9f948078085238500008c808a0b1bb00046095e01d00000c80b0080b3110001fc807ea46578000409954000920800125021e6c801608003b900d1d080060353dc01080800293005994805608005110658788028424c98003e080205f0b0dc4803001ec04047408005fb005d2c8064600c6c002acd4ad800360802e37003a2c8096,
  0x12ed2c00600d4f6c0048080165500949481aa083a8790003f8801e568454057a3983e80048080011908002f9051469000208773c00225128200060466e6000720800fb50016d4801a080263f014ab88100a127280030080c82700490880427ceb7c001a083410f0002308012376c9c0006080f4850004008004080018d12ea78802007fd780018081195f0006c8809013c07800340801669041a00800e0801025007054804c04ce3c0018080029303837c802415a5cc002a080217301c680801eb9b6d40002022040004c08000df0b1198c03008005db003c18801e080004708001cf381a5d0002293948003a2088e4000208945d100005081660c8ea40002080df0900064081120f948c0042061968000c0816235000300807a08112cf000134801808011fb003c4c804604e090004a08000c7036a04807e08010bb5600c083a80800df30014b080940805deb00169884f2,
  0xbad5800220800119037d4c8024094614007a080820700eee880ac5589f0001479f1180150080020b24cbc882a4080061f00c2a08036082284001845347400960801d71000eb88032080ebb1000184806a0ce760002c0801b050008f882b00801087184ea880200801c4b002ea8802e0c384c003e080b8eb000550800a039a440062053528004808000350800047098a59003c11ac10003412340800b4031da0019a3b9e6400280800035080003b6570cd42be044b20025e097b6c00180d6f4400180804e35002574803208010af003c20800c6c63f8000c08075d9009ef0803a100914006e01e0a0001208028c107ae6480420220580024404110017e96219c0114080020b5069ac80180800fe9042a8c800c08c3fa900002480060800fd9000e88805408004fd4b0570803206969400360a954000101678e00008080051b003cb080a2,
  0x86d18f0000548030727044002608027af010fb8838e08e224006c0800f2520db64811a30dc20012c0a4718000c080ef93002f70801e083f46f0004d480c8082801300005c801c0800e0902a684800e08006a10040f0801808046c901a2a0800a1c6df400380803f6501426480400802c3900075c800e0851ded0002c0802a25f76c00ae0803437031d508036023e5400120800d3d1f1800803408007c31d3b38809e0b3d440190080470f00254485bec16ec000e408002e3135d38801a217bd40036080015d01b9888004080138b094770801a08018d70143a4801e9cd8a0002803027000020806b59018ca480040811fd1000abc80f6083636b000348807a3b2ba4000ac04530003208a7e7900001c80123b2f18003a0727bc000c080356f0018248014080159725e464802a0800000078080044302ae50816e14a68c01b0080161b01313c819e081ec47000b3880c408001f301ce308044,
  0x801a6b03fc3080622e62440276080194501d0208010080003b080052f058b0100181f7c10009208002dd05614c8016065b80002a095d9c000c2a540c00ec02e7d40058af9a1c0002080026598280882580846b79000118805404057000040f1f080036082dde5000b4c80200800c732bd47c807c080099b001e0c805a08af30003208003376ad38482e80c2564002e0801997001d40804826e170000801bfe000161872fc003c0800c3100756c80840805fb30078fc809608035410013c8802408008ad00c780801a0f1684000608264000340805ddd00cd6880b4080181d0915908030080008303a89080860826d67000ee480280f788400120d509000060805c47000414806008000c70800175025e25001e0806b270016c880120800a57001adc801208013910189c0800e0800fb521202c8064982734004e080008905a540800212001c004008005cf08a45c80180cdd7c000c,
  0xc5d90c00180a02ead00000c8006080110b003f18803608000ad02316c8006026fd00006080010d0322bc8102026a60001808000710fbc10802a0800337080095f004b250060080028d1be34c8020080062360a99c8052080e1ef0001f880120849ae10003cc8026cfc628008e08271d900077480780ee65c002a08019ed0f5dd88030080c457002628805c08032a700733080060822a530001548036080222104ebc88046080e77f00246c803c08187c0018056274000cc2b1f4002c74ac7400ee22c8a800c0080279d0017b8804208088d3000ce480080803b53000b4480107ac064005045f80c005a963190005a0801ead01e29c81982018fc01a207c0380242080015d080042502b1d5004202b220001c3369d800c60806faf000294808008057d1001ebc8114c16744002e080017f00ade8802c101f0000100800fbb07b2a0800cb25738009808003557bd3b880420802983000d0c8022,
  0x59cd000060777cc0014053534003408020770999fc8074153f94001e0267d0000a55854c000c08001b101bc9c803608023ad000858804e08561b3000354804e08000c1080014b3c23a100e601ad7402dc08017bf0568648294035a74038e080062f1af95880080805615000cf8805a45842c0040080651101a2bc800e43ea28000a080024b05bc8c8002080031d0604a0801626c8a4000601d0b800420802ac5097b2480260878eef0000b8800a08036bb02a5ac801a080637d005950802a02dd8400220a9758000608000830d085480180804307007434803078224400260e0a10001c0800373080049d006d99003823bef800b20804ed1000c0c803848787c000a08019a92193c0803e01d20400cc080242900403c837e0800b4720113082fa3e4bbc00300cb774d0000048258080143b042b9c802a08001370ed8c8801c08034d301a160804802cd30002a080cca300420c800c,
  0x268b5406e41d853c00a208001fd0c099080622cc5dc00060cf8600078086770000a5920740008080175d29a9748016186de000920a0f91b0000148004080705100024c801a0824c4f00014080120808fab00234480042aa20c00503beff40010080222504c68c8060400cd40038080050b014384801ca43b44004208002e7080052f00dc3900144b1e400010080016f03eee08020029620003008000a70d4f80800a081cd1100119480b6080220f00170080d2119e5401960f5f700024105c78077c0803c6b0007d0802208006d9ac6d94800e49f8d0000402eb78002a4a9fc40006081023d0035e8805406d68000683f581000600818c97000f10807810510000061c41d400180826f4100014c800a078b100054050d180054164a60007a89194c004c0809c01002a6c802608021b50010d88046080142f181c5c8006,
  0x9fd9b8001c09f6c0001857ad70003201b48400ee0805b870013b080c6080dd0f00509480660851c2b0000788050080753b003818801e14233c0040baf3cc00149ffe8c0040080912700069c800c080d5400140801549000f8c80d6080224f029d48814a0805fe7000ad4800e08f7807000038870c03594000388fa59000726dc6b4001c098e2c00020947083000010804e0800ed5158efc8034165a14001202faa8003e0801529002a14802e341d300038080260f0194c0801808019331927d080820803e33005bd4806808000c1051f5c8012046b6800720803d4300090480300819b3d000094809c101854001608012cd00d6b08020080446f02ddf0801c080050313a8f88030080085f0090a8804a0b8692d00000480b4080b2f9001c3c8060180df400700801ebb18caa4803608000ef0f4b30809008000533f0a50807a0c6124003417d1ec01b808079690006c48034,
  0x80346d0080d0802401a50800c608000bf091614801a080808f006728802e080006b080058f050f95001a080010f08004a30121d90058080a40f000468805408392b7000120815001bcc001ce08006d31312bc81c208011150f492084fe080854b01014c8074081a20d00052480180802a2f0086cc802e080021d02ddb0801a080103d0337ac8016080534b0074108008080048100604080120805bf30002fc800c08002f9016774801e0800fb3000ed8805a08b5d5700001480408035ec0024a2b2140002080149f01c118803041e9e8000a5e077c000e031d18000a02ff3400622edf20009c084f361000038804612288c0212103e58018c0eab2000420801433001aa4803c083ea4d000064809aa26bd00008089c69700002080c40866b3f0001088002081890100080c803a08000c51d3160800208000f13a46d4804608001750ac1708044201c68038a0b0dac00180ee90c0016080e0b7002aa8803c53f5200014,
  0xaa14c001808024af00146c81c81404ac0148cedf8405b20800043057fa8803c080406d0004b0801403d38800ac0802b1303d4708014057c58003450d8a0001a081d20f000a64801e08c63170000508028080317f023460804a08088510094e4801e08015c106cdf08006091bf3d000014804021659400ea6df9b0001e01dbec000208014d5025fd0802803192000360d7de4000e15665800666302a40036080064d06d12080240a3868000c0b15c000340bf5f800920fe81c004606c5e8005c080884300029080ba0800ddb00a8ec83c65bbc50048623e84c002405ce4c00280815eb300093c800c38b4f400200ff73c002e09ebc8007e0812763002c7c8018080028700771c8020153e0c0054080114515bd448010d04b5c0012083e92d0000c08024080031d02ec3880240233700008cf09200028,
  0x4fcf0c001e0d8aa8003c028cf0002e083263f0000848510081b9650001a4801409388dd000014800a08046f9001428804408a2767000070800a081f0390001ec801e0801e01019d40806808057050004908006bddb440006080179f06602880d60f78e400ba5fd7f800080800fa700123880282fbba800a89c2fe8005c0803509005830803008093d7004010802802ec20001806cc30001e855e34003808032cf0008fc808408560cf0000348016035850008c08078d3001708809c0803d1f002bc080669ade9c021008002394199fc80580b6ff4022a08029870006b0820e080018d03626480a4080253d000cd4829e023d90001e0834c0700084c80122395b0000c0299580006174984001423e43c005e08027b900e568808a0819bb500119480260800e4b0027f8801608000710800199086a25001891299c002c06aa8c01780404f400080801f6700764c800c,
  0x89738500002880580b8398005c0800679005d708016080b951002dcc80260807fcd002cd8800c08018eb21968080101f7d6000687e1270005a03b564001c0d72bc001e0805d190072d880127c485c0056b5887800220ec46c000c0803b2300639c8026371e30002808001cf08002ef00ff610048080007fb27910800e01de7c00280806e150079ec808025601c00e4080004308000c11c208d024c6e3234027038cf2403960800bcf105b08803c0808995009c40800a08002cf022d94805a08035170360d880783c0438001e0800407030b4c80300800397065a0c8006bc4ba0001e0800815023bec801a308d100054b5a27800120804de100f70c8064099f25500000c80b408073570002dc8048080cde5000c0c803608035c3000fd880202b72a800ea6b88640004cb0f64001801de44001e0804b130102f0808a08000b534f6d480cc08008235365148030080263b00c2dc80b0,
  0x80363b000e8c801e08491d7000218802408022ed010dc0808e0800577060c0c80800808231000524802e1ca08800300a8438007e082b6c020c1dbef4007010be64001e080416500076880060711240018b8bcb4007808118e50014ac805a0803bd70019088008416528000a26739c00120800595014eb0808008002a509ecb0816c083fa6d00013881e80801c2d138e18817e143b44004e35d2700108133a40002c0814fab0002188084057620000a01faf4003608004272f8920801401d3c8004e07ad2c001e082bf6d0000e0801c2a3528000202d194002808000350a64c4807e01f218001a080055720878c801008000c101505482f00802f8104d93c8064043e24001a08003d1016988805a080165504294c8090bac89c009407bc3c037e08000ad04afd080567ac9d4001c99458400b608003fd444620803a1b1524007a,
  0x807f6d0116d4801c829494003e0800e5d00e2188052046ecc0002c1c3f00022083cda90001148060081810300057c80080dbecc00760800139080018d1bdf51000e080091d0036d48028080004346a9dc801a4319300052094722f000024802a213a0800060801459000e4c801e080bf390004b0801808048ef00222080180416d00020b4ebf00124082ae47000558824c0800167063c90809808005270057a0823809e430019203243c006c01a52c01200803cf10090fc801a0268c000420772cc0028080051700db9c80080800c91002414801e08016bd0228e0800a2b9554002c8d28240024084845100004480360800593026900800a0802ec1016ee4807e080110b002d9080927d0f54003c4541a400cc080122b1f897c802e797fa001b80801723274c1081a203ccb400da082f2800160800c6d4fdc04800635a240000c032d4800d4050e00001e,
  0x800a7f024e58802426b6b000d8080016708003cb00efa10140d5a3a00172c7122c0216080465d02bd7082ac96fa38005033a58800520806d2500d08c80262e00d800d20801f8505e7e48042398c00005a08019a301109c8042085bddb00008880040741c0000c080004703a72880903f8e08005a08000ad01bc848026203828001608912d1000054801a0800cfb0087c8803abf3604000c080431f001a7c800e080082301628080c40800a398c8f98802c08070ff00586080060800313038aa48120b1c04400968a9c5800d20858f7b0003048318adb36c000a0800043080028d0396c1050c09d36710000088028080393d01dbf8804e16b084001801d724000601b30000f0116160000c467ad800206b3d28004e08031c30004ac801c1a7084008003088c001071cf34003c19b54c006e08003f1542480804e0a71940030080138b01480c803c,
  0x699d8004417d1c0002e080142f000eac8024080165508d93c801e024720000808000d319b5b0800404fd2800960292bc018608021590207308026082312500008c80304df08c002208001250fff6080121c776c0018080032b1b744c81980802d1f0530948012089e4c7000078807a08005115a9bec8010a0efcc001a08002a18c3db08090080c317004a908006080221b002294801008060bb00972c800e08062d70005f880e41b4580025e4f4d1404c86fe47c004e724c2800700f9a68007808000530974e88030cf83e800d2080035b0b933480680823053000b8c802808005650031bc803008001a500ba848002080269f007f408022082d08f000084802008002c504ec8c8052080015d01cb7880120801f9d000ce4801277b65000140804eaf0009e880522ae3c400ea08007f7032e5080ce0847a3700026c80ee080cc23000678803608001fd0576cc8014081794001208001251b67008034,
  0x508764002a0822921000120809255152400421c2e08006008003b3013bc88064080050b54d170805a081b9470006cc80b601d2300012080089b036d6c81b608017f3007b4080180800377007010800a080004f21d074801e083b09300054080300800043080009503c961005a0b2c1400482aa704001e08015c101476080fc08e4c31000048843808b428700004882302e973800060802443013484800a5dc348000c08008699938a0805601d0fc00460816069000198802a600144004408277e10001fc8054a2a444002808014e7000fcc80240800ffb005a54802006d7a4001c028bfc001e056cb8002c3f5300006a0817317001d7c80240296ac01040801fbb004ce4809c0804111013ccc8216080060d062d8880b408013d90329508060080a805009b50803a08003f100663c801e08006f705b1a0800608000a708002ab05e1ad003073328401325a10b0035608110c5002b6c80b4085bf9900002c803a,
  0x805eaf000540801e0802ce901f0bc806004fa1c0006080fccd00016880300ca1b8003208007d307c34c804c0800829008dfc803c08001c9206904802602e2c8004e0f3a3400b406ddbc02a6082b6f9000cc8820e06afbc01040394b4019808000890221e4815c0926f7d000014807c080094d052be48026080025101fd4880760800a7f0bcafc803008f47d7000024800202555800181e0688003c080028d0464808004054648001e080183521e214804808003d1a9770c8054080042700ee8c80300826783000414800c073b24001eba10b000080c8440000a2da20c00f808001af01ec94807008010c109b0ac820a3eb1280008121af8001e08013f30038bc811e08843ad0000c0810e0b2e540158188704002e89be48001a2a6dc4001c08004450037d4804e08103bb0004b0803220911c03fc0802f110008d4805403c3bc003c093999f0000348010,
  0x1ff8000fc08096fd0006188054078ae0003008002091375808032069ddc00340800b9b00ed0c801208004ff002f10805a0805a850025a48002095cc800c6083ac3d0000a4803c08001b7019b1c825e08124b5000f88829e0800f07002034815e04a5a000360804679009784822c080041902a66c800c3f0da40078080101f00111c80300800f29002bec8156093a0800140cfb2000580800f4302e23080180966c00012080de3b002184804ad4e858001e0802195007d54802206f048005c1f47d00004080e629000138804408006410032c080c0679b40013c08280b7000078803208020110261ec82704fe08c01da0800b230030d081ec0940a0d0000288034111a500066571d64001208008ef23a42080240800d3d057168800208000df43808c80121e78d000700820eb50000f0808c1838c8002a080cbdd000e14802432be440018080d96f00644c80d208070ed000ea880c4,
  0x94f9e900000c800208001a3009d58801c0879f000020803605025e7c801e0800a9727bd70800c080804b0079d8804608012af0223a482f4083356b00024c810e08022f70055688014159b80004c08005c90337c880960806e4500360c800e080008908000d3025d21000c0bc9080054080305b001d20801c5a229800080368a8000c080151100d2808034024c18000610efb4000808008a55f145480be1cc98000a40223d800fc0806d610020c080100b766000180800d0306ab9080180800581236dc0801402a208002408e8cc30000108024087b59500002881ae062214002c0800599002e3c81bc0816361000af4849e080fb0f000e6081363efe2c003c020f9400200247f40028080e3110050f4803008000890201fc806c0805ba30016a480600db174001e08009ad03de488060080e22b0008e8800c956d600092080038b0902e4803c1d420c006641057800160811a5f0000e48006,
  0x70518009c080060d002e80804e08050a102d81c801e331b1800ba0800dcd162e7c8060080033b0164c4801e0800d8b00c70881b20810b5b00099480de081bd0100039880340471f00006043194002406ce04001e890fa0003608000f1080013709fc6d001a08c18af000080804008001b774ca0080b4080321700055880500dab5800460a0d7c01220806a91004e68806a080106900659480720ef370009209f2d4004c0800419a1a39c8030080008303e1b4802a08003139f1500802010b34000460805bc006e08016e100609881900803d1f000af8807a080e95100010c80a8214f4c02040812e7700016c81060800167209d60800e357aac0042080dc310015408028080007108000a703ca5100140803a030005c880220820e4b0001448024080551b00378c80120824e8009c08001a31fede0801a2807e40028038694002a08002a1080061700dc99000c0d52d000624afaf401ae0800ffb35a6f08402,
  0xe60e800068e6c5c008c060394029a09457004c208017b9004964802804140c002470809c0008087d64002e081b0e50015d88054082665700012080b40800be1052488800808003cb007418803a0a95bb500000c80ec08327d700025c8046080028d480b10801808006ad016fe0c0141a9dc80004080076100a2f080121951a4000e09095a1000010800411b998000621cd2c001e080685d0004e080ea082ffe300044480982363ec002208128ff000df880183f256800541b0780006c8acf78000e05045c004008002b3005904800608000354431008006030f84006c085d05b00015c8056d69cd0005e1091dc00ea4b9ea0006c0800c8302d0788012080143b05e884807408b81cb00002c82ee080a05b0005e0819e09d66401f807f604004e3f608800160802f0b004a7c80124d875800026c76dc00528955600054,
  0x80132d1cc88484e208025d90077d8806c054670000c08004690364e8803c08001fd08002e300f5010028080065b01329080440800a750015e8800a0800d03434334807e090378003001e13800020827c170000c480060800a57024a188030338af8001008043f90054a880ce4e25b400221407d8001208416ed00020480320801d390036408030080bbf7000be0803c081b7bb0000c880fc1546f000c40f9348005c0803e0501d470803a080275f074c1c806e0800665043a208046baad34002a08001d3026e8081da0803469011ba480d2080035b0800427006b890416080363501912c823ece4d80000808011d72b1450809608001cf00d654802822ccec00020309b000c61c4254001008005db03165c806008000fb040df48006080134f0070088068080022d573b08802408013f30056e08030386f0000603bc440007c10dc58001401f12000b8058b90000608073e700105c8002725060001c,
  0x8004b12fe86080085716f0001e08066cd009bec80700806d9300021c809e0812253000148810008011a500685880e6080665b000784801c23ac3c00202528d4001c08027c10065dc80320800b893b8408809408009ad5bee10806ea01fcc01440838bdb00005c805406efbc000c080107901b634802a08001fd00d6e8801c390a8002840ba66800b20801de10d3d04804e0800fef001d8881940923965000010802802dc000012b53be4000c0800c950025ec800624b50800260800d0f01bc64803c08037450020cc800601acd8009608002dd0062bc82e074e6a4000208037ab0009c88064081e3cd000330814c0f83d8000605f17c000c71eb14000a080003b05bb60801eb4cd74001208000110800059b40001005c0558b80010ca6c08007a0a1b1c005a0821fc1000280801e29219c00460800985004308802007dab8000a0813e31001b9c822e080151100f70882ee,
  0x2bd7a0004c06ce88000e083ba4900018480fa08724db00004880c00627a8008a06c0cc01c408008cb055844801c08007c90028a480380808957000b74800c13930400300801e8f001b2c80420345880132080121f4430cc80ee080988700e3b880d8052848000808001a3026918806c080630d0006e080700cedc0005c080093500a2e8815cdae93000b4086b5800fc08004a9043e50801c0800d2161330880142fb910001c0a7508002062b0b80042dac684004608030d7002cb8800c08006c501b030809808ba1cf000040802e0add9c008655af98024a084f27f00036c805c5141a400820805e1b0055c880e012f4280018af427800a60d2dbc0108080134300162c807206223802c60800ec3001d6c80580807fb50086c4801e080df1f004920801808007570070508026062c2c008e116c88001e0805d3d00a2b4801ac701c800dc,
  0x2e9c0000a08313d300006c80900804327000f0c80d20800209494a18801862cec80024083f5ff000090803c905dd800320802eb700287c800a08047c300150080420802bf300081c80180be674000c5d2f6400180800c5f0555fc805a0831b2b000390808a08010f113506c804e080004908005f3044521003c08004cf16000880b405d8400026080247f0046f480245678d4000a377dd801e8021418002e08b2c7b0000848128080074b24b8348130080120d001b3c802008023450763f482165f5c7003d2082bb07000a0c80962f1d0000283ed6f0000c211cf8000e0806241001b8c802208004a9467a18802467aaf00066080010d17f9948050143df4005e080006107204880540800e2f0010208014067288005a0806a07006b9c801e58bd880142080013302d7bc823a080011b28785080180801ad500c720801e08012d100fc5480060800a1f019c08800808008bd09ace8800c03ff700048,
  0x2517d4009c154e8c001e080125f003a10806a02f6ac045e0800d2106c440804c0802a4f0431588018091968001401f030002225086c003e080312d014b108036033274000c0805a2f0005b4802208005290db9d8800e0801fe70dbb2c80881eb6340054752c34000208132f1001130805e081116700258c8044080308500547c80068769e0005208027b300083480022f6eb8000a0809f05008c94802a091350001a26348c003c0803a7900c45480660800cc70017a8808a0801f490164cc80467011d8002c05db2000361bece403d8080b0b1000c34823a0e0d1000ba4f096c000a08001250800409031ae9034408008ad03af008012080c15b001d8c80100f1614000e050de00010080013d080016f010f8140200800ce3011e4080460677dc00185c46fc003c081d59100009c8006080795d002d00804e2418840042080108700d26080082842300048,
  0x8913f30000f0808008002f555be3080fc08003f5080099b00417900de04dc8c002402314400be08001c90711a881a07c07a8006a0364d400800e8a0c002e3180480060705828001808072670002e880ba08002f90b52fc801eb821f8003203cfdc00d2080051727bf0082d4381a6800c208043cf000b5c8010081e4c0024ae978c002a0800185099d9880500517b8002e08ce8c0002754ec8003a4273bc00561dfac801120800d3f06347481d036b9e4006008001a500a88c802e18f4f800269647e4012c4498ac01180814e6700048c803e080095903e43880100800aab0144d88002c7ed84004642ccd8001208004e146ee348032046690005233315c0030446a24000208008ddb1a1c8804c78c09000020850fc00a00c5db4016a02043801ae0800ef90640ec81c230a4b8001a,
  0x8002f50800595004da10002080543501157c807c081066100504c803e22d198001619a52c0048080010d016c8c80c66487e000086bcdd0001e080015b08003b900e115001e080006149b8a88048080b6d70001a8806a08004a300978c80324e99500036231274005808019310168b480840802f2701b47484220803491020fa881a4100004338cde080346a41d8006002cfe8002c08094450004a080240800c9119e988819e04f39c008808036d100fbac802003208c00347fc134000208095b9004ca080be059d0c004a0801297018170800610b334000437eabc002a027768002c5a04d000300800755002b108046134154000208002a100fca080a0143a6000cc101ef800a20801a35006aa4822e034d8802b40801613006a408018080006d02b030803c0eb598000abd246c00506529ac00060800337004b288004080038b00beb080420e9dcc001e,
  0x21cdc00d20801e710039f880300800a8b35b3e880fc2da4b001668a62ac02c6b7df280024080a7b90028d080280cf42000320801f85002164801008001bb285a14801408016bd000b2c805408001d302f804811208011d10041e8841c0819df900023080340800dfd0d4fb880480804121006c78802408007cf031fb080080803901003aa0803408071630007088012080690b0002f4805426385c002a08007550c2c88802c080143b02128080540800821041ba88016082a35300009c80080cdfd3100000480ca08003d10157688024080051b173f40800803d5100054081560500095880ee080031d3fd4dc80362034c0004a5009fc0060c0193400060800115a76b6080726bc29400d208574804c00800fa10154c8812e56e324008e020520003c0cd69800240800bb9001860804e024ad400ea051cf000a801ad6000620803607001354800c3eddfc0028271104002a,
  0x8032f300531c81a0080083f314d1c840808025ab00265c810e0800e9b007dc880346deae000080800b29012f70803a08034ff05f43c8032056c6800420801c190b8c6c8072080bae3001bb08010c8a21000602ab430002a08064f900051c800218e5b8009a080b1bf00a8548042335b2000c80811129000850808201b69c00868c2b40002e24bed400ba030390003608002b30862d4802608006df0023a8803a08006833731c480022b99c0003a0801f010d2ce4808470a37c01f2080011b080080f014be1031e0802da1003c2483183d7dcc00024534d0007e72ac4c000c080df37003b9c801c0324e4001a08016f9001b70804e0c24f27000004800c080b25b00a3e4802404ebec00220ad3700038546140004809146a70000108034080041b2a96188008349e88001c08000bf01ab80803e02d18400464ac44800120d4f1c009e0806409001aa88066,
  0x80013d02367080b4080065b01f96880b408004630a7d6081620946d401d67945100160080061f054930800e080204002808103f90039248002080000d080007f187041002a081d56700021480460538200014080015b00b528802808001911517b88024080032b075ea080b0080b9890004c080126ec8f4006608005570137f0800a7466dc0006080008b043cb08002080da0900029c802a0d9f78002408935000360812d910000ec80640800ab5005fac8698202064001c081399f00030c80d201b5d0005c39407800300802513001f1880180800c077c82a88018080046902bdd880fc080035f009a6080040800dc711dfa8807e0802f050a887c801860ae0c00540983340060082c5eb0005ac8006048a08000834509800060ebbc4007e080018d0109a0807c080184d053f5880380814dcb000118806408032cf01e0f0800c1eaff80014080027708002e301bb51016608016d3004d1c80de069fa8005a,
  0x80167501061c80c61230c800100800b9b111498801e08099470041c4808005c144008a323cc801300801d53077d1882d608018d913d454800208002e7156578800c0cdd3000120335840030a021ac000c99dd5c00300804799001c34800a18588000363394d40056080156b0186c8809a081183d000b94802438c9940048080045d00851480022b1428005a086fa9300016480040802e0107dc64807409dd2c00fa0800d81052d4084ca07240c003408011270d40dc804e08001f70516a88116ab98e401da76e718005a3607fc002e5a334800ea080132d0a8b34804408000c7071a5c803620efd000460806d73002a848062080028d029920801608011d7157074801408006790c97cc80044f005c007455bd6c00401296cc002c0803821034b4c8028174e4c009e08206710005c88106080401b005454806008054b300176480842ffdb4017a,
  0x66a0c020a080010703c65881020ae824002a163b20004c8d6fa8002a08011d100687c810a08326b70005e08004080040f006fa880240432f0005a0806b2300084c803208029bf058da880d2061c64007c0233f40134080076d00a3ac822608006fd19d86880201eee78003c0801ad5005e3080a0735bd000b40c53e8006608001cd00af74800808002ab00d69480101987440384082d79300033c800e08003c7067988802a08123fb00380c800a080006708004ff07f501000e38f6a400060800655005c7880060807efb0008fc80040863a0d00009c8038b9c864014e05e60800ba080121d00bf7c805c6fce140006080205100088080d20b1f34006023b0b4000a8e27f80036080eec100036c800208070bb002af880d008036610276d8804a080006108005090602250028082934d00015c8062174ad000f00800a1f001810801211a3f4014267f54802760802d3b014f648014,
  0x800935003ae080a4080052f2e3e88803c06f2600016081ef6b00051c801a08008277b7780801c0818bdd001db8800e080009d12b99c80a0080137b001a4c800802f92c0066238c70003008003711b067080120800a130613fc80104545b4003c0812f0100177c80080806e7700f9dc800a08003d10800617007fb1005c080052921c688803cb8b6200042080057726f9bc8052080024b0411a8800208002b300ef6c818a080161904a3a0805c0831f805d675a8ec00b208012cd003108802404adf0003273d98c009623a2c0005405f4e800460804e91013374805601a020002e1729d4000618c4c80054081a681000390807477e6d800288ff3b800620802063022c648010080364d0045b4802408007cd5226b480bc3414f4001002de7c0018080002b54b22c80c08820fc02460800527096eb880603d3b1800320800649005aec80240b798d300000481f021c0b40020,
  0x1d3d480084080285d005c70807ea080fc000c080155f000edc8024080b0bf00015c80024c7a700028051540002008024dd00b600801008c9a3f000060807a08002650861dc80120887f31000068804076b978001e1b72fc0012080153d094548808c02f8f00034080356501a23880209d6d080054042c80002a0800b8d15d45c840004128c0014084f6d500010c804c108984006607b0600024392868000e28439c000c0a96940006080073700c8c880340257d0000611ab4c0084584b5c001e080364f040ce0803002d300003622c0d4002a080018542bdc081e602a8dc0002080059f03d690802e080095908fd84801a0449e00006bb51340016080077307894880323575e40024080b28b00193480a004a07c0420083066b000504836014400c00563fcdf0002460515800780806b89000938801c,
  0x800551005e60808a0800bcf02086c8316080023b040320801801f830001a080285109fe1480160494d0001841b2600018080ca2500423080a20c4b6c004e6edbd0051e01a2b4000608017e1008ab88132443824006605fe1800580803b210087788014080c1e100014080048d8ec800060812641000fb4800c080065b01932c80020800b934aaf708042885fa4001e09c59000a002445000140800b15001a688294080c4570001408096080417b012e6c800401ddcc00264480c0000615f64c00460f41b8000608017bf001ac480062112900078080a2890001e0800e0372ac00821d1180001e0802c35002784801e0809a9d009f4880300800c5b00aa8880ba0a30c4b00000c800c5020bc001403d6e400160808641002808802a08000fb0151a4801e0801849001a88802c1062a001a4302f0803c0761e8802be0801bef01e62c8052,
  0x896290016e0800eed0a1d4c85ee080587b0056f88010080429d015bb88006080048b0e35bc8066d3986000481c2b10001e08025b100884480081edabc004808001c1009794802e08017e901df8880180706380042019f8c00124b66c00032080841101597c801002d63c004a044f680052080013d0156e4802a3f18f000380800af30f9440808808005db03cbd0802408007bb04a53881200800407003dc8808c0800b1b02cd50803c0800f4d0027688004b671b00050a79570003a952d4c00b6080010701b9b08670a992f0008a85260c001404a59400187da97c006c08004b11f64a4803a08048550443e8800c080089f00816080321646e4000a2ad2a8001408034f1018c408022082b61b000174801a1d8378001c0867ca3000030800e0e6d2c002ec38a1800960bb9ec00901c8ef4001a436288003c0340a000c0,
  0x395b400460801741003600803e18f664001e09400cb000028800408166af000840807813449000362357f400023b1be0001e080010d149204803cb59bf4001e36f1f0000c08007cd14b448801e0f03ec0048080006d0800083093efd00b408008f902d164810c080047f014fac802a082cea50000a8808008427800b2080f72d00012c83720807415005310836c2de9b8002a66cf240062149f00003c088b16f00008880240801ce10169c0804631d244000810246400120800c5b48a58080340529f80002341a6400121c3c3000a8a4d620001c08020b10013988006095091f00000c80aa0800e09104ab8805408052ff0017e080780323f0002a08d78db000014801208001851f6538800608003d722e394800ac63a080006082f3390007bc803e080150b000e90800a1e40a4005c45b2ac0058080481d02c52c803008003ad005dfc80e024209c00d2,
  0x8c944f00009880240807f4b015a40800a0800aed9050c4808608ffe0000408004cf003498800e15ff1c00160800a1f0053d080a8080006708003a10330010002080c59500032c803c080169304f3b4802208002950087c0803c074088000209975bb0000148112080006d020e20803208020ef0bc17c801008016af026cdc80180800b514356e4802c5cd91c0060a3468c009608000c708391881e481e220022208022090047ac84f40816abf00104c8006098248000a0c8304002408025810363cc802c1906fc001e0851db1000038800a04dd6c002a080013d01d5b080200800aab020050802808000f1080010705e5c1000208ad7df00001c8006080c8570090b080165df5dc007409febc00480805e7500439480820807357003048802a027a8c005cceccec001809e6fc007c106fa4016a08011f532120082520800829118fe480e801e8ac0030b716a4002076f6c400040801b2f01425c802c,
  0x213d000f44c285800200a8ad8b00000881bc0802d4905e7f0801008030df01bcf0803c080f8f900097880bc32fe0001aa29afc40004080c0370044dc80140914c7100004480be134100001a03304c006a01a7a8003c0808d0d000480807e02c40c004e08002cf0800455009d690042086cd4b00002480380806d3900913c803408022210181bc8008027844002208130cf001cc881e80816c9100018880c408015490214e081800816e9b000660800803e350002a08203810002848012081e2290002a8807008000fb085de8804856d4f80060080013908002e703dc99007a5fab5c006c70c024001c0801cb700f93c807a08078ad0005f0805802b08001d608016b5002f0c82e6080503f00769880080c67a8003c081f13900098080460800745007e248024080b49d0009fc8006080a213002ee0800c080010f01af288060470f58001e0800097026b2c807408054410008cc8036038cf802ca0ef8b401ce,
  0x8009c706345c8104080d59700017c80c6080cd970001c080541aa62800840812ddf0008308004080035b004c98804a1d13bc00480801ebb007204800a02ebf0006205ed8c006a0c2d7800cc58afa0007e0800493023de4807e1aad980038080008b080076101c3b900700641e8003c262fe003800801bc5003820802208168d90006fc800208023a70d6028807609444c3000024803e08014591bca7080768ad05c006e03731800460801529059e2c8354087eddf0000e4802cc7d1ec001e08d2967000020806008021d7016ea0803c080139d009118801e081348100010c802e080358d00285080c80800511003d4080520460a40006080bcb7007a7080320810e4d0001b4802a2160880004238bf0001802e320000e0bea9c00b4080075701636c80dc676e6c012e01a58800e21ed58402307d6414017e4e8e68001208006cd00d854807208000c113aca08158,
  0x292a400260800e75012f9880b20805c2f00405c80243bfa540006080017b00d5c0803e080e177000be48264083cdc7000134801c0208bc000c080959f0008f48036080609d002dc080840800313035b38801e03bc0400506a965401300800a31006c6c80b00698840534080591b0005d48028981c9c003008028030ad82c801e0802e0d0986e8801207410c000c08007c3008ebc800c145c5c0006080085900862880240ac0e00086056eac000a08002a5022e00803221182c0016414510004408118a90049a88004080312d000a20802005ab20005a643c04003a4b4938001a080401b00589c808805e1f401984c8b4c0026411ec80030888028005208001670800469027aed020608002a101dae8800a025f74008c080e5a5006e2c831874a4b4023832ebe400380ab71c00100800ab50032dc801e080009505799080080800223013d008016,
  0x8056170085e481f80804bb3000bfc8012022d08003408001e70ea7808042052344001e2a96c0007208001fd01afdc80a808ec0fb00003c806cb76c0c002a080518f01cf208012080017f124a4c802005fb7c003a0802c170b6da881740aafa0004a024b2c0072418558003602689c00100800fd90024e480020804fdb0007a8801e02e43c0028080075742c8f4804a0802bf300054880225f757c000208010f106abd0803c04cdd800be080c767000f3c812004ece4071c0bfce4009608179830003b880040735300048031500000608446d500030c80720804f910003f080545e8498000c0801979143250800e3eddf4000608d83050000288022c751d400380a1b2570000148016080c34f0095b8802604e82c00042c84640006241c3800a213dfc400260848e53000118800c080027702b7c080125c30b4008a080142109a5e88022,
  0x80848300345080260833443000124801638e728000608651e300012c806ebd02900078080ab050017c080a00e088000e4022d28003e1f462c008a0a2178b00000880780800c5f004708803601c184000a0c5bf8009208002090414ac80103a40f4003c088a0dd000114804e08009a908eaa081100801e7100cf40819008010af010da0817c080321d03dd68844248612c0030080016f08002ab058c5d00063aed68005c0803b71005c80801c088dfad000138801807f998010e0b514c004208000d301366880b6080aae9001acc803a0c2658002c0804d8d0043c080420805d95003934801008c689300002480120800dcd0a78988074042a10004811300001ec0800577147f9880a008006ad014ce880080800a61015ce880180801cf3000e088004066360001e09d17c0032080008b0e32008010080002908001a5140d61001e080af2b00530480560820fef0000c880d00804b6d0011b880c20725e4036c,
  0x800a57425a4880140800f2505dcb0805235046c004a08017630aacd88058080303b0043c880500800755037388809c0532d0048cd6667801aa10001070e48d4827c080ada5002bcc80040801f9d0018e480360f72a8002408008ad00f6f0800608065c50108b480060891480012080074b005ed4806808005d103cdf4804e08003ad00845880820802443058fd480180800cf7001944805003a60c001002d744000c5f201400380550240150274a8c000a0bf6e8001a0805cbf000a3c81ec080040f1343fc807e0807a2d0028308022033da40012499f08002a6cf06c002a0803373026f4080120814b8700177c803c5b75bc004e01d808012c0dc5f0000208000713c26b48048081c20100190c8006080001f080006510955100180800a8b184d60800409f7080590080085f017ff880160801625020e7480240800d8d08ab4c803208026ef0f74e080640808341001d8880fe694ec40046,
  0x81460300030480e2080cb9f0004508038080030562d7c0805a08002ef021494805e08546590001b080ec080048b00890880f42af630044c08063050048e8804008022870021a88054081d5000380fc1a000040db318004e08004a900f384806c8c88fc00ae0803925000648802405544000f20328fc00123a5e980006a7683c00240800481011774801e08004c12910f8803a451be400ec03121c0012080064721bcc88094080156500e5b08012080033d01119c80920d9f28009c08015b501abd084bcb8b958002a20b244002808002a1d705d48092080175d016990808208002d701ea8c806603d98000f00800a93006960805c08037f70342f880065e40d400120800b8907cc58801602619c004e0800e570031508054080016f0a4e68806202ab5c003c08157d300080c800c081e143000a9c802a080011b158ea08010181c80006c080107303652880608e51f80018,
  0x808cf3000fd480b4411cbc004e08001cf09fec0800408001a301927882340800b5101389080320801b0501292c801088875c001e4f60b0000e2cea6c00480800a8b0ae664808401ea040094080039704a394800e0a442e30000088042080103d017c3c806c080cea7001f3c80b802d8c400840800097024a8c806e0800281014138805eb684ac0096083a253000300807401d06800765984dc014c01bbcc00600816bd3001acc80e457b044055e080111508b030804208c987b000044800c03767c00720801a21010e10807e080715f00cc4c80540800d8d04e01c800a310b180008229fb8001c0802e2500ed30803c0800125080032906f10900a208150a7001794806008001012806ec80500c8f2c00400800757035d9c80120802ec101f1d080540309d8003c08000d3019590801875b4c000060801d9f009a148018081f46f00096c80380816e430002fc8022188190000c0808acd004e488062,
  0xc4a727000004800c080330701b27480d008060850235ec839c08011a100bdb4805608e00d10000108022b472cc003801ce4c001601bf3000260826fc300055c80060804879013b08806008697bb0000c8800c0801ac9001ac080ee73bc8400620847dad0001a08034080008b08000f1505669025203a16402de0800edb005188804208012790f595c8022264150001e0801543003e04802a75eb80002c8c9698003c084f40900029080a8080dc2700016081842123e80044d38cd0000408010690088f8806e1609fc00280801183003abc825a08014e7011c98807e0413fc00040834bd700018c800e08019db0884a8800c498e5000820800d6931895480127123c800c008032ed096d98800e0300640060024e8c003431962c00ce0835ed900006880342709c003240a21c80038082d2a7000848802209b50c500000c8006180d0800080db818004201e9ac0030,
  0x800151061ddc801e0801645004290800208034f10008a4802a08522d700003880420801381000f1480340835a7100015c808a07249800142b8e50000a14c01c000cc3afec002608005515d4a0880340884a0900003080c04288b0006eb6c74c001c08000e501407c80600800107075d748090080c4f70058a48096080340f000c9080f2171c14033a1046b8005c0800097080071f024f8100460800f4f004bcc80200477c4004c5f1b1c000808005930f115c827c0ca0fc00060800de7001018822e2e0ef40060080b93900100c802e0818e9b0002d08066085d6b900027c801203dfe00014593fa8001c7932c0005c0806faf000a78803a08399f500009c804808cfdc00c222cc00002e0801139001b6c8036bcfa18010a0801b91001cfc8154080c97d00012c80de08003e5080042d011041001e08002690083dc80420800481080051b005401001e080009d08000e91ddad50036080004f07be888080080a8fd0001b881b6,
  0x800233024654823a080017b3ac5a8805001c56800ba022a0c0006080393d0019d880060823a650000dc803608000ef02150080102ade60002c1fed78002808042b500ea18803608006a30023348048080055d141f5480b608001eb0d793080a2081c03d0001ac80280ec19c00386a0004003a09e20800ba080310900bb1480384efa34006408001396bd7bc812e08010b1000fb0801c080085902f14880480805a0d0026b8800c080026b1c335081b8134800058816cc90003044ba30000435bb48006002c418000c83f8b0001e08000290d841480020800e95006fb0800c684028002808003290080888038080023b055118801633e124000608001bb03c12080540c4a28002008016091ff628800a08035c30011f48006080043f00c918804808018670ad568810a0cdc0c02d077fa4400280a9d4c002c080089b00c23c80300805e570006f4802830bc040078,
  0x8007570032a4800c080f02b000974801608006233788d0803208003cb08003d10120dd002e0804c570025b080066d004400ba08000a70854d0809e0c3fc490000048018080084109c23c800a080085f00bf708012080444b006dec80360d87800006080ebc10003fc805008000df0cce84803a1511a0003c4a96280020c96e680198081ba8007e0800a6132c894803c1d40f403baaf89b00204080b44300015880e40826a350002c0804c08008710084788024081dce10001208006a20c240012093e100048080020b0d0020807a0800e2107889c801008009a300f444809051648c001206ac98001e2e7d5400480800c5b2f1504802a080bd710001f88054080221b001500802a11b50c003e02b33000a608011d1000d2c80363e9598014a093834300002480382d7cf400340551f400140800e590b606c803601d2e8009a0d449c0020080036d02a364800c080406702ac7c8370,
  0x196040003408006f7002268804e080c1e7000fb480180a4e8c0036073860005a08958c0066080035f005be0806c90601800ce019e44034e08005b30117b082b008005113dfd70804884a9e00176022cac01da080022d026e008024ccefa800180800679038b28802e08018770893c4802608095b701006080de0801e6d0392cc802208026530008a080420800101080022301d245001207ba38002a080e683004104802608004bd0c633880b208001eb04e26480488d4e54004406eec4009454c4ec00980800fa70013c4803c0edc4c0016034020000c0e1be80078080025708004c70098b9003c5a08a0039c080751f0002b886500806e1701fef8801208185c000a113070000c4527a8003c0800469003600805008003f11fb02080223ab564006e0869e1100004080160248c4000c0801ddb0304a480023d032800361e2444000a958ed80032,
  0x800425b929688008156fb80018080762d005308800a080111500474c8008080358f0015a4804024cd7400440800647033fac80c6080060d0171b08096040b140216080462700087880ba6b75ec01120209a002d008001b1080037104cd4100f80803f8b0387d080280878cbf00018080121cf2b400960810b950000f08018080024b08b8008158080bc33009610804608001cd0092ac803818df7c001c080094900bb5c807e081202b0002a0802a080b4130049d4805a02b5480026080017b2612fc8036080002b052f60810e0800f7f027b8481360b3bf800620800ef90cad1480905f3dec003a364c8000080800a31016670806c0800191093638807e053c0c054008102290013e4811403437c002e080059508c89880504aa17800040803307024b10801a04ba3c00760801271002f1080240801ac90b91a8802c08011ab046b708016080017f02097c80320858931000320800a0800d850ee9bc804a0800a75da5b68809c,
  0x808aa30118788028085818008008112370047988018051628001044e0c8008c08000f129e39080f408004ff007e78804e7c9aac001e080019108003cb01a131006e0eda6c01e027194c02a608038a70704d881c20ad4d400e801b06c01b608033fd003af8806608029230cbf34800c0800b11136b24803201f52000280c0a50000808000650e2900800c06e7380006080e449001c7c803608021730393b0808225bedc001e080011519ef30801a0801f7b0021c480880800a7b9db03c804218eb38010e7ce6240026081306d000100803c0800a99891568807e080682d00055c853202d28802b808002e70cb6888032080017b2e43d480400e3a54000ed3fbc8004c080698301dbe080800800d1f371ce0803c0802f75021238800a03d884007a080006108000831590210088080f23b0000f08002080076102d31480340fed3c00b00800bcf004b1480a00803ea100210c801208026350017a0800c,
  0x2ec0880024080b04b0002f08048080026504ace080281621500008080003b0d9f40823a021f44007c04bda40014892a54004c080072700833480142558bc008808012df0335dc80140800de5002c5c805e0a67b800d8bf110800245d840000c0083e5b500018080060802209033d8c802c46264c003033430c00644c0c5c002a0ac320003e0802861000934800608021c701df38804005e2480014041c90001208515e700032c80a802092c003c08041b700fb5480780803079022f9c800401bd5c00380e3fe4005e08002e700b3a0813a088578300003484e40cea540062027aa000180a9fd0000a0bbb3c00f60800d01085290800208a9bc003a115cc8003c08079930002408038080079d00809080ea08007db0178248064b4d7340002036f10000aa03944000208098dd0015f880a610000432d9a5c8002,
  0x8006c536cea0812c08004eb006f18800e096164002e0800295012b1080120217d4005a216288013208045050003b48204180000d6be6448108195e94002601f3d0007008000650789f080240802f57000708803208123df00044c801c1092b4001a0806bdb00080880900a97d8001e0861181000034801844df8c00c406966c0068087a6c00060a8b74500000880845cd140009a164bec00a4172f1c018008029e90082c482100801d9f0055dc81b608046cf029f38801608037f10079a480120800acf7400e88024065be0005408ac2f500001880b00b7508010c0801159001c80818e08cd2f7000014804002b644003842e974000a080062b012660801e07a9f4000218ce20001c18f768000e08000df074d7c800a08001b70329588032358cc4002e5e5fd8002a67065c007e08177c70001f880724cabd401f2cd8de002b4,
  0x8005ad02c6708018a93b60009c041cb800562421dc003c0801343005b9c8130198c9c019452ad4c011802313c01e808005ab09d274825603c3f0007e080074f00d914800e080044500d5f88060047b180100b9bc980054080074b006cf08038080009508000ad35f3e10004080018d08002ab0125290050080cf07000658801c699840005a289f8c005a080035f0701288056081534d0002148064147c54005c0815247000514801c4f78d4000e2841080208081756d00022880f0080161b20db28801408052c70295c080d8808af0000c0800a1f04193880301a30a80042083089b00011c8342081876f0004f08174081231f0007a880280801d1b0dea08802c098b0000420801fe7015bbc80480807ded000c74800c080668b00031c800414bac4002a2497f8004801dec8003c08010fd00a3508006b8211400664f8288003c0d4b20021226960c01ae,
  0x25da60000c0a4da8001408012710055a0801c0204a8001408002ef4050808018080050b15d4b08016080c63500162c809e080120d016f1880c4080148d0016e0800209a8d11000014804001f7dc00080803167050e04800a08004e1003eb88008404e58005a01bd64000a0800df300e6a08018085c2f9000030801e64824c008001a9fc0094820014000c0ae1a4000c35018400c6080c7c100027080800217f0014408012410331b884860ce13401d4080202d0025e481c208043eb001a90800a036aec0054262f74000e0bf548000a086e44000c0802ab900b43c80260f1280000a080031303d2548036080014b017a00800608053db0018b480064f6188001eda3cdc00120f5fb800060811a230002c4802a080010f0e49a88018080043f0428b88014081b66d0000d080040ec418000c080004385f110800205562400241806f4000a,
  0x191800004208014992021148040168ffc004408700d300002c802a080673700a420802e0803d7501a43c802061ef1c000c0800a1f002d34808a08009c700207880a808005570034a8802a0806e330032bc84ea080085f564960800e0806ae10077fc80100807b3700a0148002090a399000020801008004cdbf89808042081ae8d0014c480560801003001310817a080006d042f44821408010c9002d3c80360800bfb00da28801808078ad00094880021eafdc001c01e7ec007ac5a418007608003730eb6148098080af430059248004081d2d90001bc801438b46c003a0808c3b004068808a080075500ec04800e360bd800540804b130141b080182396e000340805c6f01a4d880186949680024080075700edc0808c080103d00e318804681381c01200a098c007a0801025006148848c082b70004c08020e71217e8836c0800577003a20806601a094002a0801ddb001bc08056099c1400180801acf0012ec8022,
  0x8000ad080010103f001001a091e25f000014801c07ea8c002c03832c002a080215b001148805403b2c000280800329008fd080a262e0bc00f884449c0028080062b325bb4804a0804549000ef880420800a31002d2c806608095bd010ce8806c0884dab00007080220daff4013208016450b5ea8805a080012508004eb00ce4d00141a983c00180807e730005e48012080076d0a589880fa080c3130001a480d208004cf07134085401004400012080047f2ad8b4800c0349bc00740801877000eec80120876e8004605183400c008017770267b480de0805bf3005a30807a080c89500013480120a5e68002a0824ddf0002a4801e08000b5080026b0179d9000408005f3004500805a080287500306c8042080082300e1a880141722a000180682700006aee8840036061928004808119a70041c88076048f3c013209069f700001880080497f800420882171000134800a331e30001447c2180024,
  0x803b81016878809e5efff40004867ffc001a08020a1003fd0804202902400d20800f5944028880300f8518001c453b70001808020650078608090413b80007a0477ac00180801aab000a54804008007bbb2056c804208001cd08004eb0090190056724e4400520242b8007e0a20c3700000c821608092d5001da081640801ac90094a8812c08024cb01ea4080886c7530003c01d0b8029a02d8340048047a0c00020803635055d50800a39816c00927903d8001c027f00002c08759e90000b8802a0800d3f08d32c803a08006fb20d060807808346c9000150812225f5ec00c09eebf4020e08060e901f950802a080130d0a101c805608002a1011110803639b44c001e9d0538001686dad400380800047485bfc8040034614046e0260d0021608021a100c984800808000a701769c801208000c76b7c70804808001850800209009881002a099ba40016,
  0xaf8a0000c06402800a804b278001e045f140010112734001aaa2be800409d5768002403822000481978b0001477ae08001c1000071128c7080123bca6c002a2a4608002c081c14d00092080a8073df000469d2294008c080850900157480b208000a708000c507ba9900b6076f04010c080052906b9f481ca0a50100384b75cd800be0328bc000602b0e00008057d90003408022630019688008080004908002a5061ee9001c080183b07062080a408001e700b8e880a808001b7011668802a08006b909e7f4802e0801faf01939880540800b2d2423d0801a08012310c27f4808e0a5de000060593dc0006ac7478006008000f100fbb8803208003f1050adc8046027ee8000838bf1800780811041000368800c733c00005408045bb01586880780225f804ea080d7a1000624807a0803c8500562080180804bb30023b08034,
  0x4d6958005403da100086210acc000a0800be900a1708038080146b0cd760802e08002a100558c813a09607002a4cfefb8005017856800a2bbef440006088c4410000b8802401af30049808001d302102081c608039a70048248008080058f0045dc806a080016115f2108002080151708bb148034ba43ec00020813c8700034080040801a030e0a78800c7a2ce000480805ad30090f0803208bcc4001608005cbc97c80801e58b24c00080418cc00520803b7100dbf08054080055701408880560c08fc001074bc74015e080922f00956080ea040b44002e309f3000e40bc4780006080788500071480360800a13006330801e0800a61003aec8110087fdc02140803d0d0008c4838c0801b3702434c800408024430010448036025fe000680817c5d0024d0802e1dbd7c004806273c00080289e400100800137030e04800808034130004cc8042,
  0x81713100020480180800b2d00393c8032456178026808000d30459788222b18f64003208000e501a1d0801c080013d02b5a88002227d7400341b5acc006010bf8403b008175d5000cc48012085e16f0000c880820800cb500288c80120800337005160803808367af000070800a08000ef2cee84807205cec8001401d9b0009611d6bc00040801ecb00228c806208066c5012fe880540835e310002f0803a2c670c0020080429d00069480e2082036300070883a41a0ab0004208029830017e4803c0800209605f848036086690700012880065607bc00220229c8002a080491f014124801837842c001e023658009c08007c90600c082ba085d3f70000c482ec080a22f0021fc8012b9919000180689a0001204fca400200802a4f00139480060801ebb07699080240354e8000408006fd0f5e20806808891350000d080060803d7b007c0c800a45f810000608001cd007fd48006,
  0x80059501632480fc08000d3804cc484f609a99803cc217b6000d40d7ab8007c08003c700c900801e0800dff00243c801e0800115143088803208030fd0530cc80182809f400100908ddb000024802a02d780000e0800c5f3d99348022b98860004221d434001ad2c9b8003c08120d30012708016081826f00009c80061ada98003609a3d400140805045002294802402260c00721118d8001e08000df3e53ac801e0800a8b04a080800c08034af00099880060a00917000014844406d9cc016e0811eed00029880a207ceac006608001f70133b880ba0996a2d00001c803616187800d0325488001e080118304158c805a163de800140453d0001c0802d65005fb8803e0801edd047b6c8028021bc400501d3774007608002dd00abc0809008041f3000ba08044080235902be0880a80800b99653d688016080289f002d3c801e08006a1562f20806c03dde80006,
  0x8dfbbb00001881620800ad9042f2480d802ea4c017c05e42c006c037d14000a16dfd00044085d1d90000288034431a0000565fa3a4001e7b588800161e003c008c080259f054b148094caa5d4029608010b1005c80832208016e106c42c806e0813b25000560800c08185b70016b88006583e140028080385303c654800284939800105be8b800420801ae31bc0e480060800a7590a5d880320800a7b01070c800a08004810ce040805c081c2a3001948803a08016c30a49ac806e15b73800b8080236309f558803803e78801ce080b435001c648120084ee0b00008c81da1b1288004e4135b40028083079900066c801408021dd002324801c0b44ec00184170540012080d9810005b88012080017b01af7cc018086b2df000114800e0ba848000402bb90003eb32f0c001c0802a550d09d48030080609d000474800208167ad000268802808006112511488056,
  0x80201b0057f88046082d0c50007bc80f20900c0f000058810290d3dc033c08003d703139c8006080179f0787608004080c9df0002288024081d855000270801e0800469006d8c808a51e4c0000c123fa8001e079b840018080296f003774801a5a986800be0c5ed4010e83841000960e77bc000849132c0010094804f000024802a0a794001b60263ac01be387ba8007808006bb00897880ba3749fc0054573fd4009c08035c3000b2c80be08006fd014c58803c0800151011b208002487e4c001c83d7a400360800377038da88078027eb8000602ae04003205b0b8006c03fdc000fa080dfab001adc8072080357101c0f88092080142121d59480d60805e2b0146e8810408047290022d081e664771c00160800269ae9c7881100aff58006040a698002277c124002a1637a00054080ea5f0010c880688b8bc80070,
  0x80009795b41c8014087ac390000ac801008006d98175cc803c0582b4002c0800d01021524801801e8cc000608011a7008ee880585dc5580050081f8a90002788076080ba2b0024cc80aa08007cd0021e880b8080163302bc9880440801c45024ce08028080008304389080aa08006a117d854812c0b95419000004800c264d4c003a081124f001b4880780800aa914c2f88030080217d019de8806808018d70094d881fc05d00001ca24f2840040086989500011480c807b44c024008002876c81bc803c0802acd000c4480160800bdd0b6b088024080349d013cb0801a0444dc003a0a051800500800f6b2b6a08805a0558a4001c080010d00f03c804e0dc020004808000c507a2b08066081f8190000e4804e08008f9011d78803610fbb40086080006704a71080fc0816c43000a7880c00802135013be882be0800ce5036afc804e41a26000280801e25002070807808006490065a0800c08086cf004b188018080445100bad88020,
  0x80017f013ef0805a08002330fe97c800e08028df009400800c09f4e80018080d20d007a48800604a6b4005a9bf7f8000c0337a00030a6b080000a0835071000384800e0a651000040800185014178807e0800fa7036d5c8032664a4800222b4d6c000e08003c7007bb8802810cf080020082dd7300008880540518f0004273e3a40060083f2db0001cc80120906e800ac1df970011c083d6d90003f881c27ddf1c053a05f02000b2080723b00db2480549df6bc0012080157d008910804408009c752aa58800c080016708003fb0168d100160822ccf00072c80a809e53c300000c8002080013d00c6b0801c0a90c800a804b9d8000c08001cf0a9e908080028af0002808c0a0002608000c70e029c81da080543b0350e0800a08017e1006c9c82a6080006b7128c0803607320c007ed77558000e04d92401c808018b3050014827a080006b048408801e,
  0x27218001e632f2c003c0477d4001639f8b800a208008a52f1eac80422f79c0005008000e303e4e08004080078b399e88803608540b300015c802405f07c001a083308f0000508078080cae50001408190080aabf0001e08012080160700521480380254e4006415eb8c00aeaa8d88005408000a308003b30a434102d80800b570023f08078080316700172082140801a17013f6881640b7b30000c080220300098881a20803eff0006e4802006be04000a080059305550080180800c5f1768b080243c9ee800d40800511dcada080602ce06000b40680c8002e1e096c003c2e955400740800265019ce4805a3f2a28001209544cf00002c80240846c9100004480227a89c8001406c970001e23759c000c08007db01552c80365dda3000b80252c000240802ed3007e78803c0805c47001f808012080d09f00018c85ba0800f67007b288124080055d36bfa082e8,
  0x793ec011a085db4d0000a880148a3f10000605780c000c08003710495d48064080042d4a3544806e33fce80054080052908006070034c100040906a8002a3b6a3c00bc08005f300281c806068c7ec006a806628000c080ba7d002ac080120800f175d3054803e22a1200034080046305dfa881ac080e6c500052080767ad6540374080052700fc648324043de400be080357b002f88802c0814ebb000e50804c080022d008dd8800c080021d00c6c08062080603700619c80040800313ab1bb48026080013908002ef03ecd900486ba3080028082d79f0009a8804e086579b00003c800208001fd00f4b880ac610950004e0e010c001a247b80002a080326b01267480e8080279d01251c801208013691a9f2880483ff94800ce109f94007c0804b0702906480fc08050030363b4817608008832a4af0837e08002e7080045d00d3ad01fe061348005808001b7080062b017959000c0265b0002010000c102c2d08024,
  0x80b8c1001788812c08095e9000630802084f0b000366f1c8400165050c800a21301c400ce02a4a801380804c73001928801e080006735d34c808208001eb020d78806608036af0044f48030977304002a08125d7000378805c080006d07609081800800bfb0057b0812640daec001602e548004e067e24001e0802513028f20803008004c7be5f00801e0fecf4002608003a90800511006ae9014408005510031308010080041902ae708038b39aa0010c322b18007808002d747d5b8820a08018d10071dc8068029a6400540800469003bcc802e083013f00021080680826c0b000920803a080affd0038048102082b98100019880d40800bb7004d8083be5572d4001408021c10bd4648004080127d004dc48098088bdc004e2696c8000c08165b3000490802808020a102136080363451140126080001f080023b0d9ea90002081a60900013c80640fa554002602f630005a080031d00791c8148,
  0x82a073000330802a08115f1000294809608086630013b08050080008308000c7033771002a69cd0c0058080ceed005064800e0c1670006c29bdf8009c0800b6506f0808028080187101ddf08074311b58009a083735100024c82e8087a0b90000cc820a0800b7b415e30809222c1bc00760817d970011a080380800c5b00bcf0804e08007cf18d96c80a6535cf8002c740ed0001e197474001c08000590f387c801e08005ab07a1c0806c08000c1053c58805accfc840002040b50007c06b0e8018e148ab400ac2084dc0014020a5c0006035cf000646b16d800260c9cec031008002cf06bed480320b85c800780800d850018f882e6080b8d5001cbc809008373c001e0802135008ee0802a08005fb03690c806e0800dbd02e090800a0cf8dc013a2d6688005490f580002a08028bb0a3d54800c021c040094080010d01476c80086e9b84009a,
  0x15e9dc002c360004000604f70000b20807ef7000b348114080075717dccc80660804ecd019848806608191cb000dec80120800581048dc880120801f0101f50c804a38290000062c4b8400422d1f7000a83b36e000760803581001a04811a653a0000560802f5100c3c4802e7f468800cc08123650002a080500401c0004208117370015d482c2080314b000bb8809008017e1003948818603e1e4001268140800320800b5d6de79c801e080adf90046a880060800fa7004cfc80240f82340042082771b0009108090ba62300172032cdc01941bf4c400060e8c78001808018d10009e880e80812d6100034880020800b8d00bbf480340800445023fc4812c0800b29ab9b1c8060080017f0564b482e8082c0390000cc801844184c001a108800001e08079af00104c8010740bbc000201dc2001508ad10000f4080384b001d58800808000c108003370c2309001c,
  0x876fcc003c080112d002bd4804408006650e001480160800b036bc9e88030092178001804d8f800500801349002ba880160801a230be8e48026037ac000ba1698dc007c086e1610000cc801a01c46000fc0802c59027718816c0800035080044f04e8110122080fe9f0005e480b208005651be9b885b408001a3016240801e055d74001608001f7d763e8800808a38e3000038801291e9ac000a0800043b11c5080480800665049680806c3d8498000e0801093035c0c801c08009490042fc8006081526500010880422f463c00140e497c00760800943013a70802a05730c0036080007f037470800e0e609c002e08000e5206ce8803e0800f7f00696480ae0800cb50067a0801c0af9980044896660015415574800440a999000061ce07c006c92e5a406d80800a31001d84803a01a1d8000608000a7119f1c800e02b580001c22c248000808013ff001448806a,
  0x814c65000ca88014020da0006605b354008808443e300017480d208002651261e0800c08000c50129a8800208006850034dc802a08034ff02d31080105e5c900068080038f01160080d80800b8d635330801c030978005c080a9a300032080221fd46c001201c5d8004208ac0cf00002481040238c40172728fe802360802b6d09c94480ae312ec00010032d600378081c32b000330807e4f6d4c000c080118102e89c808c10d0ec00dc2058b400360d8c6000380800089080008b08f7510046052a94002a080184301a370803e08012af00281c8024080070900229c800a27067800320808a6d00580c801208030b9000c10802a029a2c003408360770000548042080022d14d63080140cedb8002430100001360288cc01c2086bf5f00015080bcbe2fe8022e4cd9840036035d1004540800a7503b7d88032080130d001c9480460839e650000488012,
  0x80560f0004bc801a7c3a90009012f7d00012080cde70026fc80308d1eec0034904c8c000c0e745c00140802ee7002084801208047fb000460801e08301370000dc8078c2a04c0034109d4c003008000670800443048abd000e0b73700036118e6400040fbc6400383eb2ac000a08019c70071588086028324008e080230b0009f080440803aeb005db880b211f9f40168054c5400082e7ca40016080210d048fa88014080041906f950800c0800595027ce8802466013000180c568000de294d3c001e080c547000148800a0800b2300156c801a08000c7126c4080480c2d7000240801c190011d880ac03345002100b763001b80804a03003380807c08000111337e8800c09147df000030809e11936c022603ad58013408000e5593f80812a080310308124c80385209c4003a188778002492250000201aedc000dc,
  0x8003e58b99a881900800ac11716788072852984003202390001080800f7f002410801808000a708008830163410118086fbbd000150808408e6f8003c080041b0326d0820ccd7b5800180800f0b005c4883780801931022bc8807c080008b080033b091561002c08012b50612f88006080505302f2b4801c5a1e54003c0800cb926ed7c802a6f84d80054080010f240c30803c367a58000e0a6934006c01ab1c005437462c016229f0c801729332ac00148826d40052030318000cbf07300048022f2000060800f4f00111c80120e883000ba08130d9002afc8006030570003e081a82b000ee481c208004d50434b0803a0808ac7000c6c808601c0f002800802bf3002790819408001392dc278800c0a1590007801d7400040081a94d000240800608015250366b4802c08032e900df94814a4e2378007c0852f630001b0846e1b9fe4006235e2100016,
  0xc4d55800964cbc6400d605b14000d80803541000450801a083b6cb00008c801215c938007c08003cb080061100804101a0088fbc1000080804602886c0032988d3000780800f1700a8e08100169260006c0804c790014588044080283f002e40808e089863f000054805008008dd001b2c80422b85000054025da80204080011502eaf081ce08092bf0003ac80780802089001414802811c4fc004e08007f7009378801408036bb00cb90801011bd70006e080b3e1000f748078084132900007c804603904801f208013870f84cc804e0800f4704bf788014080701900055080520801c8d09c30c802a11e9f8049803ec88020a086dc5500005480ba080038f0ec0a080060802f6f013a1c802608002e30202a8800a0800251021834805018af7c0048080002f08001fd137d5d000a0800823114a50800602ced4002a349cb000321c075c006c0eeebc001256b4b0001e08011d10029148066,
  0x8003d101674c800e0807cf70024888058080fca7002ce880084da7d80004080028130e4f0802c0ab0fff000008802a0800443007b348028080003b080006d187b6d00fc4756a400506545bc001208b4be3000028804808001f30e340880c4080f3410048c0830204df9c01300ae5640044088d8350000dc808a1ea240004008005510f0240807a393df40006080011511fe40802a0d607c00b208019db083ce8805415ff60010808000a302a150810a0801e7100f74c8028080808f0001d4801a08014330032c8800a0801ebb09f7a48062080085f01f160800c080285d007828804e081dbfd0010c480400808c530092648038080485b0013f480e808007b505abf481e2080943f00032880289269e8026aab417c0014b7daa400a205a36801962ba16c00f208d388003c0800c0b48cb50802a6de40400340c16bc0006833358008a0802ec100771c802a0ca9e000620808e150021948042,
  0x80094f099c6880cc15c920002211fdfc001208006d3007698801ec9a2840008080329f000584802e0fddd0007802ade001c8080160f001ef080b6080848b005fd48174989d94025e053980003c08a385b00002880220800529c17544803c080026b02a00c802408331cf0000b4801e0802aeb01c728806e08001c1215a34802a48e9180012080078d00e1dc8064474fb401160be880011a38cf5c001608007db0147608050085961100008080300801b91003520812008b664100002080a008001d308002a100b0a1001a0d8ab4000a4403e8001a08040a304b49c800a2c87100096b017ec004a0828757000070805e09e190300000c80ba080002b0532e080067090a4001803ad1c00360842f250000a8816e05f484009e1152e0019619f674028a082b0cd0001a08016080246b014a3c805c02c93c005808002bd00d32c801808058ab009e7c81a40800e5d1e0f848150,
  0x95e60000a0801d3502043c834e08004c10065d0801e0800c917cd9dc802c301ffc0060080051b00b4ac801803a3fc00129ec9d80052080a1b700017480260a8d18015c08002c502092081000c55e0008a5e7814003c64a724000c5c70b4024806c5bc01560aeb00001808002950057b080d20801b8300531480cc082fdc700005c810008000fb05e20c800808000d30800161027bfd0010080c541000144803c745d1c0020080002984ddfc8076535140003c0800071080064d030ac902e808001154703e880d40800623007bd080280800da301db8080780800977042d508030093483d00003080da8dadec0130081965500051c8194080bfb90011d4802a226fa00058096439b0000308024080078d079278802c0800fb51112308064021e28007a08000f149703c8058047b5c002cca631c004e080010762525080665c008c007e06a948001850b438005898ccb80248,
  0x82dbed0000888024080013d1393408018103850007201f2c4000a11ff2800020801c1900a7e4801c08003554832f48038082418d0001348018080179f1bc5bc802e08000b308003df034fe1000608006f79f9f84801208033a3003c3080027ba96c00ac08002390164dc801a080463d0048a0800a080e8a90003b481505aee44015008001eb013a4c810e1800005ada270813e084450f00027c80240806ebf00171c84c405304400120598c0003c0801bd102468880060859def00002c80420809c490025788036082209f0004b4802a0a6978006408000c708000e9027151005c0b3318001008054190011e8801a288d6c00040327840066934b30001408010f10010188030b054a80010080065500c948805abe518c00aa1066a001f0080023b0800281040741005a01cfd400540c8e2c00f6c7cab800300804111000a38800e08044650110cc8082080100f00a218806208008270800943001cfd000c99cb5c001e,
  0xd9e5ac01a60822d000941309f8000c9c2070000c0800199062028803250bc6400062aeeb800403335b8001a1489ac0004044e5c00ba080051b006558800608007575753f481ee21823006720824715000074802a414f8800524385ac005c244edc001e1a9a4000b8102f90001808000974294e0807e08000e38fcd3c805a127c50001aa6c24400060804459032c308034080119b18d728801a34ca44005e081381d0007c8802a0376bc003c0d3944002c14e19c005e0803c5b001d28803c0af80000560712c40010080eaeb00015c803c138e640024080005304833c8014080080f0516bc808208001df0486488036080017b08001d300d015002407f47c0020081d02f0000948094080c203002b5c807808002939c9e4c8180254ba403d21d3d18048808002b3120998803008635ef0000288052b9d1bc003e,
  0x28c21001180702600026080146f00874c802a08003b90057808034070fc8003c08070630002a080f218d33400b40802eb10006c480b40800599b6d83c802e129d500186080022d017cdc81ac04216400ea08052b1004eb880603413c800dc080078d0070e0805a08079ab0002dc80060800829001e60801401f258000a08002c50b211c806877b2c400c4023ea400da02373800d202b784017804629c002008000c70800233035c15001c08000f100f3e4800e03d61000160297b4003082a07c012803707c00de0804c1500f89881660a7d8bf00000c80cc08566fb0001d480d2080b8550005708030458a30001e080061f00ff3c80121ec2700050080e2430017f081f80801bbf000ec0816e080008908001613a928d00044f6b6c000c08023ef004be48062080132d001d0080126bb87c00540803edb00fe6c802808650ab000024802c0800d2b43057c802208020c50040088006,
  0x18497400500800b650e09b4803c95a19c0018d92dac0082080a4230010808092080d3c9002aac802e160200001808be2af000030801e0821a090000fc80b60aa258000a08514c0110081e1cd0004dc801608001190d21388018166f38001808012230010c8807e06acec007e08097870002708008563a200066082bd1700036480960841c41000068805e08005a70028bc80ae10cb300152071c8c0018080fad90007b4802434d3fc00780352dc009a046e300006080010f01110c8198083b98d000114808616764801961708bc026c08032c9026cfc80064cefb8000a08001af01f68c80140773ec0022080d94f001a88800c08002c52437e080200805c1d000b20802a080048b078cf4806a1ed9f800ae08076b5007e6c810804b8dc028487b87c002a080039700625080460801b6505ffac80262a45c8002a18602c004c08e540b00003c806e,
  0x6966ec00185dca24001608041350025508086080031d569c8c80240213ec001c0202bc002abb02f0003c53ae28006c06e220008c0978b802e00808cad00217880f00800a990f32b8801808295ff0007c88014160430000a4dbbcc008006c124007808008db14655480b20815af10000d88024d212600050080139d03dd8080b2080021d00d46480300802c3900648c804a0801cb50bf9988036057f8c000c1e058c000c01b374000a08059db0004c8803223525c00ba09ab46b000020805e52fd1c006208000df0e4520800c081ffa50003f88006083145f0001b4805e080013700ccc0815267e22400960800ac102ca1085148862d8003c08061cd00069080182b5c600030080628d00edc08002080359b000af4802412111400120618d0002a217334000c0862b4001c081bea70001a48014080039714821480184f08740004,
  0x1fc66001260832459000314807208011a1088af08252080766f00023c80169f05a000b4a889e80068aefec80016123f54001e0813e97001680803e6f6524003a080a6c1000690801403a40800520805b1f003d4480388cc6b400060ebbc800c4022ec0004e080008908000a70ffbc500060803e4102554880262ad0340076080016f08001b1022ce101d408059f5000d38827641778c0018083e3d100039c816e0b1cc0002c031f78000609cc8c00484f829c00280802c7700d5fc8002180000d75d928801e08586b1000214802812a91401e0080dd690011348146080bdbb002ea080a608003d131e4a48030080006d08bf448030729e1c0032603830000408001c10148c88038953dc8001e02c98400482a976c000c102a3c00880800cc700470484460b3d38001e0400dc00a6155a90000c08011fb1dfbf8801408002830096708042,
  0x1e1eb000121fb3dc00160803d43000a8080300800851005820808c118208006608003591bfacc83400c9e4c00440800f4302603c801208005cf54353080780800e1d013a608058030e1000b4082badd0000a88054080055d00f42081700802159002a80812c0b31280048b6a188018c89768001c8080298702c8f080040802b3d007188803e08ad7c0046080007128b720806255c9e400280806b93000e648036119fa0003c08004bd042498803e06e14c0010080013722725c802a0800b47030c488354045ed0009c080195b05d4f8826a08001c95a06e4800e024ea80060080001716d9988004451da000320800b2d00145c8016080722500ccf080f6b7834c006208037450689e0805a08c1cd500004480060584e00010080a379001a40802608012712d6244804208004c1002ef0804608034e1006744809008039bf04ac1c8054094d20b00002480805f41dc019c0802c690127748062,
  0x8008bd00291c8002ab7070001e08017f3026ffc801c0800191080033701a64d002a0802d1f0665588030080fc29001b48802a25d0dc002a08004430800683005041008ab9283c004e0304b00006b17944007e02b2780002080017500babc802a08026f503e4d0805ac7ad8c003a0800f4d1fce18800c0800209008a30803c0275e8000e08080ab00201480640e8b9c0006044f8800b01004c800220804165000534801e0801ff3010b48816408002cf005d2081cc080ebed00016880da1d4cc400402ccf1c0084025fec0006299a0000541b0318000808012b9002a98808201bd44047a080316101ad908090080102b07ca7080b6080103f037ae4800a0fc1b00006080a0f30069b480260be0d8000c083423100014080160800d1f047544800c0807a110011dc803005e32c00200800515da11fc801e0800151010c60804208089570001cc802a080047f0104688024080143300fe008018,
  0x801a51004a5880060e969400c60803e6300237084ce9c7ac4000c042e4c0056080004f042590803a0727ec000c9fc1bc0008cbfa4c0054033e6c000c083e6bf00007c802808030230995dc807e0800df30073c8802c080eb6f0007f080100800175045150807a0800047080012506f94500e4908e0401b00b73ac00245e8dc4005202acd8007a08015250df7fc8006021f38006a08006a302b3748006080281f000d98804e1c44e400323f8df80516050c4400669412d0001008000df01a85080600806ef3019650800e04f41400340887ac0102859f38001406c1a0004637185c002c57d9cc00340800e1d682e8480123cbd30003c08011a506847880060362c400840800c31001734806c080771d00273c803c0800ef900aeb48218218c14007e08000bf080035904deb900cc08001c912677080460803059069984800608000e32e40288012,
  0x8006fd176b9c8006080af9f0001b8822e022c94001e02a4c0003403f6d8000c0811e6f000540800c08004ff05cef8803208001eb06d57c80360803ae100e698804614eb9c001e08000ef1a6250800c0800e7d0503e8803208001cf069ba4802a08013d5016f40803a08019fd0baedc805a1056a8006e09d15c01ae08007bb005be085a0028e6000a29f1224006e0812e77000b808024031aa8000c1d01a0004608002690824c480620801dd70031f0802eaff5fc000e08005fb016f48811a81dd3c0058189414004a28b520005a0e096c001007767c00060f3f00000836cbb000101025d00024080008904ea08801a082c940078081e60d0004248058082465f000894802c080041b0207ac80480597640168080149f004a54811e0800d0128884080f80801c13002770813215cab4016e8e64300028080227f00b040805a14085c0012,
  0x801d090f44e8803e08009070051dc800670f1b00054061f28009c0569b00108080032b0090408010025860005ada412c0048080ff650001a4807a077c3800108507b8020a0807d03007f448120080055d028b8480380803b7b0020cc80b808007e10074c4818c135564000e089a2850000208046080001f3272dc802c2b70d40016d18fb0000e0817cb30000ac80723b8d9000481856c002f8028d1001648eff580124080003d08002f91fe0c10074080215f00ba98801e114bb4000c48e50400ae2a498800220801777028ecc80de0532c8007a08005a70046f4803c2bbf5c00160280b00024239f8800140802a73036a60801c0802add000cd880b608011a100a6f4805e17eec00012193ac4000c0806c7700113480181c226400060395880056080435700079480706dfadc05fc2e67bc00cc0803e65000ac48024,
  0x2eccc400a82cc2fc004e0802ddf026950801eacf61c00186485b40006c66cf8008e0809fa300021c8008080004f080008b0e174d00060800fd9001de0801c01f6c80014b045c0003a080d9d3000834813a4972b80036311c0c0006040a200042028154005209f31bf0000188030080090700331880ea0802303073a04829c0cabdc002890c564001a6a1b2800040540c0000208001df0135148006080021d02215080d208185ef00010480580801c2b006c9c8372080064905377881160801e0103a5c48070080058100632480020801feb1035e880282721780008037f780016080003b5e7334800240dd080222038cd4001eb76ad800709fdf68017408047c300639081024b180c00323f8ff8002808a3e0100001880149466900024081e1ed00029880720800b47001c9c801e08000a3945ff8802a082daf900067480280d826400f6,
  0x11a3540036080037386b77080060864b790000cc801e83cdd800608967780032080715d00afdc814ad77850001c07f0980014083553700013081b4081770d000888823676514c002a088987f000088804208027b30006648016080003d0514c8807801a568002a08028db0085748092080023308003130442710006b89a8c01360803a87001578804eba000c010a083eb210000688220080493702a4f8809c09b0d00054085ef0f000108802008263690000b8808a080059f02c7ec806c03a804003a080004f1ab9f8800e264014005a1fd6a8009c1b35800016083dde90001a48026b0eec80070937128003c08001eb08002810255310122080c81d00015480b80806371000d4481160800bfb00133080963a013c00ac08000ef03a08c80780800241117c6c8072080f787000c18802a2065d404a401a7540174080050b28b66c80140801127005474803408000fb779514800202d0e00012,
  0x2d758014208041b7000a2c80268150d8001e1721a4001c080045d00d6a4801a04aed0004008003e56e3010806e0221d4005e35ca480092213dcc01180962fad00000c801e352518000c1472100036100e9c0018080353b069f5480cc03a20c00302194a4001464d3a4001c05b584001e036180007a9e2f3c004e072050008804c1a002340803f0d032ef8805610d05400cc0276ec009a61b00000420e57940056080232707cf908006308a7c0162080085f001c0080ee0800edb0ca59c806608005cf003828822a036014016c39924c001225e108007a0a9b44001608000c12c947880420800827020f1c807a13de300076080028d08006ad006505002c024b140120072044008233a3c8027202c2e40028080685d00159c804a087f519000020804e080d5c700733c8004,
  0x2f241c003816c40c014e048bd000bc0806c05001ad880c00da308001c2a984000a80289b0008a0800e3502598c806e08211df00040082fa13b4c4008e55f11000480328e0001a080df400341fc92c003c08005a705400c801e02b950004285908c00907a0ebc000c080006b22fddc821208014e702fb90821c080006b047438803c01e680002e700a94006c0f3924000e01b6d000520800175056304801a0d21b8000408010f300237080380803ebf0150e0802808011e700ad70800205395400820801afb1d212886060355a4005a080029508f8988014c6eae00006080786d001b9480220396f000080800115012dc080e8092490000602d12c0014b3f344000a080017f00afc8801408002f900730080941b41b8005432d33000300800233c1b51080e06e2db00088080004f2aa800808c,
  0x2303180022081da1900027c8030089094012e022ce801fc0a9920000c080730d000dc88002549724005e181cc8009c1051b0000e1619a4002a080144501022080121f7e84008e2d1c20012204eb2401980b530c027c08089c3000254800a0800139035b208038da34500124080ea850059b8802408005dbbd882080c2080a0bd009f6480e4b79b5c00900801e17003b8480941c39440006263dc0005a05ba4c0014083a3c300005c807008016e1002d3c805c0800fd9001214801e08001b7080021d010491004608019150067ec809c08000e908001eb1815cd0056023f20010099c5a0002a0802ddf04de1482c65072c001cc0c9eb80038166ca800100800e6b631ea8806e080383303251c809c09c6bc00a208046b102924082380800053080015124ced100782149e0000208001df00832480100814dbf002a0c802008000b30800125437b65003608e777b000010800a,
  0xb08fbf000008809408000e90ae3c08006080073707562480860802273004558806c08000e3433cd08018080026b56d760804c3c64c8008c184ed0001247f804007c080061709ecac8002962270009c0824703000cf880ee0804e0502ae6480480802ff9004b3c80a208018071fc8d880660a515bd00000c80063c645000620bb78d7000004801e1c78f0007808000a30b91a080547810e800beae2d3c00388d15ec009c3ec9ec005e832b480014080127d001c1081f81c8700011403a3a80202080009d083634801408001330337548042196e88008408001b185ade0801e5bf93c0168ac6f0c000408087350001d480361b4b60005c08077ef00291881662e157400b04e13f400041babb4000c081a0ad000564805456a5dc0012087590d0000308024037a880114100002f080008b09bca100240804ffd002508802a0324cc00420800abd0915c08014,
  0x802bbd006090802c08d8dc70000388022080e0e30041ac80ce0802345002f688004080ea89000570800e080061f00520c8030080040f039b5c80280803941000474801e08003b90e95988020103d18000a0800061033e94802006da8c004008017cb001434804208018c100c1b080060af17c0020086577900005c822e1e7be803ae16a9fc00060808fd50007a0802e1bc96c005a081095b005250807e17befc000c0800e710b8bfc801e0800a7515ba0080120800083080024b0288fd0018020d6c00d8080b46700560480fe44f60000d8080821f00163081b608023350042ec80180803ec5001574800a0832a0b000060802405ec0800180e1b880084080107300c5a0817008003b942a34080be0394ec002a0800185080042d032a31000e04ce4c00660397d8002808005d5034008801e08000c16faf2c801e1aa54000660802a8b006534805c080033b03f40c802e08040b1001c20807a08000fb08003ad02879d01600807e7300b9ac84e2,
  0x649df8001656dffc0060067c74000c08001670a6c5c80080806265000be4800a08030c70181e0801808b03e3000030801202b2b4003008001c904fa7c807e9f0b7002480800c732e6720810e91f21402a068d044006c08010b1119f0c8010c5661c0006080006d0ca800804808034e1021150806202ee8c00be0807c8b000e108012100000d54413480680863b9f00003480ac0c8dcc000808fd94011808733f9000054800c20ddbc0008080286700289c808808015291da75c8020080f1e7000154801608000970a950080a837f5f0001e0800a3d00d944806e1c8fb8003c080c0650006e0800a17a0fc0012082e4590003a8801808289d5000b2880620f2a44008a63e4a003c481af98018e08000251650448048080058101a5648046080028701d760801e7d0ebc02000806c9100274481a80803a310524dc806e081cb710001d88010c65058001e049c5c0006,
  0x80002511dbe0801248b194001608069bb0002d0802c0819dff0002d880721a9774056a08003ad3421c081fc080013903d938805a08015052507f480060b14c8001a08033c102492c803a080062b377fa0805a0803bc301272c80840acd8b300000c80080802e19008984801e091fd800ee08001e72fe644802a080336b00c5b8800cc4bcf0000e6e4a6c00340801357003f0c80540ee16400140800c0711ad5480060291d0005a080259d00a30c803a08002ef009d68803e0969231000014804608000590a5f00807208004fd4f90748090080bed9000954804804ec3c008c15e12c036608000c1079108811808000490344b880440801d95010ab08064024df8005408001d334e120806e3d5064001c0802ec103447c800e1d9f900004080011b080012500ca69008c080b5df000170800c11555800dc08141b90003c0821ea923ac024a0800089080045d025b91000601c7ac000e084f1ab0000b88054080050322c6a0806c,
  0x803ab703f4e08024104e38003e0800551023b84802e08008db73218080380822591000070801208053ff0232dc8016081185100024080360800133080020b014d250006093bed7000018803603e67c0014080045d00988c800a0b60a0002a0801afb0146048008080eb610002b4802208004fd1dffb8802a05736c0044b9b0ac001c08146a10001a4801e0800ffb02aa088020080040708fa38802a08053f501c7a480360872373000068800c0320f0002823fdc00014080111516b09881b001d5280246bd4e7c0634080042dc30da480260822cff0007a8806408000b30674d08018080023308002e300978100060816d7b00102c800808647870001e4803609d43070000088078080999b007018800a7b4764005a080c4a50015c0800608027530290dc802a0801c090079e0804e1ba23c001803f7bc003808009f7009f1c804847534c0016047da800120801c33074e14809e08013bb00c3088070080630d001ba880e6c74944001e,
  0x8002ab00566480080801a05015664802a0800b291a0b608018498d900004080116f0031c8808006a83800400800989010b1880720eaa8c0002083d283000140800a039bac006602be60000c080756b0027a8802c080221b025a50800c080017b211588804e4eda8c000608000830301d080c60800d8d42d3b483e8080032908bd6482f07bf69401f8080085d11af2c802e08fb9110000188062349afc00060b6b58005208002a5008ebc802008022ed017fa48024035eac004c08de42100006c801a0804561040ba08004080061f0efc288008214b2800640e2c8000120801b47003b4c803c1a46cc004e0803b5f04bdf880421954140054a8246c00061e2a900036095c457000024805c080085302f51c80c6c3c5600282080004703df04871e080032b0056a080029c130c0004066e1c002a080011b00fb4080540800469005178802408052db000690801208030fd01df348006,
  0x82fc8003608014e7001fd4803601cad0001e07a7e40018086b69900015c804e434838000e80f15c00180800a8180fe6480520806b27000618801e2000005329b5c80aa01a15800d2080031d019b7c800c08000ad029f3c802ea3af10007808064270077408284a2dce8016e021e2c00100b4264004e79a3a000c00fc360001a08003010956b480760802329015f00807a04bd0c000c08002570100e48060083ff8b000044801e1540e800523ec1b4000c02895c0012080033d0091c8807a06d654003a06d47000120803f4100554480180800a990225b4801eb158e000020803167006494800451efc40048080062304d1fc802a08061c90050d08084080004f0db3d8801e9bba6400a40803e0900165481d80218040606032bc8006008061570010f8809805fb180030080092301ff78803c361c6000223307ec000c,
  0x802bfd00e688802031bc58003ca436c0008401abb800060226e400520800709048cd881b01aa3a800600805507003fd88066080050b00c6848062080e203004c58804802be580040080ada1006ca8800603915c000207df68000a5558dc0056080141b18345880de08001c108007cf008da5029e08000ad08000b3136c8100cc08017f5004ae8800e5e322c00062ad4c0005a08cfd40238080106900caa4833c080b91b002c4c8012058e00000608013eb05f46c800608002232fd61880260356b40084100f04001e02b1d8001610ad3c0048c7d5d4000e02f1800052080006707fddc80f20801b9d005188800603907c001e0927d0000c080003d095d08801208008415a7844807e0ab05800a808024af000968802e081836d0020048128065b5400e40800115080029302089d012044116400f40a01c400320ebc7804b604103c000a,
  0xed89c04baac932000e458c93800024759e400343415ec0080176af400468236e00002080049d009b84804611d2700044080b2690002688006af40cc00160801fa5160530802a08005b34d0b448042,
]

theorem S0 : RSFrame.seg 52999856000000 52999856998382 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004011445014010441400454100550504015055054151440410410014400545551450010551545554414555551555555455455450555555415555551555555455515551555514555555555545555455451555555555555555555555555551555555555555455555555555515555555555555555555555555555554555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999855991808 0x0 D0 7658 = true := by decide +kernel

theorem F : RSFrame.finOK 52999856000000 52999857000000 52999856998382 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004011445014010441400454100550504015055054151440410410014400545551450010551545554414555551555555455455450555555415555551555555455515551555514555555555545555455451555555555555555555555555551555555555555455555555555515555555555555555555555555555554555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999856 * 1000000 ≤ n → n < 52999857 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999856000000 52999855991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999856 <= b) (hhi : b < 52999857) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999856 52999857 RSData.cov b hb hlo hhi
