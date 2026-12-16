-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065152
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:01.480421+00:00
-- url     : https://prove2.me/submissions/0fc1ad06-d2aa-479c-b860-c2ac39f02249

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065152. Every even n in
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
  0x801b250012348094080a105002cdc805c080012508001a30150f500280e211c00b608063f5009710804ca3beb80014098d141000010802e041fc40006028ed8001402a760002817e530007208094a50010d480060813e010001e0805c0806155000278801c0842cdd0000f080fc0db9d800142a7e50004808004931a954081cc08030df000828831a0320e401da0802fb305eac080842eba1800060800af100eac4803a0536b8005a0658d40006081ada30006d88038080c029007be88064080489b00dd4080ea0806d3f0021cc800e080055d5d64f08036b964a40046080029308002c5047e0900563a4f2c000601a7e0000a097944000e1b0d90003403f2280030756078005611746c0006080982f0004108004080201d0063788060080061f0c2358803617a8c40006020850003602e224000e08023f3001e08800c0800dd504fb50802808010b1003fc09564,
  0x5910c01fe0807a0500583880624cb814035e12b20800b4080010f08007550126c100120dafac002c0800515053ccc8024cd2e5400280866b4500012c8032080786100e67880480800841084c08805a1dca1400581775dc0026c41cf8008e01f7ac004453fb1c005a0802e37001670804258c804009a18f738000e08016d3174394807608001f7008070809008007cd007dd080321eba640018080129702b66c809a080076104a478807e080010f3414b480de080015b0118508044081293b0000f88016080e4b50005dc8098080090500dfb480820800a3d089d18804e07e39c002c08000b307b28480120809b2f000a30804e09fca4001e0801d6900737880523bab3402a0069e1c007202f070048e080353b00112480220803119000ab0807808001bb08001f301b1e1003ebaac0c003c0635ec00362277800018080cf9d001390804c138078000808007c91d4428804e,
  0x809b7700414c80de080decd00160882c40812c47000750801a050594001e080006b08001011ef2c100ea080235906385c800c02e504003a7e83a003e40800b03388cf880066d5b64000802be7c00180f467c001208011d10011088030080076d00e4f8808408009a30058c0801236f1040016080440b002df080023efe1c002a0572c800782e00280042080028348583c8052cfea000056084854009a054660006241592400be08011a7000d2081b04219800014023c1800340806fa3006cf0801a080238300319c80ac968ed400a2481fe0000e01ed0400241b8324006c08978230000c480960804ffd000418801243c36c00480561dc000a4b27300012083721d0000b4804803ede4004439911c001e7c7e78005206a05c013e0dfcc8003e0800dc701ec2c805a2e60b80066080fb7d00032c801c,
  0x80fbc30007b8800a080a27d000fcc8044081390d00280480160800f9500180080303f04e0005604094c002e0802531000b5880c6080a8e5008ed480e405c36400120804d4101c260803606fa740006082c28700058880d8098ec8000e069bd40070080167501908c801e08000675b5540803e080467f00f4b4803c0883f8f0000c480ee080038b00cb7080140800f4d01b0f8806c1809d0001004437000e008093dd0003508126af0694017208001011003e0807a0815f970011a483a8d69534000a08011390244c8803e080245f0064ac8046080011b20e080800c08127a3000288809608088d30027b4800e080058f049e20808405c0a80016080169306a4ac80660809a9d000720818e0803109008dd4807e0774680066080013d49a5848004334a34002620bdd80058080111533c408800c0800a7f016920809c052038005008034bb03a6b8800a080017b080033500a94500ce06291800d008019790042d88042,
  0x8046f9030558808c080096b021c2082f814a9f001e008002b3080035f00d1d100ba12cb64000208016f9003ef88054115f700012080113905104480280800be905999480205fca2c00280800b51037c748026217f4000785a48700016080050b002cf4801208004ff00b700800c08015d70478f8801a0c68cc000c502f4c008ec53e80000e08007db102cd48114080079d003f0481f008009c710674c8008080134f20ca5c81aa08003c702297880dc0805c4b0006c080bc171658011a0b8e5df000004805403c1ac00d807e4fc001c080098f03630c8066082008d00031880320421f40040069c5400486ba51c000c08001cd0259bc802608002a507ac6080467fb80400367a03e8007e0803a27003a5c805a0862887000168802a08b4b0300009c808c080261503817c83365805e001f81d0d10000a080013d023034801808007eb03f5f4805a6d6db800120800b3f0266c48086,
  0x78f94000a055c3800500763d800546401f001ba2bf8240258020d840056955f60001c09c25cb000018801a0f394c004604c1e8005608009fd04138480dc08001b7015054815c080076d315dd480362b24200030bbf080000e08070c7000344803c08186d9000cdc8036080135d34f480800ad91394001a0a7e82d0000088036080004305ec6c80460803457018fc0806808009590772f080240800dd355cbb88066083688100008c803408002f918453c808c080553901879c82a608000bf2aa210846c08002e3017aa8801e197304007a0add28001e08008e10118fc802e04a01001940216c8000a02d5c4008c4da1640046080058f0b83b0801408026f50015c8807251bd5c00160800c770037c8800e2c941400300805ea500069480240914e9f00001c802208025e1036a50803c59aeb800480917e80036080031d174dbc802c54ec440046,
  0x23eb4001c035b8c0002080177b027e908040080015b026490804216622400a8080006d024ccc80b60a58b0001232eff4005a0800821070a388016080fabd0000e48032228bd8001c0802e1900ed90802a08003a112996c802c3c8c74000404076400962edfd000381afba0002808000df1e2eb08212130414005208003cb00ccd8805c080288100f010813e0586c4032e080463d0010f8808a0806ceb019e6c804802489400320800f252203708082b271e4002c0800ab500773c802e080737f00175880300801ae3002388809c16c62000142f3d5800280800d790d0158802cac83b000700808d29000210806e08038d700055480f608867af0000c88028688e1800140846700048133fa001c89948d0011204701c0134078064000a0800025132f90800c8da7b800c608cd02b00003c801808006bb238bcc803c0812e8700126c802c,
  0x36628014809892800960812b6b000504809c0800f1767af04806c080277f00975c8026080023b041c80801208013190549a480180809929000374803c081a08d000a24805a06da000012299b54000c1bef3c0030080be8d006a7c8018126afc002e0801ad5003228803e08d823500005c80342be1ec0150080b04b0003fc802c55483c00c40809faf006aa480a808005e705afe483d408be9401620805d670021888064080033714bad080143f288800ca422364004e080017f0cbe6880b00610880090080325d064b0880120807195002a1c80120800191a2cfd0800c08007cf888c68801c0877ac700018080360a41fc00aa080015b02e1c0801608022bd02082c804e080514901b13880bc130d80002206788400240983dc002608015290163a8812c143bf0018c184ce804ea085a12b0000548012081ccdb0003c080540800175ab7b78807201a04c00420323d00032,
  0x2c45406fe0804ecd0005b0802a3e12fc008204b1c80030080032b044cb88042aff4640024546aa4001a080d891001bf8801214200c0028080042706105c800c062b74001e1ef0f00054080430f003528801208003c7018f3c802a065d30000608005db00279c8096091488000c06bac0002a218cf4001e30d5f0004a0800b510274648004666ccc005a08009ad3061208008bd6190001202721400401c4b74000813b6f4000a465f780072080064d00252c802408004ff01002c8036095d9d30000308006080028d026afc800c3fe4b40044080f7d30044d480040800977002acc805608011ef09eed0801608003fb03cffc81860964680038a6abb80064c5e6e001b0080002508000e5a61941028a01d704004802da0c000c08003e51fe9f4802e09d0f800180d4688000808003290220a8800a9aa304009e,
  0x8001b1a8a8c880460d419c0134080aced00058c82e208012b304a71080460dad8400e608b978000a08034970066b48002019a00001e084ea1900017c805a8f3950013808016690069e0801c08119e7000348800c0993f0000208251e90002848010080a12f00a53c808c0801feb01efdc80280800ed5003ffc803611edb800122787840060080051b00cb1c80420800061564b10804a082467f000364818010883c018608024cd00247084240800b29244698802a08000a701842c80724356900042033c540024080009701c1c4803e25239800a8c0e888008a0806c5b0002cc801804175c000a08023b1000de0800c14893800500345c8005a03ae1400d206ed10001c0801f49010e48802401b870005a080078b24e9dc801808028bd03ee8c80660800e21029fa0806224018400120801bd700bb58801801caa8009a0801ca50029dc80501202bc0004,
  0x57480006e04fb44001608a4f9b000018804244721c0080080550d0002b480360802da1003998802a30588400b20806b0500bdf080b003fe90004002d090002011bb5000ea45b4a4000a080033b02b488800e08000ef00ff44802a0dc0e8002e080004f0666fc803c07a10c000208dbc790000808024314be80034b9b5900096c1f3a400180800cbb0c0edc81e0087a20900008484e20801c4f0053f0801e0ac31c000608011810eb618800a080305500a8fc8014d659d40030080cdfd0066f480160f10e0014a08003f1010eb4802a0802cb7000f18800602d1bc00200b80c400180800281007844801c2e4fc40008043184001c072a8c003e08001f300a78080280802a1d002490800808002415b9c60804c0951e17000018809c08021e90ef010801408005b3011648804608004fda436ac800807b69400360805dc70004a083b82ba9100044,
  0x800db7008fc8801608002570902ac800608011e705ece0801808001a52a339080086c2420004867ec50009a0281dc002a0800bc3006f1880b40800bb93823e080120800425005094801a14c168001c0818af90001b080320b275c005a080033b2abaf8806a27e61c003c0801cb700656480ce1431500024029018005a30a124009a0801c4b163260804a949d540046080008b36b1c08036080003d0800337066f2505de080023b6d59f880a80808d0100a508803417e560000608021fb00b4b4802608157c7001a78802e084be230001748024474a14003208008bd403d0080cc08005e7004b088100080550700610880b60c67d6500000480100827d6100045c806858c43c00521efb2800140491c000100800d0306afe08002058f5400280827f3b00054c80480259ec0012080057715082880020802e9300308c8544029574006608073ab00084080ba090a48900003c804a0d30d8001c,
  0x30eac400a00976819000024801e08000650bbdd080c82ebf20002e9abbc4001a082899f000550804809c280004c1f14d80002b791840018886e8c006a08000470538e0800809e07cf00001080040b7d0800240800287169f808006080169f02889c804a08003fb02a1a08046084f3550002c482c6c952a80028260388003e084238900010480160807af500c63080060805ae502000480180cf87c001a08000fb4e56208018b71d9000e87a916001284f37b00342462b6c00c49ce424005408a48c008a080025f080047f014e69001208003a133c534806c08000111820ac800e0800859008d108028080094f0db2a0803206a12400060807901000fd0802e28e384001a01a4a00072650b84028e080145900b620814208015cd002b5c803004afdc002c08035bf004a6c804c05871c01c40800377004e34829e07e3d8003208012d1015c348066,
  0x80024b2c34e8803a080015d01863c803e247eb8000c08000a702188080040d49e800900802ee7017a188020080b0690002d8803608019db015b2c804608094e7001e60803c080042700e988803279fe44000a0803b110451b080c008004e1080059f0098d100321b9004006c0476b400a0080a53b0001d480021f2e300012086e5c900002c80060818a91001a00807e081dae90000dc807032f2ec01989011f4037208764f50000308074c37e380130080b8af0004f8806634eef400420805d1300afc880080805189004fb8800a2f136c003608004bd172bd880140800ac101544080285f5c5000080867a990000a08036802504001e080028108002c50099f9001e08011e719e8d4804ca7862c001405bd2400cc046cfc0078080ff1d000c5c835808000c7022524804a08020290085f0801208008bf0442ac8024080241900445481960ac7b802cc196cc0004e0802b130035b480220ea660001a,
  0x80119b05d7a08046025404000208080ff0147b080300800a39001f9080401c4130001208004d5036a8c803816a69c00b808051a301437c80201554f4031608174b500024080084831f0002401c3d80024080960000409e3e8010807f068002a185ea4001a08002ef08003d7006e01001202bdfc003603d8d0029e08423af000114822405bd7400041502c400082cf84c000608005f305a2988034080006103552080140800137011dc8809009dfd8008208005db61cf8c803004b264001208007f7014af0802608024f70066a48016182fb80002396eb4017a0801f4b04d8a08090059c00005a0e609c008208001750800223077ec9004a4284a400280800f6700299480021fb76000540825e8008808008150cfdc880c823f57800de0807e7d00f6ec86489e311c00640809f23002094800c348c54002408005ad0b0d3c800e,
  0xc862c00361f652000180e5630000a7d4504005402462400121000053b1d410808408002590e5488802408027b304c74080140807f87002188800c08076c3000a008030080832d000560802a080075704c00480180801da51a92b480e4080ec290001c480e2080188f0733508020080204700875080e8207a800218490270005a0800373007c54828c08008e1029f04806c08002dd00f7d480060804ffd000c6080a80808df50019b080120800ad91bef04801408092870002e4803608003cb08004ff008169000a08dd3db000024810208025bd0010808098164210004c0801bbf02df7880ea080a22f00d3ec802c08012af141c2c81541207ec001e08015c10012d8802a0805d6700ef4c801408019b501bf44801e08006a3635a10804808b93ff000020800c093a677000038806c13aed0015a080102b001584842603cff0015244701c00229b9d78003e1a0954001e176710000601c3f4008208015b5170ac08050,
  0x80026903b2a480201800011ac4ce4800c0c8637f000004800a0800115031d88800e0802b4b0441bc802a2348a8001e083d7f500008c80121f94a80136019d7c003208001a5021f28802e081925900015c808008039e502055480340800dab02fa24801208179050000c08032a430b4007e17a0e0015a11c3dc0344511ae4005208001a50acc8080266ffbbc004809a1bc004676b5b800380674d802e036b9b801d0080062f010ef8805201efb40012080026559f280803808016970027d0800a05ed640008089f2c006a0800f59001098800272ca54001808055510072dc80040801c2b001fd4804a12fa88006002de9800160a242c000e080acab000ec080220812d51002f64806610ec30006e8a1934014e08034ff01d74883ec080263b004660808e02f10c00aa11143002560801a930f315c800e08008f99d5188801c080005908000c740f6510032,
  0x80023b96191480840630cc0006080602300102080480806c5b000690802c083a5770001d8807e0800e590016e4800a076cc8002c084cd6300007080580800fa100fae0802408236ad0000d8802a22905c004808005c901862481340279d4006458a3f40032524720001c08010a30017b8804a08a02c018626bb5800c60800bcb1e6464827a08826b700013882240800d010019408120080215b01b580802a0806f0d01e824801e026810006a1217dc001826aabc00062381a0000c23a7f800020801475002914801204aba0000c08001918f2f48801c02e590004a08001df0bd3ec8006080303b03101080700800e4b038eb0802408000d3237e58801a09bc74006a0800101057a8080840800da3001ff8810e0801273005ff48134080a0330017d480180d0ccc001c1ccc2c00c60960000230080024b897e20818a0804db30009cc818c08001250175d480680804a3900cc448178,
  0x4ce72c00de0801169298b78800808154d900032880cc0800ffd001ff0801208a951d00006481c208000b5042d88811260284400420803b9b049f20802608004691ee46480060828687000ad88010167e98000247a28c00820800dfd001f208014088e6510000e8801c1000011adb740800c28e828007408004bd015c40800408000b33b0c28c0bc0800419148840801c0801b3b000918809c0804f630006308024048558000c0801d9501e3f08002a579e4006a01ef78002c0800cf100ed40805401f0a8004095eed800d87ceac8001809e3e870000188062080080f2a93ec80d0773c1c0006088cac100004880180800175042d688006080a3a900036c807e08000f105997080021a204c001608004e106fba080300800b6f00198080b00811cf5002ae0810008003ad008460805a0802047058e9c869802261c00a80d393c000c0805179001124804608964730000188044080f02b003d40801808017b3008630802e,
  0x398e80000808332e70001d080a0082286500099081ac34a738020a08039af0050fc80702aa71c004a085950d00007080360800b1501838c804608060e9003a3880ec0812017000880800411fa48001a080040f13f70c80360804c8d02c1f8808803d2d800a43d7080001c0614b8002c295430003a0b65ec003e08003f5996e008046080250103ccfc800608037f700061880d20804d2f001e3c805008000a7080045d02c4350226045df8044c47e64002ce5b51a40024060564004208004cf06cc7880440914f000241e14f8001e0ceee4002208431b3000558807494dc60000605d05c000408000d303d68c800e07f4f0000a6b42f4007808136490001d480380800be109c3d48010080230b002814806e6a6300000a0800a3d1bb0ac8026508ae000040e2ea8001230c2940054080263b0030b48086080033701f1c0828e820cfc0268,
  0x80c64100023c8094081b3530006cc805a02265000020b97c0100000480301926d4001e04e430005405955800100dad1800540800c61003f00831a0800d010d3bc4800408002870ab6cc800c234444002450cbd4000834bcec00d88a1e6400420800101080035b014d2100045ec6c8006008009850038b8800847f2d8000c203870004808089230003a0800606d8040072080f941005bd08030c8ce90000408000e3348678806e080157d1518d480dc08015c10025a48008bc941c0436ab7278000c0800737047520803c1e0c7801c808512bd0000a8821e086e01b0000dc8048088599d0000ac804c0a0149f00000c800c0d15ec004401ca2c00342f592c002a047ad8002608015c503ee04804e08004255b7cb0800c080529700e948809a080e54b002e8c8014080042d0071b48028378b7c001a082f0e1000118803c0802eeb00140080166db5f4002a,
  0x800d2b080858800c1f1aa00030080025f060280806a08002d703b64c812e083d10022008037a9004950802408008f9005a78800e0ad86c001015b10c006606cb400048036090001401df0800580800709009b88808c080020b0262c0801e087118f00002c803408011d10316ec8012080276b002358804e9018840014134fd400b2a3f8f0005c069898001c13e420006608029a7002f1c82480d930c007c080d34300827480927fe75800040800107080010d01db2100b408005fb00b898802c100002508000650c5ea1001e08021e50011fc806c0ba7ac00c60839923000380839408008bd00d5a8801a080214f02d884804e080006b08002a10bbe29004c08005f30f999080180803dcf000fc08090073ce0001a0800b9b002d1c800a0801e0b02a7c880020862edb00008c801e080042d010b5880280802f5101f608805a0810dc500335480c001a6640096080d98b0031c881c260519c00e41e882c0098,
  0x8723e50000408046048114000e081167d0001a883f40df950004208005db00297c807a203eb800960822705000404804808678dd00016c80d8034b340046080071f676740801817991001c80816eaf001e00804a09b45d700001c80962adfc001d208005cf053fac800c08002930a8f9c80601026cc0006170898000e0800dd308f3fc809a01ad480002080078b03421c80a83296d4008827051c0072080102501e2a080200800fbb0011608046080f6970053dc81ac080012504790c8132b6d4a8029e23d33c003c5b716c0042080083f00cea0800e08003ad2af6c4802e08000d308002ab0154990044082e237000160801e08000710532c4804208e2b5f00002080d808024d902249080d0080045d007f50801e9675b40008081e5350001f4809a1ff2f000060806c31003534801808013d500764480320800593267df0802e080011b112efc805408025130011dc806c6ee2fc018e032de802a0,
  0x809c35009ca48036097bb800240800f472d15e08372371e0400de74c440013c08328910007f8804408039b301ad408036084c23b000214802e0803d7502e938808c0800e71013d6080160806b1100fb7c8086082d8db0000988076080b79100051c800cba1cd4005a08007c3015cf08012080918500267c80080a1c5c0034081fa87000e64804e126df800480834f0900004880781683d8000c88c8600012168b4c002602fd5000049037c800360800935025eb4806008058d500057c80e6135d7000c604ab34002e0faf3800480802cef00061880482000007a5271881400803983000bd8815c0800407c39970800a080009d052ecc80cc08000b3080025901ad850176080089bad6af880160b3fc4005008000290db0ec803c0800115014c6c80160800833012fa8800c080215f0821d0809c0800a393a0728800206dcac000c08011c5004144809a0801fd3037ab88048808ba8009608035410014dc8026,
  0x518704019208007f707df30804205e01c00a6190080003208037ab02a7e4805408057e50184f4802a080008b08002330375a1001c0807f39000e58803208017b900273480160842a25000168802a044b5c0012080946d0001e080808e2da000be080050b080060700504d0018080071f00e30480560818a4f000f588204082be0700008080280800bcb0166508012080856d002a9c805c294f2c000401a0dc002a5c6e080018080222500cb58808a08008290051e4806c08001eb018114805a08219eb0007f8803c060db00018080134300a38081d008026f50f0760829e0800a3d0bc6ac802c08016bd08e70c8010081c27f0011ac802a080017502c628801221b64c001a0cb080001008002ef080044500ee21000c080032b005bf880780800c91007d8880140b1550001c16c5d800bc08007eb001e8080460800a81001b54805c0daf5c011a0801ecb00774880c426fb80003c01dc880006080052f008d9c801a08003d70042b8805a,
  0x80297503018080567e8e0c001c0801a2f0009cc80360800d1f0012308056080096b8425e4807c08000ef080020b019d05451208000bf080018d114659003c0801b6b00271080cc47c51801f208032d10083b48046024d98001a081d8bb0003f4802419f8c4006a08355f3000078801e194c040030192dd4001e0800a310059408096038ae4006611c08800203b2ee8000a080006111c0dc800c080094d0b33f480860811aef000170800608039bf000cc48064026d24015ebabcc000f001a62000246989a8004e01eb5c00520802db306ae78806c30948005840805e80012080091d001ef4803456ee9c000207c7a80030305f480030080f4850001d8800a2c38bc005a0328e000480807d9f0013b0806202b32400469cb8800042080a70f003744800608023d5004290801e0803bad002544805008000b302d8fc803a12ace000500800fd1021a008246,
  0x19e38000408004cd003240805008005c94616e08004080003506331880b40802335088a70808408004ff2a6228801408191cb000a0081ae0805a670048e4831e080004908000b51617d9001a08017f501675c809a080f2a7002700801813aaf0003e080074520825c803002b24c0006080ef950000f880420be02a5000004804004170c012c019bfc0096b006a0024042fba0001a08002ab56811480360801d63002140800608019db009484800c5e00f400520744d8009c08008e10a62c0800808032ed0017f0810876e82002a408001fd13a2388194399850002414ba4800160800bc300155480680805fb30005e48006080481d000fa0802808004496e7d50802008000b30393b0800c1fe47800ee0800ad9007c44824c84d71c00140800329005a64800a080048b0109c88012080f20f002f64801a08090410007f0803a02aaa40002080026b00a0a880540e4170000c0834a150006b88028acac880054,
  0x8062e90011dc802a0802e8503f9a8801e0800e4b06d61480080800dc9007a8c80160812cf10014a08008080018d02e3d080520d98b4003e080029306ea108070036450008a3320640056080647500043082162643940094423f2402d80649e4017866d764010e080654b000240801a0bb33c0030562784002a0801931002fa8800c081eea70013c080240802dc5084298805208016cf0062ac80080801f3900160480360800b290c43e880121ef334008408210b50000748010081a75b000c2480560800a750051a080580800599008310804e080003d06a5548018084f5400a80800065a22bbc8102080017f080025f00d11102f00800d872b13f081360805c4b00174c80d23ef820002a0808e7500414c80501247cc00121d8a6801140f58a00066073b2c006c01a954026e0800355cac1a0800e02ebec000a080063d004b30801a08026810497b4800a074dd800200ba9680030,
  0x8002bd2b6194807e9cd308020c0bbb5001b6080624100334c80343353ac00b00822b110000dc805e080006519a5208194080006502865880244fea900022095b63300000c800c697d64001208002411e9a508036367ca400122437e0004e08003e5006ccc80c80800cfb7e0fdc80220c0810002405a1c800020800d0f384b54800a023370002a2598b4004402f60c02be784c5803000802fed06ba5881bc08000e5080016f05f181000408009431926188048491bc800120810e770050948048b8644c00180855fb5000054803609f0447000018801436f310002813c92000180b9a90001408077b901893880e80800337014328804e08004b1669ccc801a6b1008000c35c2d0000a357924004a08b0b57000098801008003c7626e98801808261110000a880f008016d902fa18801808018c10045788054107d6000305bb300003e08014210bf14c804c,
  0x3c1680001428bba800580801625026bc880960804b0700222c802a080033b40a718800808000e30220e880640802bbd007b90804808075b50099c080186c5670004a37b0ac002208002f5017508805a080120d00228c8152038ae000fc0aecc8000a080280d01265480260817a8b0001b880dc0801843003390805a080060d03026481020805455022f088318a16b98003008001df75952880502b1288001e0802d9d0354ac805436d94c00ba4c91f0000ad4bd64001a08004c1005e48801e080c6a1004ad48060cb68e4003008ccd4002e080732b0006f080720800503005c648074081665500193482381d580c000608041b7004a58802c080259f02d6d0800a2c83740038399f4c00100dc4f4000e9c89f0006603e8dc00220801bbf0077a0803c0800bb90685c8806c19185000440801615008638804e080982900f3dc808402114c00120800971a75100802e,
  0x856fe70000ec80de080022d351ab8812603f224001808008bd0d3a248052088eb6d0000d8801220b974008a08000fb02d1e0807208000c1080010120214d00a410894c019c08020770015cc800e83c4e00046280c140018080110b006f3c800e0889180052268ac4009c476cc4003c0800c8928e3e48008080406100af84807c1d454c00aa79959800a60800a63286ecc81bc0801a7b0205ec815e29e80800b408000ef035530804605b0440038080de7700131c805204e930002608015830014d4806625c2680054c8b490000408008150158e8803e088298b000064804e080118325b17080287aaba00002048cec00044834bc00a8080a0fd007b6c803c0800fe9026004804808003fb1d864484640800611005e048024080aa83004424805e19afd0001e1bcbc4003c08043eb001b54801a07718800460800d8d009d2c80063f0cf0000808000bf1cafe08070,
  0x21f1ec00800803bd7044914801008001252208b4818c0801163004434804e0814233000db080e06251f00048030d60007e080195100166c80340806f3d00870c80388a0f74000abf31d8000c0800481024360800e080458f00275c800628151800185efe580090081bdc100077884b601c3b401de08000b50e0700803c082705f00064880c06cc40800b408006fd1b2be0803c0802969000fd880125e647c00060805ebb014ec8800c08004cf104fa08020080010d00d2e0802a08001b103462480060800f5b0017c0802a7b538c002a01c8c800ba08376c30002e480760807cdb004ed8804208be9c007e76a2c800bc08000a3080040901894102ca083d50d00004c80a6080677900042080020803ba50007e4801e1d88a0007c1f4778002408007450cada0808401b888002a08136270000e4800608007ed0185888054080760f003270800e04df540096025cb800fc08009ad001bd081ce,
  0x1024a802141f9830051e08019930c84048006080051b019268804202288c00282664b4000808066c500320c80123a3360000a09234c002a05ed28005c021580000a08003470540cc802426b68c001201f80000d208001010450cc802a08000e502bae8801408011d7428f60800c50dc58003a080089b03c3fc80b6b961380046087837900002480748671fc01300490ec01204ee5bc011a1edce00188b55370015a15ff5400aa407108005408003e50800647007d21000a08019b5001a64801208001b15db688805004dd08001c08126710000f0801408036af034af880cc080f2db00115080240de788002a2dc49c001c0800e71003084804e85a820004a080358100106c80c001a81c01660808fe10006c0803201d35c007665d6f000a2169fbc015e06f970002e31e93c007e386e9801aa,
  0x85a0a1000048804e080158300873c8102a9f9380068088764d000088806474aa80001a026e24001623ad2001f80800527004c508074100003d138d78804008018b300b35880260805e270170bc807e1b9580000c141068000c28c93000100230d0003e080048102b80480e455b67c0042080044f9909388324081500b000a608088088ce81000090801208505f100006c80260802da100122080ae36beb401aa730690004e08004a30983ec801630d9c800080801bef008b18801608004ff0191f4804808024bb00e424802a40d178001a2a4ff400365ac17801020c755c002835a93c0012080606b011c10800e03c7fc0076080045d1e793880080864a0b0000c8801208002f95364a480041160640030047cac001208003d113d928807208003050394bc804e0801ae3001ba880120199bc0024097318300000c80180317c400361ecea00044,
  0x80be750001a4803607e3c0003815b3f000e80801319040e00807808002c5010290802a63c24c00062800003b82450806c08016eb026dd8817c0264a0006a0800655009fe480063318000048080024b080038f0194d1009227f6ac001002b1640036080033b2f5ec0800e08041b7000f5c802808019790076ec807e080074502db58800240e4e40190080be9300012c820608016a900152882d60804969009a64801c2aad3400480805b0f0008c4800608004eb0035e880140800883011a8080c0080015b0149008088081a69f000ab0825a7633c4004801ef04004608b6d4d000060800c0803cf70006788030357a38000c080138706357080444a01e800240808c8f001b4080960800dff5fa25c8046484cf8003c0800cfb0059d0806608582fb00012c80bc080bbf900459483ca03706800203f45f8009ac3735c0024080033b1086b480020801fd30196d8807005c868001a28db240016,
  0x512404000a0800709002748806c0809f3b00972080320800b930066f4809608010a5008690803a084f9d300003c801e430da0004a0803325004dec804e5500700024080183b002e48805a08004cf01e0c4802a1c89a0005e08097b1000444800616069800320a89bc023e080016108002e70222a903d208023c505c06480060820a5b000318804208002951b978c804ad6d8300024110248000408000830341a0803c080425b023c28803806d37800240801e4f00299080280800907c24660803e9d7f54003a023cd000682a0a6000642392c80036080039717b7648038067e1400361470b0014a03368c027c0800f5b02866c80f60806d7f0011f8814a0ae2a401b004aa8c004813dfd400226faa1000320802b970040e48006620ce000180807e43001ab0802e82d2a400060804445025a5880c00802a1300b1488006080ac610009e4801e08004c1c76b00802a,
  0x236c5c000a081a309000c308036080105100866482ea08007730081108106777ef402960801279028d68802e0eb5b400622196580070020d78000c122880000c08008ad0e03b8802c0800f250a63f080f60c353430000048024080062b003c1480b8080e7f1000b64801a9c51f8002a0802417016264802408165ef001664806a080341901e8288032080131900c41c80060807ef70007588076cffd74003208016130013b880220800119aef264804e0801dc5059448811c336af00004562938000e0801b050087bc804c059ea401da93708003b401c81801801e9ca800ea3830940036080033d036d688012cc41c400540427bc002c4b5edc006a0810237004c20808008002d74d16e08042080863f0002b4801e200000b1eb7a0802a08007d38fae44803c0800de745fca48030658864001e08004cd7d7b68800c1a91e0003c08002cf029e7880a80800083a07f988006,
  0xa3fdd700000c800610f9c80032083e497000104801e3136e80066128e5400249f94cc009c08039830006ac8088080007103d4dc807a302408027c0385f000240d01a8002e0c579c002c0821a9100014c803c0800c5b37cf34806482d2440036081097f0013f8800204c7d400ae02c0a80088082626d00007880960800eb1011274815c080e22b000ad480140800d87025de4812608006ad091ba0804c08001ebd12458800610000590700d4807808dad400d2080277f000d6880120805d470004bc80ba0800bb70a3bf0802a08001df0516e482c60802f4502413082823474f4006003dfe40016080002b080003b0a7941001807b150001a080068503940480180804bb300581c802e313170003005c250004208002830b2bcc8080080025100a90c80280de90c007ad9fda8001c0800de701875081b8b68e80017208045050008f4808415c42c00263b3a280012,
  0x47046000240807a11000d688096080a757000b3480c815d604001808013f3005cfc80b208031730039a8805c18eb7000760d616400b60804b1f008c18807e080732b0017ec80160800061080008983d3310084155778004808880610000a88062054c94000608004c1010688806608033a1006af4801633d5f001643bead801303144d801560800dc7002cac8132287b9803fe08290830000d480460800101017d30801208001912fe11c801408058d500076c8030080100f1cd1d4800c08f9e400040802f7d000ad4807e023118002c080dea1000610801808020b1085b20806608049030028b4803608006a309e168800403d02001b80312d0005a1852b4004202d77800d6080250100321c80de08001b1043ad080440b95d8000408008dd090fc0806c083dce1000168806804c5e800a60803f790042cc802a08a552f00001881c81d2458025a08dab9d00006480642d92040054,
  0x8005a71cb74480320801615006440809608273af000b44802e08004d50e797880480800565040488815c0819f7b0000f0814c9077d8001c08074fb000d2080023d7dbc002e0802e3f0107408014924a4800cc08001fd013f0081aa08012d10099c4833008005150033d4806a06c408000e083fa4500037480720813e80010080202900088880060800095067584800c08011451aaef480080805053000b2c807830cd0c0034080a9b1007adc80600800b111ec2ac808408468400bc1e21dc017e0800359009c9080440854955000038800602f6a4006a08000250b85d8806c08400f30003908002074d4c002808000df04f68c8030040a640002126e48001e0800175162a9c804e080035f33ba40803c1171a8009a080084104439481160856d8003c080891100a55081660b694c02180a0e2c008808002230477848026137a5801ae468294004a2a0358000a08364d30001bc805a,
  0x80a3d5000438818808000c15d46b880160c42e4002c080a7c900bccc823a5701a0003c5d37d8007c02e35000326ca5a4007805a34400060800a57005650801001fbf0001e6d9794002405733c001e0800bc3003930805c08181d5000248805870f008006606d734003c0803ea10008c4805a08511e7000030840842d6800006929c1c00020800c07001490804c568728003e099584b00001480544e13cc002208000c701713081b8080240501e40081180816403000570820a08000e508004eb026a85002c0891ec0054020ccc001e1f3280001e08001c10120948004bb6bfc000208050a101da688022049104005448564c014c0890e5900001c80720800295005b1080b8080043f0c3a208002081d36b00007c805a27302800a00802d6102be18801a080035f1913ec817e0802881066df881640800829003c70804c14e81800420849540018,
  0xbcd4c001e1346c000841010080022080016f064524803c01f254001404747c00101dcb4400e60800043080008906f47900fc080069d0fa33081426db234005411ca6c000c08015b50afadc807222c1e8007408045f5000fa080820ab8c400aa08019ab0011f8802808010b1002aa8801803a398003c080038f012f30800e9cb9b400280800c6d008d9c80380800827006224801e08195bb0003b88006958c2400cc0343f4041a08005ad0033a0802208010bb002d84804202191800ea0800d2d0394ec806e080524b001fa8802a080045d003764821a355e600020083b6210000a080040c2c2800060807d6300729c803c080166d04f9d4804a0800907015ac08064c63258004e0811bf10016d48008080a5e3004aec8180080569b028814808a0477f8000a0800107023a9c80620806b95000460800a0621240002081e9910001e880a642eae400240802e1905d8dc8006,
  0x800511030764810e0201e800120809a8b0008a4800408c37c001a080539500a5b8802808b698001808005bf43fd58805a083945b000504807e08056750002b8800c08026810013b0809802d0e000a00467a00092080f305003a6c80223429d8002a0800c89002c34809e36eee8002808374b3000588805c080ab110067a0806a08005a7013164805a0805f3b021c7880da0c3fc401180cef6400d80c91d4023008305b90002fc814803ae3c00320553f00016022c1400bc593f540012350d68000c0800713c65d108070c54a500056100005925473481f6100788001a08009e300829c8064977cc4004a829f78000608c6ec00461e8b50002a01ce6c001408006ad00913c80660804f6d002a2880d008001b1388f3880b601cb2c004e080f769003ac0812449c698005a3da934003c08000d31c28f48132084a2970001c883b6,
  0x843aef00018480341f2c3c003608010c91a0bb0801e02bf8c0012080a27d0014d08012080015d08002ab0338c5009002cf0400560b0fe003ba217b64002e01b21000485be240000c0497e800181516f80038080013d08005b300e2d9025c50373000860811a5f0013f4809c0b0a8c0022080074f014838806008029bf03b47880420bc9ac004e0801445013c0880b647a53c016208047b10003388034080c1090002d0803c05aac8001408002e7283250805837c3800050080252700c020809a080703301ba2c801208000d30235c880f8080036d004e58804008b3b7900001880f016b018001e080202d000984808c09ebcc004201ae60008408004c1577d08805e0801a7b00501c80aa08018130010d880f4478b60006e0724cc00520812a510001e080b4080003b0416b8802682bd3c0006618b600012080184d00b314817e080794b00990082ae0248ec0168,
  0x410e4001e08094c30018288064080009709a4d0800e0802a01005aac8028080189d00609c8008b3412400340800e2702c79c808004cc0c001608002d70351c0802a0801e1700888c80ae08619002300800f7f1921d0838808002b307ec608056080fbb1003314800a0c25e00114acc6f8000e08023f30c66f4808226b458012c67a7c0000e0831d1b0003dc80e808012b5009384803c081cf5b00024c80440823a2f00020c801608044830005b8800608006f107821c8002080005308001fd0535b900121965a40018080195b0021948022080189b193500800e44be04003c080179f04183c808808069c10012e48066b34750003c0837480020080019902bb9880300e9ae804ae48a4c40144b2f9ec003e080f70f001558801c668d60003008ef8000265706440006081ee1b0000988042cf5d6400d20805a2f000a008072080083300ae1c809c918a84004e08011e700654881c2,
  0x8045410061a080361dfb34000a13566000124a3f1c002c0827c07000374804c080215900137480182c0bec000e08664030000408060284180000a0800bf5001d34800e0801c270027d0805e0a4f8ff00000c807807391400483bb89c002406faa4002a08006cd0190f8807e0548dc0066058110005a08001c908003fb00d675005a08024fb002058808a080007104fb6c80ce087cc51000178803a05772c002008003a100868c801c08005e7019b3c81140256a400320455e0000a5df42c000c0800af100189c803e083956f0000e88138080f9a3000ad8848658e9dc018604739000420747dc001096e70c001e7a271000182a41a0002a0b9154001e03ea300080203a70009c05637800282722c8000e0fd1fc000a080056501e4f88018080230b04b9a880aa08005db115cb4804e08035770050788004080300d009e10800e,
  0x80062b36fc08802808001a3113dd88042089ac6f00009c802408cf94001201dfe800782c5278007a9a2e0c016c08001f31c9ac4801808001bb009e64802a080091d0508c88090080049d2cbd8880140806011000e508054080042501af48800c08010391d10d08042080018d00ae74805e11b53000300805cf9018bd0809e0baaf4000a0803ee700168080960800a5700db9c8002081a30031c08163f7000e28805a01ac940042a4766002a2080143b004bac806008b6c4500001c800a0800a7b00b2f88038080006b13d828800a0800337008994807808049ab00bff480124888b0005a080077903d254801e08aec710000c080389ea1f0005499587800400800c950030a880260988575000014801e0800a93bf6120803098efc0005e047d3c00bc080210d0c2434853477aa84013205a4c0007c0800dbd08cad880260800fd900fb2c8004083d6e70000cc804208001b79b5b9080f249766c00f6,
  0x2cb98002408000530800593070e91003c08008cb0ba978800e034e4c001c082fa403505a440c007240c58000300801127001ca0803adaa534008008038ff001484800c081bcb300008c803a4bc060002475b02800bc080097100aae080c6084c7d1000064828e080007102ee88808a08004b100859c801608020e300c8b8803208034690058b48004595df4001e08002830097508068080a1b70002008052093031500000c801208088f3000f18803c0248400042080d65500174c80d2080010f719c58809c08001f3080021d03a621000e3dd564000a028bf000061db23c0014080bd5f001664801e24e6c0007c08001f7828c188048082ada300016882300802cdb002c388012080aba700022480160807991005c58803e08072a300095c808208005d100f3d880d208033a1082a4c815e0809ab700149881c8050d08000a08007eb00230480381c70a400126c9650002e08003b3057b7c800c90f0240002,
  0x33dd0000a0800b5d0553bc8108477a8c00b6910f0001de080015b0275f480ec08004cd6ad66c800a08058f90002e8800e0c53739000004802208889c90000d8801e08042c5002f0480140800ab50015148012080eabb000230807650dd5c003c139dac0068081125d002c6c802408013f3000b2480a0056ed4010404834400c005c954038408f6fd7000014805e11c3b8000641a564000e01fdc000300816c390003e0800ab39154003c07b89400b40806c5500036c82e26594d8000251e5540030080034709617c802208000650800443024481001208010c915591c8050020cb4000c08003cb00a09c804ca7646c00020814057002708805a053f2400160823de90001c8804208001eb016a94803eb66fa800b446cb400070046f2001a008006792a896081f6080049d046c2c810e0a8fa8004234fcbc002003ed8c001e03e6480040,
  0x275ac03849b9d9c001a08007e1045f408018080dab3007a50802a0800bb70041d48028080076d00261c80561f16c00040080006d02f040804406e888000c0213a0001833f5f0000c089cad30000288022080013704f11c80360803b71009108801407de00001608001cd04b5dc803090fc3c00546b7c6c003221f9b800128778dc00180a49a4001008011a509d56c869e08003373c5e2881a2080358d00429c80600800593067b3c800208021dd004c90805408007d309fdd88036037754001e04e260004c080d513002538804408775ff0000408042080003d08005270b1cf50010080bfd50001d4801208000a308000d301ff09003206fc2c001001fc740002080f925000370802a0cdb939000004804608001d3008c10802608078d30061e4801c1e40bc000c02718c00a20815f67000210810a0803d75006ed4806a080c7c10001f881940806155007ba0802208001a3107f94812001dfc40086,
  0x27bac012c0cc1bc01b2a4307804080800515033568807002d7c8003c0803d91001a70806001be70000c0800c6d1f1b9880e0080033d71ee28801c0806d0f017a00802606f20c000a284a6000300800d690b88c0800c0a5d98000e08032d10027ac8022080b413003e88802c0231d0003a3b58e4001207d538002c08007bb008780801c0540d800aa3e2a9c000a080013300ea6080620843691000094818a080103d0125b8806208008ef002b84864c0800cb5002514800c08054550029dc80b40808bdb000954806808060bb002b3c8004060114003c4210a40014019d9c0016b71728000e3228d4003c080059f0160848018080011b0252f4800608238c3000a188066080452b0256fc80040800655035ae48032080024100b080804008004b1005100803e0807f33000c44800a0800d2b754770801e0800509049a348078080a0010013ec813a080121f0080508082080035900720c8468,
  0x800edb0077a4802a04cd68000608007455b52fc80160803ab700acb08020034930001808007c3003b00800c4bb608001c05e110008c0237c8007e080a129003814801e2383a0000655a44c000408127d3000b348036109f2000482483d0004a0846efd00005c80300803c350062e4802a0800f590026c880a0083387b0005b88116081784900012480100800cf100df8c80420800dcd340bd8801a08ce56f000014801e080029501a518807608020b900315c80c23fe018032a080385f0021dc843608008e90b614880440446300006080089f32338c80060c86180076080038f00540c801807ead4005a081d6b700112880060823f530000cc803e0816619001d608022081662b000b94804a0800f5300c518805e90a41c00080800e2f0df8a4801e0811435000280804e080340f009eec801826d4ac0058a8cc6c0014080019108001cd0137cd00220800acf007cf8805608004fdd67cfc80580423b40024,
  0x800ffb002d2c805a08025310084b88024bb0b10004c080730d00ea7880244ab9b0011008004eb003dd0819608030bf00dd4c801808004190052a4804201f4d000b008048cd0015d080120800bcb182c14806c08064f7000f8c803c20605c00dc6c384c00140819f21000104802a080055108009f7002c190010080003d16fc98802a08008a502c664800eb3a86800d20800329024ebc804668926802300582b802b8080ca730005c880a8080067f1c370880d80800167010b288058135048000808080e7000578803a0dc89c002a01f59000120aee1c000e392b90001c0800ec32fbdb88012191a24006808037ab000824800c080335f0005248006080001d09c4008040082f011000a80803c152f28001e12f924000e0800b6509fcb0802808008cb0028e0809613050c00660800fa3010068819e0975b9b00000c804e080abc10002108528184440001e2ca87c000208005d500ee008102,
  0x249b40018080150b005784804e60c540000608229cd00018c800208000e90165d0802808012310063608068083e0650003b0806a08000c5020bd48068656354002404784c0046080018d89e8d8805061f148003c08043a9023f0080f04a5e200078089bc47000050801c080594d00094880a40800cc710c5d08082080199300f78c80082e877c00302e68ac000404f47c005a0800313080049d01278100784a2890028a08002954cedb481f60370b0020c0803f0b01937880ac080008b0367e0805401a1d8000608000c7023e7480e002528c000402604c006808002d7009a64803010002a51eadd480460a0ed8004e0801b4f1ea49480322018a800540800d2d003bc0808a08196f30004c4802208039af0113888008019a18003a3805a4003c3b595c008c08d30b700001480f402aa14012208074390118d8809408001b1080036d01cf810354095238001e08003131c84d48008,
  0x803c53009674804e0800de500bf18804ec23d1c000405403c008c08039cd00d61c8070a7ebcc000e08d344d0000208046027e7c0050080c88f002884802a0800a1f017de0812008001a383dbe08130080006d051f00802a04a70c00180806cc700b274804a080260f0076a8802e039b64005a08453a1000228802c060e80001005f22000021f5af4005208211af0012a881040b31d000a02631f0003807660000ac080775f0045d882b405b6c001c00800f310102c080aaa2754c001ca231ec000e08665d1000038804217e8d4000a7bdf800006080157f2d72cc80140353d400a602580000b408000431cedc880120316ec0038083b8f1000094807e5fc3c801d40803eef031d60815a0a1d54003601f5c0001a080095947ddf480280800ae52910cc807208001f302161880381091f8007c080002f0f657081a00803055000f7081d2,
  0x2b39c0018087333f00016c800c032ec400a02f9f0400847c7f3401100a8c2c00e40804555004094800a3b9280005c0805e0d00ee28810c082baab0001b0800606a04402a03af7dc002ccf837400a60800ad9030fc0802c187da800060968be7000014800c021ddc00c608004b1823a4880160800abd0014f481e201ca6800780801795002c7880465668ec00080805d3d02c93c806c0803c0d028474801e0800d8d0281188082624864002a1b195000321fd774003a080026596ac08803602b29c002408013bb0112ec814c161c0c008803846c002a080059f0057a8805a0800517043a94804a045d000006588dc4001c26a234003e0800551004c4082080676b000680800059080009d976a2102b008003d717f400817a088af400de080008b080018503bdf1001441f8d80006080094312ddb4803408001994d781c80141c8a54000c,
  0x800c312a40a480020804df90002e08042da78bc001e9a922000180800a9303a8d0812a0803c890204cc806208005110094888060080004f08001250bd549001e080100301643c8058054dec001a080158300554880180800bf50266c8801008001bb99dcc8801e080a2a900282c803808086a70004dc80820807d3b0013688014080094911a970800603e06c0022978fc000500800f0d00a160813e10cb04010cc3d764001e08003e5017bb0804e08010c9252aa4807408551a70000f48078b5c8dc003c1a36d400941276d4024653709002721dfd9400ca04d868000c7961a000180802b27006cf0806808160330018a0802a080bc1d00037c8004097782100000c8006081ac690008288062ceb91c003a3dfe000008086016f00025080063dc6e40030080122b0026ec80e2080018d009e408180080121f00b1c0801408043cf0009c881545e9b9000c80810a0f000260801632c8d40014,
  0x802f2903526480461cea800012080095f006684802c03577c007608004cd07a9b8800c181b000002081c493001bdc80240800d210022c480d20802ed3030110800411f1780054086df070000608066080024b72e034801808029d500372c80629900a00064020ce8012c0800293030180800c08072d9007848804408618f10000e0804c080492b033eb8810808d24fd0000188594608b50001808000ad04a520804203528c0008088290f00010c80420800493028eb880300829dfd0000e880420800c83013e4c801857b83c00120baef00048074200000a080011501284c809848e314001e080006708003370f538100121988ec006c08003d7007f6c800c0810e4d0051648058080046900a014809026fcf40078cf27e400420b4f78001408021c1001400802804f290002c0803c71000cc8801208001f70187b480ac0a3644012c08006fd037a4c81ee0800bcf00201880ac080055d0435308456,
  0x800329478d5480160806085000e28809c12e490001e09bdfc000e08000c10569a8807c08005e702a7e08048023cd0001e08000e907eb94802c08033f100b58480960800851077d1080241708b8002204afac006c08100610021e4801208001b700e8088036081198d0008dc80d20801efd000738808008000b5025748816e08002cf00686c83660800287005e30805e0653ac008c08006170b477c80100821340042080075100646880060804969002b5c803008009f785bef4803617b440004208001910e0db4802a080010d04cba8815814a0680042080018d080020900c815002a01b0200030080aa170002808028080000d0800139c2f3d1002a08013192aa50c8020080099b0135bc80b8429a7400240801d71005cdc802c08003a106e14c804808014e704a77c800a0aa028009608018f500738c82c008015491cc10c825808003131153348030a7f1ec00de08005b300f3d0804e03e14c007e080109d1a1568804006f2580026,
  0x8031ff00392480380826ab9000e24807c08abf65000054801e08003df0800419004339000e08620f300004c803c049634000c04237400b411d334003408104ed000b9484580808fb3000a04804e080611300ea2080e8090be3300003080d21291a4004e080115f0018f0802008016cf035fb0804e0802fb301960c801208007c3064190820a080070900401c801202ab48004012d0c8001a362be4000c0312bc0084521684007c79d85c000c0802b6f0214bc801208043bd01683080060acb2bf00000c8006061a58007208003730751bc8006087d9800666f47040002084b1ab000098817203290401524dbdf000a8080041900fe6083f0087d4000164e456c004e032bc8003e08170e90005b4801c0802a0100291c800e080048b02ddb8808201bcfc0032109f40005208003c7692214807e027ba0004e0646740050087ae5700005c80d6080909b010fc88032,
  0x8002512c1f608002080509f0056e480180802033011bc48060082b7400060800815245c2080341c33c8005608ad64d00001c80280804e4f0007a4800208001bba52fa880040d82d00008080026b026ea0801008001fd00930080508b8a600082045954006e0800b2d00158080ac2e37b8000825fec8034208013af00679c851487a43400020800dd30035a88010036a3801220efa4c003a9c3db0000c0812b3f000528800808893b70000f8806a08040df04896c80180803aa50015fc803c05dbf4002408d03c001e082d2c3000738804202a0e4000e0801105225c88801808013ff002318802e080173300662480803956b40016080285d000ab0800627900c002063355c00161b8418006c080010702c34080248bc368005654a8f40042081efcb0006b8808e08030fd013b548312080648d00a8188032add49400349c50f400120218580006,
  0x80015da74fe480200ca874001e080089b001be0803608002f510dcb48010083823d00014480b011cd94001c19500c00022a113800300802c0f046bf88006081235b000ddc8024087b85d000154800c3434b400120802a97002ff8800c0800727002a1080782477800016036ffc03da87da200028080026500a9b08008551b40002a04accc00180800c070038fc8058388e2400306a3e0c000e03aeb00058060f60002a080008b13e4d480060800239a7b980805c080138100f6f88012296314001e12dc48000c0ecf500010080037720a870802a080c06d003f84803e08094010011608006080201d0048d4800a0829485000540804208015250329ac800e080954b001760805a035e54005e080163d018210804e080044505eac48246066fd803981cab58002e5fa6fc02640800cbb0b0f0481bc04ee04001a08000b51b3938800c08000b308000d301e3510028,
  0x16f828005e24117c01460a57d0036649541c01c20804d830026c082520805e13004304802e0802e5b00ce40801225653c00603b0e740032084c3850000688030080076110e1e880700800d3d02b7b8801ab8a9d4000c0372c40042308308003c08033410011f08028080696501e2a08066080033700a4c4803c0811a1d00021c801208006110118688006080205f000bc48036080055d0059408014080145904b968804008006fd05f9b8800c02a900009c0805cbf008d1880de063d8c040e0800101046f5080f2876944008802d4d400180801003281f9482220806b2d004968800289132c00161b0f4800086edfe8004608114a70001a4800e0bfe60004c0805df10007f880cc08017b90042f08038080007f092900806608079b100358c800608003fb066c688096156e140018081cb3b0000d48066080031344c200808a080004709532c80761d100000cc0806d3900079882a6,
  0x8002e326656c802a1a7560000a4fb00c00141ea2a4000408045530046448006080183b12b9d08030080009508000e905d1510084080059939a818800e0802cb3003e9c8016080737f00ee20800c0800b51001ff880480800755002b3880420ca1ac0020022b5c0060140b9c00160822c37000618800204fd1400240802ccb002c0c800a294918000e01cae4006a097690f000018800610b20400620800cf1361678809690be1c028c08056e7001974819e11c1d8026603f65c006a0800f4353a97880d231fc4401266e63b80012080191b002db4803e08009556ac5f880240278b000421de10c004e0f08b00042ab9844006408085eb001aac801a10e7f0004208101f5001edc800a01c72800201751f8001c0810bbb0003c080089b62d0000a1945440014264884005e080024b007158804808000656336d880a8080eae50007388080,
  0x4eb71400de4d0db0045c0800d03200878809649d324004e0802af1000b50805e080093571bcbc80380c314c006a08518e10001508018080011501b48080020802b31013754800408449a5000114807e92ca48000e080037103e76480240800df317bd44801c080725500093c807a8c29b8005208000d329a69c803008002e314f7e480540800c0b01cf8c803208020c501238880a608026b301629c8062735f3800b80817cb3000af8833c083a4c50005a083fc082f7d900007880080800f0d4420d8804603c20400de04fbf0001208586c000e082763b00031080060f33c4008408050ef00a94c80160800bc34b189080440493180076080fc410001bc802c1bb48c001e0800c2f006938801201daec002206a5600068080002915fdd0806a04119c004aba6a4800180335a800640254d001e80b8ba002ca766f34040c0d06740012072450000e,
  0xc2aa3800140801ef700488080900261e0000a09520b700000c801837514400361edcb0008a03c924000c29c54400260806e33012b3880c008281cb0008c880240802a1d03281080480800f43022f60801e0cd384008a3ac8d00034123b580014080006103a70081680827dff000af08048080469d0003a0809c26c368001019fd58004e080076100771c8012080008b0511f880d408001eb0829a0804e08000f1250ea482bc08000c5013614808c24f11c012457144c00ba2288b80174080028701d5b08080020b90003c08149e90000e880481e6248001672464400120800a8b0fc468803645a74c00ae72c7b00038080076d392480807608053810103bc807e08010f10395b8805408000971ecf90806e02c444004608018a708e4e88006080f5b700045c803208001b700df188018080422900036880a20defec00720547c00018095565f00001080d2,
  0x800199010c5c800808145ed00088c800a11cd48000c08000611112a0804a19946c0022080016114b54880500794480016080b39b0001a4801205512800963f4bcc01e00802afb01e87c801a0936f80024080046303bab0808227683402520800101673ff8805a070b6c03c0080060700f4a4812018c114003808f69a100001c80480810d1b000884800c08004e13988c4800602add0002209f1a400200de344007e0800175080059300e291001c0561d8005c0806467001cc0801287905c002815629400021a736800540875dd50000e08030080ca7f0011c080840800d6904c6d8802e0801ae3064794804e0c78c0000206d4fc0076080187d006570806e019e2c01b4032fc400380801bd100355c8070080224f00af7481a006c7ac03b8080008908002f905b91501d4c503ac005a080084100afb0804a08013c3001c7c801c7a05bc000e0805fe70090588010,
  0x19f6b000084c4800000608000e511f34480540816c7b0015ec80101c03d4000e080b6ed000310804808011d700c980802e0806053001734801208000f1020a0080380800c7337df90802e0800e71017e4480a408073e700029c8306081a9bf0006208130130c8000f008002bd00ed6080060816c4500054c8096080045d335e98806e08004a3011eb483700333cc00182f98bc0008080006d1049ec8066084068b0001608028080064700789080082ca740003008021d700c22080520812f9b0004ec803c0483b4001808009230152f4801408030e502ec94800408002f9006dd4802cb229f400521219080008080f74f001648806c054380017208011390034bc842208025810034b8833a05367c003808002dd223cc4801e093437500002880543bbc70000408114dd000c4880240808d790039c0803c08002810400f88030574a8800260800481026a34800a0800e5750e308803c5898f0002011c4d0003a,
  0x8074dd00086c8028c2e8e4003e081be29000280801c805668002c080959b0004f0806c08090fd001ec8800c298900001e2487140010080023b00fbc48038085043100023c8040080568f00818480540800eb900ebbc809208075b90176c8801e08cbc4007e056e9000e4080013329540880761a2b2403680805f090033948106080026500c6608044080033700519880340491d0006208007c9003514800a080524b02899881500801e7100eec880180801f9900c798801e080266f077a0c801a8b5118002a0803b23018f4c8096090e98b0000288040091adfd000018803c0821997000120800e08ec1e300002c816e040ce80094030d800060083a2e90000c0807a08664e700008c80520802d3b02fc28807e080753b00eafc807e8dc2d0008008001a5038a1080580eda80017608021b5008c548268080041b53271c80500802eb700224c80a21a76e000280801c33006ab0804818990000620801a7d001f348016,
  0x4942c80030080a5110004c88032100001d53cf0c80300800745085534803608060bf0130b880d0104aa800c808024c5047e18802e07ee04003c080215b02eadc81c2080080f01b00082e4a88fc80022080050b003d74804801acc4000608001eb08001f3007879000808133730025888018080139f009098800c080075500470080361be704006a106a40001408011a122ee6880040403b0007a1e91dc002a05f728001c02f0d000d40238b800b4080055d02e70081aa080045d05c344801606a680005c05253800160801ea10032948006081a8a3000e108096080017520e89c80ae0800d851e0d08812c080199900a2f083f0080bf870046b080329263d4003002254c000408004550136d480360801d41025db880020804409001fcc8036294878004202239400660b59a8002a01e274010027207c01bc08009ef01380c80a80874089000054801a0802573001ad8801e,
  0x93cd3f00000c80660e7360008c0804f25001a68800c08b9af1000070803a229aac0012080017b02c238800c307140018e03643c037c08000650800269038c35015e086758b00019080040802db3002a788008080ca390055d8800c08033eb006d408096047d8c001c080078d00435c801408001b100845c803408010b10010bc800608000ef08005e700fb410012080233500156c8068130fe4005840511400b42389bc0018080059901ab8c801e1425d8008c029e9000fa08184310019ec80c804181c0118080282102dedc801a08000430827088028080108733f2e880200800c0702706880840229f0004e4c445c000a0805e07023700809c10e76800fe04a8cc02be057e30024a08022ed0013748002024e1800060800067022b948046080076d003360800c044688001408004e10251208130080440b004f80804e25f3bc00261d08a8000c4d3480000a08000c5016824802a,
  0x80003d08002bd1717fd00be0803a1f001740802c079768000408004bd08b3e08056080038f03632c80b8080010173524c83985f78bc00820800ffd00153080060801ec714168480140860a6f00002c80423764080028164ad800300800713bb07e8822ebca96c01b619e12000d21ed34400140561d4002a0800577a7ef40801e0802eb1038c5c800a0806a3d009e70802008004192716f080120807027002c9c801e034c10004e08008230ac1bc800608112e50005688030082f1eb000148803a080353b0029048002178bb00048087ad6b00004080420841b7f0003d480d208000b508000ef0249290054080006726bf7080ae08027a700688c804c080d5b900015c80ba0800427ab14b8819a2fae5400160814263000c78805a080102b003834805a05d9c00080080065b1a14408048080275501c210809608fbdc700002c802819abec002abe1b200092a901b400c6080420701633080ea0800c310f8f8c80e403b7a40094,
  0x800b571378c480120810a11000e08801808000a70196a880fc080004303f6208022227c0400060802593000d508014080030100ee78803008033c1001b98800a084f76f00020480920800377066af080901249300070a27d70005617c8ac01182d2724023a0804b430189c0803e080124107dc148052080085102a1e0805428d1a80060080009508000ad07a0b9004a03d54c00060a4b88005a0805ae50266e48028095c1f700000c801208044290005708020080263500265080540801e4901d48881620825e9b0009f4806608106802f2080070900669c80de0802969023e38801208002a1016dac80420486f000182a4800000602b17c003602c6b800200800107316f788084056d400030080211301bb20825c080094f00550880d8080024b09e59880c80804ded000578803c08003b9056770807c080020b006f78803c0801c5503cc00801208003295c867480260800fd1002d50806661e124001e0aeafcb0000088066,
  0x93ca21000010802a080364d014d4c80225e7d78001a77e2bc008a0808951003cb0801e093a12f00001c80340801a6b002064801208002f53ddbf880120850d4900012c804e08000df1da4f8803c089b3c900003080360c36b400201fabac005453bf54000a08107470004988068187e380070080335f000e28806c0802c590008a0821e078f740172080050b0eec8080ea0800f593eb04484806fd95c005409d2fc002c0306bc000408011c52013b480321fc640002a0800397094fc4800a080092534db38800e080010d03da3c800606ee9000600800509467b708030385510002e0804a0300357c801a08001a508001c900cd01001e08044bf03beac80280840fed0000b4810e08006831227a8822e08a9cc001469cc440006080406703dcb8804647148c004a1164980036082bb070000c4800a080044504e97880140810a83000800801e0803b9b03293c800c08318b500074c800a080ca550005588056,
  0x80028d06306080020801e2f03a18480063ccc50008e082758f000a8c804a059260005e0807d0300066c800c8b9584004e09b7900068080071f527b60800aaadfb4007e080062300921080320800e750028948018080c145003e2c808e08004cd00d560818208007d343ef04800a082237f0000788284638d800024034238001209309a300001c803403f00c00da080833f0001e88180080a39f00146881b6080457f005fb480660802923022840803408005ad693d088012091eb4001a075100002808000a30c8e508066045bdc006e1d88280070080017f08003050093d900b40800e1d0039c0806c08000c10705a88018080c917000b58800e03405404c6082385d0000f08018080128f02a9608026087c80700002c8010080224b0077348092b04ad0001213328c000a388428005045e468004c0800653c3d9e0803208696370001e4803c0825ef100011c810608005db0081d881b21411cc0012,
  0x80017fce38dc80040823d9b000234801e0802359002250806e08123df000434807e087228700014880100252d8005c0800b57001d00803a080074b4ba44c80480c1a4c001e07c2c000261d97dc0066083ecef00047880ee080124100a974804e0804adb000f9080d408001150326188310080009507df58828808a4d4f0000188044027dd0005808074e1001aa0800e040bec004e08038a7065608801c08022251431f08084080dc990043f88066080644f00057c802a9357a800a40801ab9002d40800408037f7001b18805008fff8003c08495cb000260803c751be80006080ee63004cfc80360deb90001c034008000808001a3049df88070bbbb88003e04a4ec001604a0a0002c08006b9023888804c080640100a8f080305c2ef002060b30ec041808001cf008484804263cc30001405f648003c6c98b000280800e95001260808c59075800ee04ec5400c6,
  0x80a9df0028fc80469ae09000e40804879006078802607c2f40070081dd6b00027c803008007731738ec8018030b04005608000971a3740805a08045af00d35482fa027818000c05510000041f3488005408099cb000bd0801202eb6c000c81a71c000c2644d4005008040bd0011cc800a074058004e08007270cfb94808074372c001e080743f0045b0801c73cc08001808010391709b880020807441001b4c801c0b7aa40020afbae4006a0815c190010688048455238010a9def5c01240ff384028e08002d7113bb0827008001994999b0800e0804cf100034480f61578c800060801e4d0018f4801c0d065c003809dc6c0064095737f00000c803e08da7cb00005080e408001e70234c8803408031db002ee0806229eafc001608000c53fb790800c01e2e800020800aab5f84b480461ce9a8010a08021d714cc24813808026c90009ac8048,
  0x8293b7000d78809a12f4740002080175d002420807e55819c00520800c95670c80802a03bcdc0012085338002608015b502e3c4812402f4fc004808771a300006c802408001af080035b02970d005c021d94001601c4b800140805df100a97080060800be902c614806408002517bc744808c01be540156080020b01449880dc100038b01164080260807fb500670c8082080009d100590843815c480000e08009ef0ced1c80107dd78c006e08007e102fd28800c080621d00475080641566a8000229111c000a0802ae301d9d080380800c7702bc008144080139301bde8802e0c1aac01b22f2108000608025e1000cbc80460592e000307d3c40001e0810d230042e48014dc01ec004847203400840872abb00013c806a080025146bc9080140805f99003308802a0800115080020b04342d00a20824a49000070804c03a8a80032080093514606c8178094c2c01be08207ef0008488126,
  0x42433800240800a81006570810408c390d00008881505cd938007848ccb800a20d8b2c00d008024b501377c805022676c0034567a1400843a539c0042080003508000471ac5210014085119f000398808437bf10009408043cf00afc880801beff8005e080110507668c832608005e700bc808156080300100079480340802ccb00239480302b6e0c0030059db400560806aa3001100801e02398400a6080109302f05880a80802a2f00238880b638f98c011a1623980084024e800022080b3c5000d2c8060080018d20291480146882f4003c023c3c0012253e68009608001af080023905cce5011e080138b033cf0801e08001fd036f0c8072040590000c0800b478c6f58801a08001a31221a483160802861001e788350b6e7680054043310000606751400460801b73008dd8800601cfbc001232b93800ba19638c004808356f90006548026,
  0x96a8c000808010691a662c80360800fd101067880160808fab000894806e08009f55edce080643f5c58006c0b2f80040808028bd07d8b080621cc3cc00ca093858014a02955c000806ea1c00125f4bf0002a10ca2400100b60f4003e0814dcd000aa0811808003fd68169080300801543000d5080145df028003c08002bd0bbbb0800603079c001e08008ef0047f8804203139400a802926400422fb5d000220a340400540851fd90001448062091fa000821aa32401340806a4b008c6c82825c3e10026e0c8a5400380800e9b00304c800a080051b02c4f0800c080019103865880140801039001bd080180c2fe0001201de3c0046080c5770016b08188570020004c166bd801700739b800040800e87010b608030d8630000360803bb7060834803208176d70013308010073f500050080acf1007df0801c,
  0x80017b035558804808008530020a8801c2fb710000e0800f5b000fec80281ab5cc006203b560003c1f0e28001e0ee73c0096074cc0004008026650018c080a405948800fc082a04100050080160800d2d004c7480e408007b500210c802a08004b1038e08802602c204008408bbad700004480d20203c0057009dca0000408091990003a88002080a03900853480b802e08c006c0815d73000e6480120800eef271c08803008020e3028c3880540800dbd04d52080020800b2996acf4801808607eb0000a4806a0800a5705a0488026080b041004cac802e0803109005c10803638cf1c0060d8699c000213e98000040c5ad8003008013f30e5f0880240eb17000a208125d1002c4c80b6054b6000100813e9b000900800c01ef78000c0800f0b0095d080145366480084080330708c3e080f40803565000a08807204929c001a04766000b8081578700021080c6,
  0xa72ce000260800251081aac809c08029bf038654804214949802c80d1e380330422e38002aab093c000c080040900c1ec80380197a40010d233240024080245f07830c80e008009a33558ec801e13fa6800400cfe2800963b609400c042eab4001e100000d3744c0803c08046250462a8808408001e7031a40800808001a5054290806c080440b0028e8800a083091f000144802c0800c6109e054800c080876b001684801835d0dc0024038c24003c0800fa10063bc804e080001fd4634880f008027a70155088196082e1db0000fc82de1e0200000a1076dc00b60800a3d216f8080420816249000514802201a7d801c208107d100423c806807ebd400040b661c0050035b3400060800cb500ad90811ad3462c0076080011508002930119d1002a8fe044004a726cc8000408002cf004f20808c08016b50cb7f880349a75e0000e2206340036,
  0x802b31000690802c09bee8000a1ca7540080080078b11728c80060800611069f68802e0814a9700228c804a0471b8005e080747b00081c827e3eec700018080021d0d900080180808c6f00fbf080781c01e00010080024b12c9c08060080001d0800049079e01006808024cd0cfd9080121a026c001c54b0dc00720800c6103b670822e7b33b400621eb3b003be0de63c000e0804f810101d88024081270d0021b08070080037702d870802c062c18001208044bd001a44801608123cb00202880d803bcb8005a040434008627cf88007808000c50220788036080463d00ff4c8048080009508000f10268550072080cca30016288042080021d08007370072c50066084c4e90000f8800a02994c0044075ddc0034200d84004208040bd008850801e080242911bbcc800e0801f390bb4d8800c091466b00002080240800bb700165880460800cf7003264802608017bf012dc0801808039290046d080280801931086dc08030,
  0x46243c004210000652743888010c0e0e8001e081ab9d00026480080cf31c004c07a8d40032c34570008e08077590031748012049230002c080021d02dcc880300803d3302c7b88064376d100300b0e6b001440800043070158806e080568f002b24802466c25c0018935294007008002ef057b648080b2ecbc001e4510180010080121f00c13880380330c8002e080651100300c80624f0a08007808007eb012418805a6a439c010e08460cf0000388150080142100122880042b968001740800d2b01f428800208016db2e5d7c801c9ebfec004a040f18001e0311ec00940829b390002f4803804f3fc009008149050025c480062be068007e036d34004008206350005c4851608000e9015ea0803e03905c00120803c650264808052081034f003a8c8020080544900287c805e08005b32582a0801401f4d8002a04f9fc000a,
  0x864b2f0000bc800402985c006008009a3002664804a08000bf08001eb01d7810034177a9800360802ac502a2dc804851a7340122091ba6900002880e4080006b08000b30a8771001007e6f000b00800ce30695f0806408002e719ae3880b60800241112abc81320800c61002528810e6ae9ac005e08008331a83e0805c08019a900c9f880280800db700c348803208110c9002d34801c01de8c042e0803b3900efe080100801e07016e00801a080115f0014bc80041dacb4002408000f108f2a480540801a51007284803e08009d9006dd880b208001a300b2bc800c0a599c006e08006a1056e0080ee139e2401ec080371b0111fc8044179764005408050d500703c8012080025706fce8800a0801981056694801e52dd48002c01d4d0006a25605c0030040d64006e0800b5d0075408054557108002a2afbe4005a2dca70017a01cc7c021444efa402700802eb70962348014080158300281c8018,
  0x803ae5016f748006080319f018eb8800608009a900f6fc801e6e88600078139590011408007552832788062080026b23e03c805425bfec001e4aa460035402a2a80090128458000a08022031488b480560205280096151324002208004b1032da880180803ba50076388038080059f1b30b88004080021d0483c080780813a8f003870801e40883400c60800ab5006f18808a0800059080018d26670d00360459a80060080006d03d398802a09aac40020080020b0184cc80464ffbd8000c25bd5000c2083782300004c80100800209080026b00993d0038b0edd4007008001fd00b0dc805a7943280170808888008e4a990401460802ecd057c2081440852ec10001a88198080049300ac5880ac0805d670003908074084a3b10000388034080016703a980804808007c901089080020800e7104abcc804c0800b7b00a53c8036096978001e0801d9f0ba8dc8012080366b0012188020080384b05c7688036,
  0x255ec00241b08b403b408a947d00002c811a0929f001741398e8000a1b1434004e080021d0382988068076d380090080033d00a298802ebc3c4c00c8041eb400064981d0005808010c148f7e0801e02838c000c5998a40066080059f027b40803c08000d3080022d042fd9001a0801127003d64802e08000430800119448ed900187fbd0801e607025400380810ab70005b4831e3d85f000241a3648000a01ff5c001827a8cc001a080230b0425f0800ad9a3ac00600800f4d4523c48018080b807000444801e080049d083850805408010fd0aa9e880c008000df23b6f8800e084e77b00007480721fdf9800720496840016086f0410000d880540800761a7ecb0819a0466e40258026c24008e080142f0919b0800e189f2c00061247d8000a0818125000a14800208006112fc450801c08005ad05b7e8802a0800577006bc4805a09bdf0001e,
  0x8022f705c45481400811e930001f480a008250eb0000b48134bf29f40072080076d0e48f080700436b0017ccd691801320816a95000104804608019a30145c880140285a0000a2457fc00200803071002114806a08013c31a04d8805a1323cc000610f03800260f6b0c0046080008908000df0226e1005ab4decc0008080011b0295cc802a0440080076080020900cbac80623ea2f8029a6ce0140022080024b08002c50348610036d2ef940014080018d12173c8016087529f0000608042254d2400a2080326f00c2e8801403f490002e08003730138fc80b60857caf0000c8803a0801a6b08400c820c0881f25000034811804fee40026b69ae0000405b3f80036368bec0066083a62b0001e0802a207fcc00a8081070b00029480a20800df301a89880120ef934003e080017f029668801c08001250b14e080e620deec004e043e380018c0fd18002a,
  0x188df40090080047f08004a3003a4d000c0822955000464801008001012f4054801408004fd4d70ec8058034d1c00aa0800c0700241080061b1544008a0803cdf000bf080347bbec80038d7aa28000c77d3e0001e33e89c0076024888000e0801c9900482c82c403c9bc0208080191b01fd9480c81f4f0c015a7d238000560b0c44002e419bc8004a080121d02c26480040800d8b37bf24801e842b200036084247b000054805a080178d00378080921d9a7400de080122b00dde0804e05186c00fa08093c70001b08066087740b00003c801408024d7000c1c801208023ad004288800408084910114308020081745f000970801e1892bc001008004cd00396c8030356cc4004208047fb000ed080563d1cec00a013f52401fe0800c5b741828800801ab8800d22129b400f410f67400321eec08003408003cb05fd6081342335a800ee,
  0x8010a5287e0c805a050f6800b241a5f40014080a625005854803a08000e30800107042a69003605564400381d56b400520cfc18003c06b37000060800c9d0852cc8038081886b00088c8018080161b001fe480461b03a8001a200d3400220800a6700fd8080200800d8d4ad44080a008000ef016800800e085325d00002c80540c7ef40046080006107425080200805f3300073080ac349ff800620803e230065cc825208051a30047b080c6080045d14782480165cca780036080018d014c3480660800035204cc080bc05549800a6080c4b700465c8044025d8400ba38f8000214b542f8008404ee10001a08103cd000f04806a080051198cec88008080259701e92880100e1768008402f8500026080566b001ab4807c08018b300510c80a808000a39219548066080025f0075f081b00803bff015c90819e080581500798c8020173fa400660831b3b0000f880280687d80182,
  0x7d582c004e01cf7800ba084819700016c80ac080005908001d3068935033815ed8c0096080017b0513808010080009702d1e0802006eb60000a08044ad043f1480980807ba1002b94804c08000c50cd53c80180801951004884809c03276c0078d34ab4007a04883800240807079001ff080a618786c004e08ee19f000018801a080b50d000a94802801a60400500802c350012948036080d9f70058d8806608008dd009ba480f40805aa10008c4833e080092f46fbf881c6080219500069c81403b73a4002802d0fc000c07953c002c023144000c040bdc000a1b8730001208036590023f48014053014002406f494007801a084004250e62800220800f4300129c806044daa4005008019c7055b0480360800eb1002a888064080027700c8d0801a08000670b2084801e08002570aa140849c08005934de6f8801e0801bd712d734803219f2580064387a2002a2,
  0xc9fd800205a89f8040813d428009604c8dc000603b630006a08068b1005964804e08002dd05f6a0801a0aeb2c004c080e275005de4800608001fd06e4d880d2080202d0903e4811c459814004c0a59240062080027700ba1080045055a80032057e6c000a08065ad0193b0803008007cf038e50805a0800edb045f9c805464b26400e60803091007448804c08000c5080064d02ab71008c09800800dc080bf5d003de0803e080ce65000d9c808808004631d3a3c80ce18a86802ec080103d07c3e08026080025108002ef006c5d0124051e940006080102115e400804208007553f17ac802c0800b03002bdc8048a53afc00e459b34c008808b1d9700002480800801a05022994807e080021d00764080c008003d725c4c080580b8c50004813fb000018179e5001820fdf340030082acdf000614800440feb4008452311c00300800dd506cf24800c8146440230,
  0xb33cf0001e08041bd00041c80460801583259038802c080061f002a7080103d3a70008c08011451661f8800a07242c001a02aa90005a93d8dc001eaa25a0002408005cf0f2eb880360b186c004e2b873000167b12b4000808003df01f08480520804aef000330801e08000c1c802d4806c08251ff00084c808c6bb234014a081023d004850852e115cfc00040808939000264807a098948001c08003471510e08032052a3c017a353d3800c00509480064316d40001208050e30005648012080417b002358800c237c60002c080580f00030880280f607800060837bf50000b4803c0d4c4c0014080103f37e9348058080481d00cad480140bd6f4000408048ef0075548014630e240010080641500251480540aebf4000c0808243001bb4801a0802a6b0077b08094218e98009c63771000ba08024fb02a8648014080497300607c80ee,
  0x80013908001a302d83d001e145700001601c6ec0012343e900018203b80000c08009077d650880129a7754001a07b710003608093d70013fc806a0800641009390802a0f8a0c00e00801f850b22c482ac080370300448c80fc08d8007000014820808003a1a9e534808c03189401ec080061102f99c80f6080009d02108080600a06c0002e085c86100003c800c362e2c0026025d000016249864002608226f10001188004080151f076f80803608002410085bc801809c480300000c801e0811a4d0005e8809c0803d3f00045080ba080b9a700096c80421d698800660800d8503996c806c0502bc0008ce1f8c00720800925001be0803c050018002419a660004002b860006e16984400520d8ba00030656dc004925f2f8c028822257c004410e9bc00600b797c000a09e85000501996d00022098def100000c806e,
  0x80269b05d668800608011c30330d48006039bc0001c080089b0040c880181275a801b80801c19006f3882fe1060a4002c02d29c0094080035b82790480840808c53012204800608051c100a6c88020080491902fa588052080072700753c8002080023b0efd5080544827e800040360c0003008022e1137220804e08075bb0014948236084bffd00009880cc06214000ca0800329004c2c801408007d35ca36480160800955008e38803808818650000f88040080a243000df880140800335021ec08064080018d231648800227082c000a08029a7000660809608487d900018c803c080083f033654833e0818ba10001c081b6087e37300007c8010d8882c0006a9c5d8006207a3cc001c080010d01a7fc803011f61c0018087f2370000fc80fc080006d051654802c08030df0063bc8034080645d00279c802a07e570003e6668bc022023a534000eb85cf800162ed514003c08048970027b4802c,
  0x800d3d6d77308030080a4c5006f308030305d90002c8e4ed8001208017b901c8148028080657100141c80081b998c003c288e6c001e419d8000342c0928030827fcc8002a2b85cc005469e20c003a0806d3100bb6880060807f15016dc4800c04851c00181b9654025408005150030ac824c9c2024012c08009fd0127c48066486f20001e0800419012304800408019a9010254807e081ba0004a0806ca10031e4801c080079f00ae0c8006085506d0000d8807849bd6800180a6a8800205efd9801e402442000c00628e00066080009508004e10300cd0002765eb0001008000d33821108008042a600016a9e2dc0012080047f003ff08056b0f534001008007570c597c805a034710000c08006f100a248806c0800053ad57a081b0080051701170080e6080603700728c807608005cb0afed88018083618d0002e880bc2f90200024,
  0x663d50007e0828ca50001ec804e08004cd0043988006945e64012e08002a5208c30801c081e7790000a880200800065041168801e4bc5e40046084428b0004b08014090679f00002880160a2d5c0024118fa4000c08474ef000294800e0802f4b0034a080780800b930085d08006080095900503c801e080125300c5f8801e032c6c0028027aec000c0802acd00d9ec802a08024cb0030f0803608000e902a29480060830e80206080d7450005fc800c08006a30228048004cf57e4000608001c1080025706e4c1002c0838d31000518811e080ce7d0004bc810a050b18001c0800685082b60805008000e5095bc0801003bee0003c08121d90001388006040a4c001286983800b40801c4b0137108020080178d2044f080f0080283f00ac30803c3cea8800ee08006d3004a3480f03864b40056363eb000a608000b3080010f0543e501948d41fc00420bb738014e09d80c00440800e950a5f1c8052,
  0x8008bd696e1c803644b800001808017e9028c5080020815ffb001dfc800a0802bcd005e988038080160700d868808e342da4001202d618000e85c6640042080018512761880ac3846f0000c24fe8800ba080bef9001284803c081c58b00182480300800301238e54801a080044502e408801c080015bc987c0802608e8b2b000014803c080064941439480b249bf18002c0800d55098740839402fd4800860800db707a884803c19ca140034080222100087c805603250002f208a4f21000084805605a5f0006c26a6e80016084007500003c806c0802f05000e1c80560801b050031b880280811da1000c788042080036d6e40248072080d43b003a50800e4a5d84006605e588002808026270009d8802608002bd4313e48004089d14b00005480120800029080003b06798100140897e610000288034172ad0005a1c8114003e09c5c002160e35840432080019908002dd03dc3100be08006bb28299c8042,
  0xb6c888002e59883c00a4055f5401d2080052911e95080b6080df69002ee4810208008bd0021208052255cfc00b008001370219c480229f3438004e080355101d844804808005d1027c24800c080268f0048b48006565ab8002c096876f00001080120a9d0c009603f9e0003c080134300263880de072d9c003a08004eb00f3d880a2082617300006c8006080026900d3688018529d58000e0706dc0022486b58001e08003b900b5d480120800e800a208027a701473c805001d20c0294bbc804019278a0e8001c5b6f50002411c928001808003d100be9880624a0ccc00280803029062214802a99dd70002a080619d0223a48018163f74002a03eb98001808001e766d5a881220801a23006d34819e092e58009605ba6c017428693c003a119e20001818acb0008408c2d0500001880180805a010011b88006,
  0x3d62c004e04eb2802a608001cd6aa34c8018022eb400801323ac000c060bd40004468f2400200800a8150945c800a07ca880008280808003c0806db10005b0800a3bd2dc00c80800c7734331c800403c87c002a0ae1b000bc01f238002e64092c002017690c0052411e580002078374015a08000fb90e3408050080083f0092e0812c08016af002af8817a06aa3c0402100006174b430804c08536b1000078805c080096b00220080be1c716c00120800665143ca08018080375d000e70801208008db00299480566ab3200004100001725b888800808ecd6b000028803a03216c00c80665cc004c638e14004208005954413a8804a08004fd0cf2a480b8a1cf4c00189f65f400e4062dcc000e3a0010002408000a7096f2881ec0800137051d70800c082fbd50000b880783de0e8005ab80444010e,
  0x80031d00bfd08006082afb500009c800208001b70800419012981001e0802c8700d69c8004080699700f96c804201eac8001208016a9078354801acad7a000100a4c4000120800c5f094ac4800e08004b137c700802a32ffcc0094080023b080036d00af2d037a263dd0012a6b54f403e00800b230023fc802e1a3ca0004276dc0400067ae3b00030080015104a7f080142ac638002acd87b4001c0801145018dd480240968a13000024801e0a5d38008a0803ba700f9848048058344001ac815e0002a0800cfb005fe4800608e009b00004080281c31100038080012502db0080367ab694008408e33c0162080008b01a55881b6080218500158c80f02271c4040204b4580018081222f0014d8803408005cf2fcfa0800e14647c004804aaec002271b8f0006808280070002e0801008007cf11790080060814ced000dd480080c512c000a021ab00006,
  0x80144d09b15080160800a75037cec80682bbb2c00280804fdb002d9c801e150fd8003c045210001a080493702026c801c02805c0030a89abc003c08034f1034cec806c09d44c0002080081500d9d0803c0e6ac801445b271001780277e003c20c16dc028c080f8e700252c804402a8bc001050745c0006030ab0005a24830400140803095003ae48004080f01d000a2c80025c9158000a080037316a2ec803008017ff004cec800208003290fb450802a09cb5c006c08004810037dc802a01ecb0001e4bccac000a126d2000260807219000d84801cd955f4002025e61c00dc086fbef00012c804e0bc5080048080082353158880f208146690023ec81c2080206300d21080f6063884050e080059f0c44b88092162ae4002a08036e30025d080c00836851000070800a95823c007e04644000140819b3d0015288004,
  0x296e5c0240139c74001a08000fb08001af183261001c0800c89007e4880560804bb50033ac805408001e7a5168480160811ca5000528806e080016f08002bd043bad00960cd5a000820803a8700f7448032542888003630c39400a002fa0c001e081da170018908008080088300610080a20805527011e6c811e080002f077880800c047b6801c89882d8010a080af7f0041ec80067c18e8004608088fd00146480080802eeb004b1c80960695b00064b6f1d800c260b9bc0424080067f00aa94800603a3b00050080bac1001070802e030dd4002408003b903a2b4805402d60c001e59d948000e02707c001602b02000540b5a5800080820281000268801c0807861014190802aaf962c00560309b0001e08245dd00014c800608017090029f880880800059a502588036068f7c02120804d83000b3881da08002950bab5c800a4302c000660800f5b06534c8002,
  0x80008b08001070308a1004a0852c400480f33d4001e082695f000380809601d44c00a006e8bc02ba3dfa60002808002ef006e108024026418001405d6e00052080013301f6bc804a648c88004c08004fd168a5080542ef2180158089819500003882e6080305b00120c8026025ea00042088c78b0000a48022080018508002e303bb6900020dc7e40052097bf0003c080444500301880743fb2300066080010f0d0444800a10c4d0004e0800277006b4c802c4d75fc013e3fef80021c037e3800ae0ab31c006a05b6f8003c0800bf50e646080320803c7100cc4c80340801ec707c6bc804208009a90033f0801e0a2b1c00064a1768002667a60c01b604e7f0013608012790d41fc815808037c900a9dc801206fe300010063090000c0800623007f08803008231af000228801e13e66c006e0802bbd0044e0800450ee780042,
  0x315d8007808003ad2d96788066110b8c00aa0800f250033f8824c2d16d0007208007c354778c8022305238002a03fd2c0036080a2b30090a880240803a51000780808401c8480044080033d00d1b080f008003cb00c670837c08003011a7918802008016d9001b98801e08044a5001e7c802e080037103264080800551c00070080075555dca080020800d2b00691c80101c5a44000c08009490dd61c80d40805c4b00fb5c801008013f900110480240a8684001208001d30977d080240809c4d003be880c00807b010007f8803e01c30c01c0080051542417c80c608066610056a080480820603000870802c08000fb0137f880421978640030039f34013c0f8694012803113c03c4080325d020964802608045a3000458802e0872ac00380870ec0006111ca0005a08428170002448064080016f0198848012082dbed000240802c01e9f8001c080011b08001a507e09100300680d00078,
  0x80078b26d46480fa08009253ba0608012028efc009608000ef0353d0803602e6d400480800ce50ea2dc806e08001010800199019779001c0800283005ac0801e0802875008acc805a0800d4f003210801208031a9053b74807201fa28006e08ed5c006a0801c99001338801e3b3db4000ec9c2c00076081c5490019a480300800b9900e1b4805a18bdc001c208009a9166b9c808a09ef28001e080fe2f00320480780c37ec001a0801d7b03e2188036068be40028082cfd7000054802c0801aad00371c801208109e700145080ae08008ad04c98480ee669a3800660800371abfa14806e081447f0005b0820808000492402a0802c048e48003608224a5000b6c811a08016ed013be8812048eee8004e023384005a08003b34237188064080004f7da2d0802a0810c1f0008dc807e0802c93003f008054083da7d000498808c080101f2a4b4080f02e402000280d7d30009c71ff28007471b3f0004c,
  0xfb1880432080001f08acc48064080022315207c808c08007f7003e748036045298000c59fc80001c090b0d700001882ee0800e9b01c74c801408008db0516ac80880807d1b00045c80542472cc00122630b800260800139038f8c80220800d8704ed388002037aa4002822b6840006024018004e01ddcc0014080de190007848006080e1ef0042288072080467900208480700ed684001208013271d3ac0809c129078014008004d5008f18809408272c500006080aa0802303000b24851009931c002409d3f4013e0804bbb00234880121800007894cd4805a03b8300052080143308ae0480020800737031ca8806001bb48000a0800059030e94801233e010000c93c768006c2d1140007e0800551116424801a0800fd94f3b70806c0800bb7006278804c14d720004e0e5fd40032227a20002e080017f01c734800c0f4164003c100001738de348050,
  0x802fb303a984802201bf0000440804205000c08800403fb7000560803c890038cc802808007d38e713c857004050c0080080010708389c8036080e35f003f5880040800097023ee0801a9f8704004e9eb6d0005a0804879000f2c804ec6bb00000a3a20b40012082e9c1000588805c0800dfd2a8b90801e08a8a450000648064080019902ad8c803608007db001e60807208c25d9000084803e080296900154080300b0f2000a2258c4403e80800b6f06723c8270c41a8400960801fe7004a40807e08013eb015234803008008dd002fdc803808a88690000348012081b8cb001cd080580299a0003e080d7fb0003a48012080139d15e7808040083dbf7000600801e080cc9100011480301af01c002608008cb49a098801213480c003603b008001e02021c000a08054c5000498803e0800595008954801808010f3087c7c802a080044f189b388130080215f006528802427dad00008080cbb9000380809c,
  0x8001a5032100800e390604000c0800bb702db3c8046080279b006b40806018000075d0480814008004d5045100800c080035f0c93b8801e080d195001d54800c119cb40022080010f0230108032082f0750005a480240ba11c7000004800a4d9b5000500802897022bd080e2080067f00e2a481c40802f4b01f264800c080169303f364804c0801867005c948026080074b0701d8807c0802d61008f1080aa08120c008a1bcf380070080008b0b18e8818808006830062a8819622ebc400b61441400006080836f00b4a48024082b085000674828608000a737fe6082700802e93006d80803806af900004080269b011ad8803008004bd051c788014047980002e080667d00c4bc800c080004708000fb18b7e500302d1434005008254690000a4806408002390d305c800203e4400070080307100072080f20838ba500005c805a082df650006f8804239b2b400ac0800ddb0b19fc820403f6e4001a041f30001e03101c0018,
  0x80020b203ba48138080221b00ca74810a08194db0003b8802a08054130003d480462f3b68001408004439dd69080340800a7b006dc8805c0800a130051508006080083f1619bc80700f177c02d2080011900e1e081e608000e3015d24827002cc84002208040df0007508050080ba0700029080048cd6a800060801f97000f9c803c1563fc000c08010e708abc48018080a0db001a64800608010850a0050802631e83c01b408015050041f4802c0850e550000ac80420802db30020e080040803a6705b7b880180800b1b6871c8800208017ff03d3ac800404afac005605eb70004e0806713005614807602677800a23bf4b4019a082b3070000d0803ada76cc005a01abf8000808035a10059c880365b5c1c00960803d7b000ee0806408083e900082881f20236f40246080003d1bd33881b020950800382ef2e800126703dc002a054920006c0804a1d0049d8806001c0a80004,
  0x1f7d9c033c080035916092c8002d19ab8007e0812be300200c81000802cb70bc8bc802c088462b000094802a080565d002080807c088d899000048800e08009eb00598480282f5bb4002008533cb00006480365084b0001030417000180800bfb0bb3e08056083ad9b000104803a08000ad258300803608003f105787c807e0800d81004068816e08003f50189b481d60800511032ab0816c0800e4b00424880020800d690108c480163dbbb8014c080005307f010836409a7a1f00001880261790e4004e08015d7000a408024080422f0071a88010b309e8003e09e65c00060800101080016f1c07b1007c0803e29002538801a47a614000c08049df001234807c1ff0d4002602fe8800240800047676a00801019cb60000e08038e1059e3c803408002d705283c803c0818d450010a4814a08007b500cd5082a008768a700003080082b1b000048b794300060035b70006a080357b00273c803c0800c5b00a1648024,
  0x808189005808814401b09000a8082e0d90003c0846e30a26c015220d34000fc061bf8003c1499b0001c08000c1080026b0156d9002a05fb740050080055d019ccc800608563b30001b8805a0800e4b015824800c088576f00005c809408016bd0c63cc80a80885e89000084800608001611289e8807208022bd05a5348032081093d0006808016b8ad6c004e0800107011838c0140800241074c308036058cc4019808001b71eadfc82f2080028100b250806e07544c007822d09c009a080023b2fdb10800601eabc0026019dd8002e0803b53003a44808ca5068c005e0828e77000228801205f85c005001fbbc002aaf80d0001c0d7b6800200811bc30004a8801c080071314c940800208034af00061c8028035f7c00da0a0bb800dc08000bf0800133164401002008067e5010340809408018fd1aba588026080645d00326c800a08004fd00820880a40801915050ab081680800fef0132a080be,
  0x8222d30001788012081934005424a924006c080222503ea048010080a229000e34805a0800329019f2084140805d0501d4d88048104bc8003c04c470001a4d164c000c09a7be300001c8058080607900549c8002047e70002a0801433002f0c804c080195b05aa8c8098c9bd5c000a10ae800038474cb00006080762100065c804608015b5008b08800e6c688c005a8ded88002819d5f800fc0800ab592202080860aa02c021c08611c0024080066500696480b80801d63001c8c80ce08018df0009388256080026b080047f00ef9500e6080b875001850819e6d74340024088c40d00001c800a080067900a908800604827c001819ed2c00142187f4002a080200008e03b51400440803541005104800c21dd8c001c02b494008608002a1047b00801008001a50f5820800801aad00006080a52b008fb480041934c40060080e0d500024c8072,
  0x89b0000301c6f60001216067c000608375d9000110801c92ad08002a08e20c3000024806e031f48002424a040005a080047f00391c800a57244800502ac6c80046080075700bbbc80020843019000128800609e0e400720809a130012c8807008002cf1a09e8815e20d34c00be040d4001aa080089f10a34c808608004495f156080c4304ff801ce080b8cd0004d4827604c2900078080306707cda080560801b23000fc4803c0802e5b00ec74800a5b834800029c2c8c002803474c00440451e4001e149f30000c55f988000a6a0af4003208002cf0800679005c81004808262930000d0805a75bcd4004608004cf86a270802008009eb0691d080540806341001598807808036610163b8802e08000bf09507c80500241dc003c0803d430059cc81b40810cff004fec826614683000060801319001f7c801208001c179fd00801e5c0da40036,
  0x8020e7006980824604abf401f2080107b00b39080f66df3f400160808dad000348803c08000a708001df028c81005035bf6003043c36480012080a8970006cc804a0802c8100236080300803aa5001240807008072a300072080120803f0d004d048042078888005c1e3980003a0800a2101445480480b6364005a048198004a068d2c003a10d1c0002003e1800012080026515ce0c8042143f3800a20800139022dbc819c0800cb5005cf4823cb9c45c00220801945057ba0800c08395c300007880360a6884004e1735800002a0ca5400300822e3100041c800632d01000241e242801e63eca4c02aa0803eb9000978802689a364001c080065306f1d4800e08013f3001e3880340801b47041e20800e080259f02cecc801ecd32f8001e081c8f500011c810001ee3400544455e4003e06b73800400800c6101822880c6080071f01b2f4806e,
  0x2d75900074bf1fc8001608010c90c8ab481680336e402ee085f66b0000f08030c0cff000381a97e0005a7369fc00400803ae500867c806854ca6c003c08019a300217c81a4080625100978481b60718900012637afc00dc6ec46c00180c67bc001a0801bd112955080d2082897300050c809c080389900236c801c01bfcc005a08404db0002b880060802047008754800c08004a301854c8036c6aff8003008001332e3b48806e0805d47001ce48034080006508001cf04b1ed005404dc940014314dbc0024080094900442480101725b403181707540200a9d624000a083e3a70000a8801a0800397341c148012d58c600064096558001e0800dd336777c80060800277034b90801e0801c2b173754800e080300100aad8802a02b19c003c03311c000a89e6f80012088a9890000cc8006081e7970007c8807810db08008c0800e590cd4e08030,
  0x80152b049624816803e24c024608005d506407080340800061080006705c9294042080f88d005c1c8008080017b20abbc8040063f0c002a01de80003c08070ff001cc8802c089450000ad5687c000e0820029000380802808015c52f6e50803008002690800943006bd1002a76ef3c0002080e2430009b8804608006f70df4c48008080050b011f54807e080090500196082580a1e207000010804008000bf06def0800c08bb3250000188044070ed003040398e8001e08000b308003c701c19500060802f450477c08036081b5bd0000cc805a08004e10062a08176541f34004c382cd400d86f516c001e0800871125610802a08123bf0002c4804e08009494716c0802a086df930000248012080003508000476592f900080e8318000c08024f7000aa080280800c9540e1b08002a175e4006c206bc4007208002390b0ab0801c080006d080060d04eb5900300800d3d0017e8808608da2e700001c807e0801af302acb0808a32905c0066320f500070,
  0xd4eb4800208ab0d8003c080044f01acc080580e7750002a180000508000e37977b540c02e893c0026080d15d001630803a082112d0001d480c80800d2b00121c80280800b5d013e9c8002429898000a886a1c006608004d5087a08807e3a7d24000c0659dc0036023448001a0826d2f00010480f0219c4c00040d3d0400420801613022038806e0801c550021ac8118080550700099c81b80802d1d0184ac81d8080008b08000b502f43d00142917f400a001c6d400244110b4001a0631d8002e763af4034234c638008a080c763004014802a0800c071580408072080076d0a4f1c80380667dc001c4e0f24003803dfb400360800b150aad38804c02934000320800abd06ba5c801e0800d8d0054e080060807d0300040480cc080326f08cad4801e08002dd0050c0819e2ffa1400a0022fbc02d20801ca3001520803ca830c8002808ac9670000188056,
  0x800827001c50803824b7a0004008076b700a620805029ee8000fc10000d308e028806c034b5000f067fdf00534080008382ed8880fa1f223400120852291000090801e0f942c002a02dfc00068d21790006aa4c27400360283b0002a06156c001e081572d0001e0804e081075d00018c805a0387f0001a086608b0000448072081c50d000608805208003d10048e4805c022124002a08003fb074ee8800408023ad06a500803c0801b2f001d58800e080041900befc800689dd600034078bb800ea0271d4003802725400b250a81000060813409000ef480420800025080005322f741000e080013908002ef072eed000a0805747000db0801e08005f30708e480360800dc704da7880a43875600690080006d03388080240801343003838800c08006ad01ebe0801e96904c00180802f7d0022cc8006080045501f5b8801808004fd8c01e8800608755db0000dc801e1218d0001c,
  0x1e6a0008208057a1000414802a08ba28001201b7d4000608259910003d880240800e8f06723080380800493275420814403e1f804480805e4901e9d8801e080454900774c802608031c300bec0802e0800f0700ddc4801a03ceb002ac0800c41005d68800a0804b0d0069e4800608054df00cdc88012081e589000ef4800eab0b78001c08067510012c0800c0800685163ea8802a351144000eb783f80048083f1800a2168e3c002e02107800180800815038508801a0a11f4004608016b507d0588032084a53100005c803c0801ab106b27c808e086bbdb0001e0808008009a931cf60885c636d38005c0800b510072b080840802e2d0146f880300814e09000848803a01c38c003c02775c002c1c180c00160800209a898588036080069d7d04b4800c21eb5c002a02be000008080063d03d810800a0b1ef400200819e890009ac801c0e6fdc001e5bbdc8000c,
  0x8057d100e36c8076082718d00013881080800b5100cfd8805c06128000ae081112b0003c480700800eb754351c826a08148c3000390803e08313270009c4800c90f1c40034c672b4016e080e68f00034880e42db0d000022c423c00166778e00132d66f2c0002025648001e08001079abd0c8018067aec000608003350044c0805a220204001c0806f4d00051c804a0800647003640803414adc8004e1dbeb400b002425400b4082334b0000ac8408080274d090a9c824c0bc4d40006080178d00704080360a7fa400f44dbac400501f41dc002e3afb90001e08007f700471c80601ac334003c080132d03d9a480741bf1340004080009d08001a310497d005408084a900135c801a801b3000040abc1800180845efb0004088020029a380028433788003c7fe750005a08004fd05ae1c8054080101f07e54c807402eea400c6,
  0x8051e301b0a0803a103164035a08b6629000018801a0817a1d00108480121c7ea000340802267013ba8807e080849100290480e0055a5c005e0802011001bc0802008000d308000e52648010022085ce1f00014480140cf3d400540800101080050b00e51d01e40801d3f0008c480260800bdd00197880de10000131fcce480820320580122080010f25a524801c5b890c002608004a9048e3080340806887013998804e086b74004808007cf010dc48008080371b0053148100032e1400f80bae3c7000004802a041c98006a08018f5007f4480860c0a2801d4047da000300800af301dd808022080cf6d000c84801a0800bcb04d0a8801c08004b108004e10042f1000c1ffd8800aa08004c101f9dc80c00801ff306ae5c80a006b5d400320843b1900004081e00800a313d828080d0050fa0002a0804efb0055ec800c08003370267fc805a080063d1c01408008080094f3c23b080a00873b5300009080260924525000014803a05cf10003e,
  0x80033d00a41c800e0800529045cd0816808ccadf000020800cbeba18000a9a095c004e08237ef0011e880247ea230001e024bac0072082dd00036039714002a08001cd0800445009451003c0203880008174ad801b44b390002940800dd55f0bf880a208019b5000ce4803c0794dc008c0eaa4c00820a5000000208016ed2604ac802408008cb0e0444809004648400a60802d430a9db8806e08028610064f480040d8eac000608034ff0009788014091669b000010805e08000fb08006b90129b500d404988c00b20bd528010e32ecbc001a08024bb001fd8807e080086930931c8006080a33100cc10805e082f69b00024c80303f10a40032080d37500031080a0aaa45001c420d8d80010080010d00d9f8806e08003592dc544802a081c3df0007288058192918028211877c0146067838002a0803383018bb4800a080040f018c90805408017b90087188044,
  0x8001a308001cd02420d002a1353e80046080102500660c8006882f900006171fe4001e0800a9926206880260697b40006080042d021bf080e808001b72db400801401f478001214adb4000a53efe0004a08c194006a0800191071298806008034910043c880129b78ac004208002cf08004fd004e9100f00e51d0003e030214009a561fc0002408008db0093a880720cdb3c02ea080003b03e6c080ac08188a5001b78815244947c002a080622700247080820808f4500066c8012080011b062fe8803008015670d5438804a1a6444006a26c100003e080e0050010048090080296f04824480d8abe17c0022640890020c0801d35001058821c08095050002208022b0661c004e6372c000440800823080089f001dc9012653158c000a4289880012080033b00981c802a08000ad016b60801a08011d100af1c805208004492e6f08800e08002f5121d3c80ba56943800d6,
  0xf54c0001408017b300b1e880541db1f000d00803481006f90802c080013d08002ab033579002e080019132d87c806c01c8fc00560802bbd0035f8802408014a10075d0807808497090000a0807c08000e9038ef884c40912e0005e0803b710018e48020026da400120801e6d000f4080642920f800020608ec00b208021d7002cd08056080dc3f00121c813c6c7dac013a08033f10421b880060802c77000b5480220804f2500f5b88006084883f00003c80088c1d5400040856e010000548062b03240003a08004eb01f35c802408002cf00933c804e0ee1e80030080c205000168805c08000e5015350801e082864900034c806a038c40005408001150e31a8807e08001252a0ec4803c0dd9ac000c3bcd9c006c0803d1b004e2480e0080025108002ab04ad05025e080c905002bb883a80802263000ea8823a2ef6ac002446d23c000a08000c10dd4788012121e54005402186400b4448ecc0044,
  0x9e8928011a9cd03c001e08096d1007598803a0999e4000c08019db00516c8020084fa6b0000a4806c080073701636c81f20800511195fa080fc080243d01b8f8802e080006d08000e30341c50014067b140036080106901ead880640895881000030801a0807beb00090484e408012fd06c1ec800840796c004075c29400080800493007ef4801808003710053ec800a080a3e10080d08024080019960c048805a4791540084149cdc00067920000096180e1c002a0807a7d00e880805a14d62400620819c1f000098806a080307d00237c82d8080101f012014800603795800600800dab00fd5880768c6c7c002011048c001c0800a31006a1480300802ff50008ac80200805975000c6480580800cbb1091f484c861023c0090086afe10001d4803224fdd0003c0869d3d0000388004293430000c0801ab900e77880080801613004e08802a08021b30026ec805a41bb40001008004d50063608030,
  0x71e8f000f0080062b005190801808303f50005408054080006b054c788002c16e5c0052080024b01afd0800227c6d4003c027064000608010213ec3f8800c08004273ced7080100896c2500009080980800e5d3b380080a80800e1d001550820e0801b73004794801e1e2dd800260800acf409d6c80100800a7f7700f4800618cc60006c59c1d800140801a510041e080280245d006f608039250158dc801a080020b011710805836cfc0002c080085f027548800c08007511d1ef08010083d0c10004b0800202bf54000c1811ec0010080183503026480c2b46c1000240800829004c1880541c6780004c276ca8001808008c3029e08802c06b020002a081242d0003348046080006b0859808002080606500038c800a08017bf001ae880740801f5100448080480826fdb000190800c055b380078aff358003a08006233aea4480140802e190172648028080c7cf000a8c80182de1e4001a,
  0x802f8100c9e48026080120d008a68803a7942440002083a6b700004080d008002a5080038b021a2100961d99940014051e8c00ac080305b00144c812c664e0c049e08044db02c5e0820408008519f18488002041cb4001e0800a7b0350d8802401b6d0000662af64000a08003b90071d080e0080078d04b8f080520800373005064800c08010af28158c8056080289f0357f8802a0800a6700701c800c041024002aa9efc800400800a21008808802a0800f6b11bc1480208bbc8c007808761f30000d4808a082452f000190803c05fde8000408183a900045080320433cc0010082da25000b04800e0800fe9010eb0803c0801c450efab8809059d9580060080029500cc58804c81b460033c03c46800c002aaf8002c08011f50044308010080002906ddd080260811cb3002c5c825e24f6b800dc4d2950002c08005173eac28805463db50001c080166f04a80880ae7c28f40006,
  0xc34540004080009dc7e6b4804401e0140016087dc8004e53792400140801f75003b74804608096e5001428805008000e3189ef8804667aafc00020827b830001e88006271c3c007802e71400160800b7b005730800c0802db504ca2880060801247000c84802a081c20b00025880c2084f43500013480181f9904000408001c90593ac804299fca80042033b4c00081fdd14009c33e854002e44fb50000804e0a00006084c2490000348100b96394003c2ff42400380261c400365bbe80001c089c1690000188030083b10b00007880aa9b68c401bc08001fd08006f700a535021c06e1ac04600a54d40006080078b2bc668802a18714c0096d7a7980062024e3c008a081ef77000bc0800611572c001c8634b4006e08015c100c160802e01c644001e080085900376880205d8f18000408043bd00ad40801e,
  0x80002f080004707ba61005a2c0e4c000407386c009c0815bef00018c80e0825ea4001c077d6c001e080116f0ce83880660807051011c94808a080fe5f000438802608011ef002564809a2190180008263068002a09ff04000c080013d03574c81180800dc91b660c81e80807f6d004b4c826237ea08025a219b6c004048279c00485d2b2c0012043fb001040800bf5005d38800608003d19b6f24801808051c1000d1c802808b8b4001402292400160e9c2800180801ddb06eb38801445bcb000120522ac005a080289700221880940803d1f00249080500800e9502bbb0801c0218e80032080010d05726c80180938ec005a088d98f000130808e020124019e142ae80246083a27900012c802008075a701237484a20e8c98003808069df0014d8805a0807163001b64801e0bef48001008041930005288032080008908000fb01b815000a2654d0009e,
  0x80064176abb8800a08005d500b4cc80382ee20c001eb97808010c0441f0008a10a874003208295610008988054051110000a0bd4140012961ed8002408003552e85d08032042e9c007e078a10011808485b10000608132081e3400200804d6b0349dc8046080011b012f30807e7f7eec00900800095080017b11c635023612c808003c0800061c07a508234080056516680880d03e17c800a405f7e0006008237290000a0808e2e920c003e265748004008004cf1897388024437040003808020a1001130812c191b5800de1533ac006c05012c000a08001d308003cb01a4f1000c3cf4f800cea1c6d400780808249008cd4809a08002bd0070c8811a080178d000a5c82fc04feec007c1691dc00120814d850002d0800c0b06880030080e4a9001338805c103a800048080e42b006e308010080183710491080bc0704a8003c,
  0x800b998e1100803008000e505a0608038478210002a0801f4b0f3fac803603e770001e0801c550042948024040cf4001601e840004808013d9002c70803c26d7f800260834681000164804e0800ac108e490801208002230800551006c2d001003144c001a02e6a80076244e6c004a080299b008858806c080006b12e80083360821ee100029c8274080064d046a6480020dedb800480a27f4100000880c60cf50c002808004cf00537c806c0c9e64006c081c9750000e480ce0801bef0a99f080ea080169300bb3c80160802e790087f0809008001cf00b3d0806808016f906ad00800a07cf5c002c082a2090000bc802808000d3018c3c8032ba8120003076f480001c08214bb000eb880480800cf7006d3880140801f9100e830803a08c5aeb000084819e08008835527e0808c080368b002b5881d802c8c8002c081b0d700034081f608006d96d527c824c0ca88400021f3d08008e01f32c001a,
  0x2cbcc00400800e3500114c80240800b155a072c801a080007108000e504cce900160887fdd000084806208004fd33d768802208019a301f9d4807e08059890063d8809e08750c70000448064080bbdb000864802408011e709a3ec8038bf656c0048080010d01015c800a0bf0580024080019916c4a080180a647000569eedbc00d6080009508001cd04cd59019202bdc400c81392c402e20800407563020816008005fb0034e0806008003c79c0ea0800208088eb001d2c806404e3b400120800139012cf08068080028116ba60802408001af0ab428800a0800517006d74802020221400883d1cdc00980803379001a2c80280803611000744811a0800989003cc0801a080463301a1dc803608000650d82e0801c080004f29a4c88026080a837000afc805a08be54900008880100800e9b004f98801a08008150fd64c80520800e572df150832a0a8eac01be08d76b70000208118129390010e1871040186080329f001fc8801a0878449000044800a,
  0x8211a90004dc807015f4ec001805693400d2019c9802c0080179f0069e88210088f423000028808e28be1c00200809809006f4c800a08069b5019e18800e0be9b4000427a80c000c080d9ff0034a4800e167a50001e386b24000a08024cb002a00800e0815aed00016c800608001370e298880ac080080514208080bc08005f30371a8806a409adc033e08099af00bbe880044f5030002420eea8000e379f0c008e26e350001e095484006e0800f0719b74880120869cd100002c80180820ec9000b44802a0800cf70280108004026718002a0800a7502b3a48014080882100286480942e39ec00780809e0b000354803608034af00f13880500802ab900b368836c0830f0000c623f18005a0207740078080044501b65c804e0389a800340800db700a5f080180800745b6790080441c13c8020a019a4401f807915c004c08360d70003548014,
  0x801a7d00098c810203e99000763301ec00240806c1901710c80320314f80082080180701350c804e080238f07f758801e08005e702262c80a2080546b02968883b4597c90001e3b1b1c00500fc71c001c0801b47148d7c801e084cf2d0001e08032088cd17000104803c080bfe3000c948028084fe6d00021c80620800fb3001b50821c1b53f803480800b3f00780880600803c4f025748806059bbb800047221600054080009d0184388006080303b02610c8080080003b080018d052dbd002e0803aa5002f70803608001750dc20c801201ba8000300800e593d1be080660831ec700021c800e577e28003a080161301d6f48024164754002a0326b8000206db5c003a0808d91000c30808606650c0226080046901573880ce090c08d000014803a31df28000608009eb2a813c80687cd1c4000a08038e1001cf88078024f48004208006a10044f48086080474b003158803408000fb0800265027c910002,
  0x76be0008439bf98007208002831a966c801e065f08000a01df1c0038a1359c003c08146990017fc801853414c001217f37800a20803aeb01d01480120803ba5000b80800a01b75c00661687e0001e081d32700027c80a40806f7900175480a6722430000608002cfaca90480f20558e000dc2479380038021928001603b2a4001e19965000620800a3d1a4f7c8186080003b08001010b94810144081316f00041880e4080463d0009b080040264d80014080004f05ed0080585411d0002a03fef4001a080fb8f00048880220cf3e4004a08000c1015af0829401d9a801b0081a0a5000e3880187a8828002e080029504b924803606f6f0002408041f904ee58803c08015c103075080900803f3b0144308074022358003a08002a500be7480360804c7f0021d8800608004a900c26480840f9eac00320826725000410822808000b301b4008096,
  0xb441b400300800c5b003a0480de2d29e0003c08003f5a54358802808117f7002d78800e0caaec0010080254f07ea2c806e08016a9026840802ab5f78c001c84f1d4006801a06c03880801a7b000d2c8024080048b02a0b4803608012530acaa080140808159001ee8805408047fb005f308046b31f6c04d01ba0fc00247dbbbc009497ddfc002408008690042e4800e493c900052080016f055e9c809808057af0034b4806a042df800740800329cc2ec08036081c47d0000f48010101c34000e02525800040751500030080020966c8d08020085c5b1000070801c080085903adb8802c080033b03d0a0804e36007c001c08196b10000b482a6023340045c08b908001e195e94008011737c000c05299400122042f0001c163938001405f690000408023330238f8800e298f3c00525daae8002c08628f70000708018,
  0x3004c001e08009ad0017e0800c0801567002a288018872df8005208063eb00c15c816208036e300501080c809ae0df000020808aa12574008a10001390725d8803a08051a3002b44801e0dcba8003828a6f800240801073003110801210000bf082abc8036080002f691c0080105fe4a0002a08c9a7f00003c80720802ce300baa8802cc02f9000069b101c0004080068540e63c806008003770282cc80061e13b00012082c8c0018080046902559c8008082168900071c802a1b37d80060082c7a3000238802208100a500123c813e01fc9802e808004070f3f1881fa16691c0220080080f001dac806e030a88000609121c000c06790c00060f17d80024080006508000e312e0e10030082bb1d000080814808001a5048d50801811f7c0003c2359c800320802a130010dc802e080013d5d112880120802a4009208ce4f1000040800476c218003608005bf1e6f3c8008,
  0x100000d0800199263f95000619dd480032080bb1f00124480120800527004a20806a080010d010b9c80f608004fd006c6080ea080d493000114806e29a11000ca0806449005514800e0804fcf012940804e080405d0014e48030081a23f000c1c803608018c7002bd8800a0422dc00963e5c68004e08370f70001d4800c0a4725900000c80560259b8000c0318a00028080a561008f10801a08cf46100005c80523004f802c039e878032aa7135c021c080130d0202e4807e0800da30070d080120f4424000a08033a10016c8808408000e5080016f071d9100140800b7b04b2a8803a03ed6c00603b5f2c0024080159b0588cc80a2080189d023bc8809e080059f1accb4804e08001f7011cf08048080102b001720805259d38400061323f000240a1598000e14114c00105e478400180f5f1c00360801529036630806c4e50e801f208011d100b12484c8080316d00048c800802a094000c,
  0xaab58027a0804e2b001bcc80c6080722f0008e88048080f45500049880120cee1400368b50a8002ca94db0000c4be7680016096bb0900002480da311c0800480800d3f00275880065e67ec005208003cb689b3880204bae08005808047dd0056b8820c0820ce10002f082b8080006546f78080a231238c00100505d400982f69e4005e080078b02fd908014080017b0a0fb880c40800ae5001680800c0612a80030a11dc8001201cf74004a01edf0005808001d34dd1e080081f0b50003c1554b800160de15c007a0e0fc80034775050001e080e84f000e64813e0800d4f4b1638808c70de40009c08103e100099880160909fc01f208141b90024a88408080ca390009d88018577638003c0a31400012080150b0105e4801a0256d80024080085f0b6060800604748c00960804e530004888004080008b09eb208036,
  0x1a8d4c000e5fff90007202f7dc001608039a7003180801e07baec001e080f791003f1880cc08532b50002108024a0a50800ce0800cc7001e148028090b79100003c804808001af09305480020807a650050d8808a029bf400ac58025400621eefc800fa08001670800265026e8d00500800dd30027dc804e080328d0005c88076080148d1572cc8072080022308002ef00ac9900b60694b401780800f5b000fb4809051873c024c081a69f000714806008033d300174c8162080b04b0053a08026080ebab0062fc801e024338001e0800f67046244801e080009503c0a08030065f8000520fbf7c000808016eb03f484808e080bc030002d08026080030500b8ac802e080280d00f798820c080d60f002b90801e03f1dc00660886b090000c8800c029110001e507b2c00700955deb00000c809c0837dbd0003fc80c008006cd00b394805c50b78c00b21bd920002a080051b137fac807465c854013e,
  0x72a9c024604a048001001c2a8018c080002f080010d1b1a41000808026f501645080100802f4100e2b08014325d08001008003a903f1f8800e02f1ec002e080033b07ea5080080800125028040805807d91000780800035063060805a080013d0984cc802c0800da30208ac801e6c64d800760802e010098dc80b002831c01b003fa8403de08066f500acd0807203a40c0010082ca8f0000b480680804f870006bc806ad0987800186bd3d8000e08001d301e07c808e0acda0004a33a45c002244b3380024080008308002650978c10054080793900085880921b21bc0036080045d005b58800a01e6b40018080cfa900027c80200601f400580802c3900528c80420803d9d038bb0803208121b700036480060cb4a00028080004f5861708024080009d08001a50ed91900b42b43a000c804c270008201e21c018e08299000a2080c51b001edc821602d4c0000a,
  0x80041b2257bc800c08002cf007e54804a0820039000998800a08008dd00aee480ae766de80032080d4050001348042080028715a96080060803b2d004a74801801cd4400e2080009d08000e528a821026a0800115013b248066080001f08a0c0800c822b28017caecd70002a1e847c003c08001bb19e7e48012080021d05684080420804ffd001b2c802e0802a2f03012083e4080062b014f28801e080250700963c801849f1dc001a045088001224bb04003c46d2cc001808001fd080026900c0c500340801f490054b4801a01b2b0002a08036e3000f04807e08017cb002fc0808208000ad029334800e08016e505606080840800259009a588006080038f05d3a4807c4e8a6c001e0614e8028a32a22c003a08008a502211080260801c8d0dd14480040801a87002064807e603600004a0256dc001e0800c31002750809c080010f08001f304d9690028054fd800aa100006779aa2c811808000a73201cc80444ed6fc000c,
  0x3743bc00fa082d6fb0002d080202acfd003d20800d3d1d5b148016080c91f0064e08014029df80028080041b0041b880020a14d4004e080bdcd000598806c08009052326708166171e7c0006228798003608026ad00b184805408032b3004dc48074080f9310001b480724487c801fc08012b50a5f00801e080164505a3fc8048080024105718c80382ab29c010601dad800300bdaf8001a0800c7700d0cc818a1570b0009079677000d81f224000aa08001bb106a1480460a926000200800eef066620803008062950023c0802e026fc400380558d4008406ca240142a91d18002403d860032c08006652ea4e881a202621400300801fd3006abc8072080030508003fb006fc10014080201b0042e8804e029b1c003c080185501a3248066080335f040378806cb6e220001808042dd000fd0807e0801a0300f49c807c05fa24022e080089b0022e0807e,
  0x54dbac01b608021b5071bd0802e1394c40056525878004608002e3037c44811a08000d3045ac8803e05b5bc0024080028d03131c80364be6d80004080234500cff0803e0811eff00035c803c080610902137c807008003ad1384bc8038694ffc000a086ce800cc273000003e0226ac0046080122300451880564749c400ca0804561002ec881740810349000e70801806d620008c212b78002a051f2c001e08013690020f8823e0c89dc013208001f7080023300f9d900261bb46400060801669053240801e0811407000bec805408234c70005248064080003d06942c821c080018d08dc3c805a08018ad0009a8816e08001af0f264c800e080138b1061b0800c080010102f1e8802a08005f301979c80281ddda40002105f10003c11bcb800785aabc80012080139f023554802a08e5cf30000108018080243d0048a0800a060b340020080004f080025120a4cd0084080091d014a448030,
  0x184a9803fa02d63c00320804b59003170800603c72400460806ff5000228806c0d7e2000240b950800026118f400a808086870003a48040080978700042c80142bd17c002a0de7e80022080003db7789c8002080374500ab40804e50cbcc004208b72000100806df70195008044080398b00b1c880480693e8001c0801e7100621080e62b3ef40064087521b00015c802408001bb01e4a4803c07950c00680805b4b0006d4808808006fd00afd4803c0801343046584802602d54801500802f4d001268838a081603300028c801008000fb1b3bf4801e080032b15bb98803c0800a8b00ad708078100002b148d40c00c0800fd302d5e88024080052f8720a080320800c3107c1bc806a281f5800f008003fb0a4c288012084504900006c805a0db21000140814cdd002228805235a6540018021ef40020081c2890019b4800c0800fbb005044803a023e38007203c75c0074,
  0x3d14800120803d03005a1480ca14709000445ba8d80048caead800067ce16c000a0800b57056418800c0800a75378480804a08002b302590c8088080c3ad0024cc823c28a1940012080065301e14080340aae0800060b475c001e308250001e0e4834001408133cd00031c802a08035e701d038803a08092bf0029ac800e080181d0060e8800a0800cb500204c80c00800dbd27e0c48024c305dc02242af8bc004008006fb1289c4809c082913d0005c480745f8384004003011401f443b1f401009324cc0018019c140074080059904783c801808055630082f4802a79888000540b135800223a70f40056020248004c080199703db30802a2e68e400260800aed009d30801613dfdc009608041ab0005588186716e7400b60802bf900056080280805ba30077d080f8080828500d8a08010080004308538080963145ec00b6,
  0x800e4b01e064803a0801af3002e98803e0807b2b0023b48016080023326d0f08114086b54f000108800663ef7c00441d000c008a084efd10000a0801608036b9021b34815c03f3cc03f004587c02ca633a98001a029cbc0010081e26500165c808608014b71b7738804c02b410000e0800cc71288ac80720800bb7042bb08066781f6400ccb181bc001808003354613cc80120801139009128800c45b480001e080f21b0013e4800a08063770003f080200949b49000010801808006bb3c3ec0800a8b54a400680800b1106de04800a029148004817a1f8009c080026bafe600800c080ea85006318806c0811d4f000c30801808570b500006080bc171d28004e08001df84ef5480361ea8e00018083e699000070804c01ff980014054a3000d00800af3b0a5708030080481d007ad080b405791801f4080009d080013901b76102ca93903400c408036af010554800201b500003c,
  0x8000b30683dc803e08000e308004090491b1002808004bd683760802c08000fb10800880240800053080015b031c4100ac0eb368000c0ad73000080d43c0004856c5900064023b98045e08005db3692bc801e0802c590359f0804c06ef58001808010210054188020064088006c08276ad0003d0804260a37c004608013af002280820a7cc194002613aae0020808001cd09c1b0802c080002f06fc88801c08002b3831a80805022d120000c0800c31003dd8803a082974000810fa44002a24b0300036085ad5b0000bc802808004a34b2c04803808004253b996c801630535800c008017330122588030081698d0007c8803e18dbf4006a08006fb084be880320691cc02ac08003fd080052700640d030041452c005208001a500ff488036081c3b50004bc802c0a3dd40046058788003e191ffc001c088fb4b00002480080801a8900ff648004b41aac0072080244d00a908803e,
  0x8059b1000610803403fe58001243e63c00020818e6f000280801c0804ec1034a28802a7d09c400080800a61008e04802e1a19a800060809355003b4c80029c2018008a08005bf0070e48058099919f00002480847cea5c006e080013303eb70802a08007eb007e4c8034082071700036c80420800d3d003750801e080002906507c802c0811e1b00023c809a0805d4100538880b608042cb00e61481aec45900006c0466f800240800281221b2081020806c910011c48066066450012001c5f0026a08e87e900003c80ae080149900156080320803c010040e48022026b68003e01f4b4003c33b74c0012080d2170011e080600812e230003a0806044d220000c01d168043601aa54002c0804fbb00b494800a0800de7025650804a085cda900021480046fed54001a08e17a9000020802408019c7055d0880040801a87171390805408000a30a31e8800208114f500010c804e22d138002e,
  0x8001a500dc2c81f42faa54002e0f136800ba0801b590699e480420782d0002008009f503f970801c1cd2980008084b1b70002788028049f080056080dbb90009ac801e662b10005808066b501cf80800608001a302f94c800281a1f0000492bd58003c4facd0010223f79c00d8080048b01e51c82f00d68bc00729bc3d8000a67977c00c20e19a0003c080dea10008f880840803cdf0028a0815629ba3c000c03127400042f69ac002a02904000980801357002cf0816e081267f000214805e080e257000e28800886d238005e08038cf00251480306c2034003e88e8f0002802b38000245b498800140801c730997f0804e08069f70005848016471af8005a08003e508004490041dd0018080017b0583ec803c0b6e44002c08057230002a482260803aa905842881fa0801d950c5b6c817a0c6e200366082268b0001dc8042,
  0xc85ac005e04ac88001427efb000600a7f9000822aad1c0048146e140174080008b1b5fc480c6954c7800180fb4180014082fccb0006b0801808174bb0016c08048047b3000121a1aac00280460a4007a08003470d8e7880700801459001998838a1468440222080eb610006f08014081352b000808803c0801565000b30803c4581280024087ee3900005080360801c1300092c8012080017f044d20800608004810060c4801004da9c000e15dd9800520814b87001464803202bcf0000c080be8d0074a8806007b388000c36d7600076b1855c002a05ad20003e083a48900064c8132179a4000b808046cf000ab0807e116184005c0802b8d003e6c80ca04fe78008c0337f0001662673c00ba08000ef414150804a08046df021bfc81320801655012688808478bb9000c604e764012608e0ecd0000688166,
  0x80e4550015fc80eab6b3b000960800aa900a38c803c080078b0044dc8002080148d0860088036accfdc006a042d68001e080b269000804800e094330004204a95400be682830025401ffb802ec31e870003819844000220800e5902ac84800c33f144000c1ff8cc00ba0800623009fa880324357ac0042080aed10097108028c7c7a0021c3d9f08001a0802e37000c448054080132d0f09d4800608037a9000500800a0e246400021bb5d8008e743364000e08582fb000110800c080cf190001188048077548000a0812f2b0027848030cf4a7c00de080127d000c18816a080035f0c05ec80360d2ba80142080003d12c30c80de638538036e26eabc00580804a410004a4800e08ecd0008408001eb16d87880b80801e8f083ef8802c080013d127e20801209129cd0000148004080002b095904809e4aded80028db60d8001a,
  0x9f0d570000088046080ef2f0004bc8074080087100595c82520802383014ea0815608024c500328c8066082422d000418801c080568900fe1080483ecbe0004e0801db30030fc80360802185003348804a08013d9294584800a080055706acb0802c0857a9d000088802820a1f802e208000c7392b8c802602d41801da053bf4000c0800e6b002144803c74111c0028115b240012087b4c90000c08030080556301da6080200800125142460801c08003a131ec7880726700bc00b019efc4000418951c00120b91480056070cf40034083163100012c8278c9e524024cb31b54000a08083530009d8804824d33801c4035f50004e4ff064000a080221b003600801e0802467019bb4801ea5e6880042080550d005004802c08006d900736c80120802b3f011af880520800ec32cd6cc806601c78800060800047ba35c48012098b38000c080079d006bd0808a158eec003c,
  0x80469d001fc4800a080137b34534880ce77f6cc002e080020900a1a081b808005090e14d08268080022300d02080146cbb280166082b7950008948024083aeb500006c81203924cc023a211890002608026c9013a24805208007ed0054c08026028924003408057ef000cb480740803a030006ac803408005bf186654805002222c00660804a03013690808415cb98003a8c2be400020801ddb020d108028080035501c800804409750800780815a8001c69bc70003c08091c900a75880e00802eb10a731882860a907400f8966b14013c02721c009008032a7091c1480660801b41017958803e081c8a7000b9c803c05af5c003c08003371aec7c8042be7c18009608001b70106c480340852f7f00012c80260843ae7000058801e0271f4002e12aa10001409e065f000008800a249714003008007c900393c808a08018e511ac60810408016e5002d28801605808c001a,
  0xc84b04001e19672800080808b93001bf8809a0808b130006fc8032151280007e08001af20231c80e40e853401c20c8e7801720948ded00000c80fc0804f6d0023648036080016f0a365080180225c00038081246d002470802402b778005e0800653009774802c080357100077c804c06c3e4004a155a58007e04f85c005e08002a105c3708074080100f325f1880423a9864001c080782b002f0480a20806703000618804e878ba4003e3fcb9000cc1672e8006a0fe40c00180805777000414827233c25001800800e1d002bf08252080b7c1000b5c807202b418001e0c3ecc000a040578002a0800d13002394807e0b6328014c0bc770006a72657c00d2080011504213880140251f0004008008db70bc908026083c5d1000154800408003d103108c8006b68d70000e0800e95030394804c0800607036d44806808072710054bc8030,
  0x80585d004cc880920800e2704c3cc81125633100042080268f002d248006080085100300080080800ae70d07b080340800515005838806e10de4c00545499dc001e067bc8003c0a41f9d000010803c0c72f800600800853afba588046080c7070011dc80327b4d9800ba080161b07ed24801e03e0a800760810dc5001134802a3c151800de04467c05840806ebd011464807c6832a4005c01b01c001c40f824000e0800977c956908016080097122224c801a08003a1051a9080c6527d5c00a00800e872db2ec80f2089260004e080364d00136c80b4081b1b500039480040803e2f0154a48006080040981ebf880360bdcb4001208021b3002aa8813e03e8bc0018080a3c70004d4806ec22730002a080384b02bc94813029b584004808123cb0012fc801227277800360800d4f00663c80262e7e30015c2355e800f4080b32d0026d081820775e40004,
  0x8004b100321c806608632650001c88012080005908000e50501e5002608005ab002be880701c58e80042250df40002081d36b000460801e080007f1d31d4803c05d91c001805755c0064080035f16032c80181b52a4006e0808c1d001c288022080775d00dfec828a080083f050bd08328082500000e080031d0077a4806c085262d00025480c60b9c80000ca9532802dc093e500006084cbf70001cc8052046800000697c524000208001610322308046080095f108aec80aa08012790241d080220d54a4001a44621800220a3f8c004ebf2f68003c08002e300d7408062080999b00071c807c088e38d000084803c02eecc01b2cfe878000c08000fb16a7108030080b573002270802e0804e790239ac812601ba3800382ecc88002e080071f015d7480721d61a800242382f0001e080079f01d22c804e0225a8002001c138006413899001ec,
  0x34f6f4005208040eb000d808014858d4800fa1046dc006c08044290307d4817c204cf4004808009771e4a5c80a03d7dfc010208003ad004d4083e008000df20c00080180800a39002630806a01d2440030080008b08000951942d50042080015d0104b8803808003fb5e15d880040800d21075960806608003f1b01fe480b60804c33001028803c08058550060b0801c0df5480002080258d02479c801c082655b00012c802a0805afb00055880260800f47085afc801e080014b316820805e02b5b40032049880005a095645d00002c80120801c13001688803a10476c0080080189b001834809636c5a800820822a270000848068080074503349c80660800097080020b22de89005e082fba500062480e008075b900271c81fe0cecf0023ab9e9f40028d4e94400080802f8300cd3c801c080317f0137c4802a08003b3005910803008001eb00df5080840800977579018802a0800fef00390c804408002bd0a033480645ffc1c00c0,
  0x8009d9002b2c805008000970793dc802805b08c005a080a715001ec080f206f4640142081007900028881923f6f0c0042080788b0002d080c8a2b3e0000a08001df16a1fc8444098d5bf00000c802a0808f4b001d70800e0800d130209448040415bfc00148a4b64001e09a6d000960800ffd005aac80640937bc00240816df300009c803c083a85f0000fc801408004fd19126c80068dbd38001208022670ab86c800c08013f300200c80280801fa5000e0480e633965001ae080ed650000fc806e09c69800060803c650059ec802208001a31329a8801408003b3005d40802808001fd018b10803808010e72acb00800a08000ef61524c80a808000d3038ab480e604a4d00408080e01d001040800c0804a8f0003088012135a24003401f41c001e08004fd3b5da0800c080079f0273d88074690460000c080d1770008a880820809b77000d14800c156e94003008385c100009c801208010910041288002,
  0xa870c001c04449c0012080049d027c9080180800b510859208114025e1800a20804603001e8480420802bf90894308072080022d0102548212617ae801383f1a08017a080a64900403480348e9bb4000e46d78000100800ae7029ca0803002e200000808aff85000050801c024ee800840ba450008008055a9001390802eaef38400060804c0f0034f8801208069b50005ac80f27464400126080048100bf8c80820801d75001110813e0336cc00ce0a92af30000088034080062f6922b08062080f47500113c800c371dec005836828c000608002830158e8803c0800f9549dbe081ee06c334014e1de1b8004e0850b9300003c805c082f8930000a4814a08031a900350080125e66540012081e757000ba880a208098bf0078dc801803be64000a08000470570f080380802d1f0006408052083f93b00011480068db010000209d51c0016080038f01c9e0807e,
  0x8002a505343c80240ef60400367ff86000c0872b2000b413b8e8002a08014bd04ed748416bc637800280e1d38003e01da4c001208003550389d880100802ff50015d880260802b27000cec8028b62ecc00140c2b7c005808000ef06c00c803c0800097080017520eaf5002003a07c025e083da1b00008080e208001cd08004250122ad00a40807edf00785c802e0302b80014080aceb00493080100800151034170800e080080501bd0c8004080070900ae0c801a0800757152d88801e44e78c0022084d407000108803e08353e1000104804601d01002c6080152901e67c8378080227501df0c80360254a8001c020fd0001808000d303d020801e1aab4c003008004a98c817c802a0d815000300800ce505e770806e0801bc50034dc801c024c0c0078087f0f100003c803e25745002c408000b508001cf019bb90030d8dbf8002408c8f4d000020804e080229100515c8006080d6af0001788006,
  0x119cc4009c247f8c00381ea79c00422d37f00004080181d006618801e0800c0727c744800601bc60002638e27c00240800359016a24808a17c69800286cbe68005008001b1080047f014be9000cdb62f000c40800133080015d01a4790050d52848013e080be7500063483ea080050900a61882520809445001754802208000ef10c950801e0851f400504543fc00b827471c003208005e7080080f003b210042269ec400c0080045d009de4802a0802fdd00231880100ec86800180801613250cc88012080eab900030c80260800f7f199838803c08017e900a0d0801602ced4001e0802ab90be1b8805401ddc00006038ff4002a081f8ef000f60801a0812efb0002d4800a0800b9b396378802c080103f10c040801608001611a4f848042036e70000808050a102a380802e09a4b5700000c802c3b32fc018cb8736c01de08009fd26623880ec080546d00b2a0802408269bd0000e88022,
  0x8003f51e3d68837e03b01c018c1fa70c002a0800b7b1bcf0080c00800e59001c8080c8075c50000403f7080084081862500186080320801ab9000adc808e08000ef5c1d20800833fa90001808000e50800503024b6100300800dc937de40800c09f748002803b478003c08c4dad00006080444b34d8003c0915f13000020805a59212c005a01b8d8002a8776e40042085fa3b0000a086d608234d10000b4804e08002dd036a988158022708003001fd380012080358f003ba48004,
]

theorem S0 : RSFrame.seg 52065152000000 52065152997304 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100114410414114414404510414504010410510400514414104114000104510500414104104114104110404114410010010504514510504014414414514514514514414514504510514514514514114514514414514514514114114114514414514514514414504504514514514515115515554515555514514554514554515555554114515554554555555555155554555514555514555555555515555555545515555555555555555555555555555555555555555554555545555554555555555555554555555555555555554555555555555555555115555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065151991808 0x0 D0 8015 = true := by decide +kernel

theorem F : RSFrame.finOK 52065152000000 52065153000000 52065152997304 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100114410414114414404510414504010410510400514414104114000104510500414104104114104110404114410010010504514510504014414414514514514514414514504510514514514514114514514414514514514114114114514414514514514414504504514514514515115515554515555514514554514554515555554114515554554555555555155554555514555514555555555515555555545515555555555555555555555555555555555555555554555545555554555555555555554555555555555555554555555555555555555115555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065152 * 1000000 ≤ n → n < 52065153 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065152000000 52065151991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065152 <= b) (hhi : b < 52065153) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065152 52065153 RSData.cov b hb hlo hhi
